import Lean
import Lean.Elab.Tactic
import Mathlib.Tactic


open Lean Elab Tactic Command Meta

def captureMessages (act : TacticM Unit) : TacticM (Option MessageData × List String) := do
  let before ← getThe Core.State
  try
    act
    let after ← getThe Core.State
    -- Extract new messages
    let beforeMsgs := before.messages.toList
    let afterMsgs := after.messages.toList
    let newMsgs := afterMsgs.drop beforeMsgs.length
    -- Convert messages to strings
    let mut lines : List String := []
    for msg in newMsgs do
      let line ← msg.data.toString
      lines := lines ++ [line]
    pure (none, lines)
  catch ex =>
    let after ← getThe Core.State
    let beforeMsgs := before.messages.toList
    let afterMsgs := after.messages.toList
    let newMsgs := afterMsgs.drop beforeMsgs.length
    -- Convert messages to strings
    let mut lines : List String := []
    for msg in newMsgs do
      let line ← msg.data.toString
      lines := lines ++ [line]
    pure (some ex.toMessageData, lines)

-- Helper function to check if string contains substring
-- already defined
def containsStr (s : String) (sub : String) : Bool :=
  (s.find? sub).isSome


-- Simple error classifier - you'll need to expand this
def classifyError (msg : String) : (Options → Options) × List Name :=
  if containsStr msg "coercion" then
    (fun o => o, [])  -- coercion errors don't have useful trace flags
  else if containsStr msg "type mismatch" || containsStr msg "defEq" then
    (fun o => o.setBool `trace.type_context.is_def_eq true
              |>.setBool `trace.type_context.is_def_eq.step true,
     [`trace.type_context.is_def_eq, `trace.type_context.is_def_eq.step])
  else if containsStr msg "failed to synthesize instance" then
    (fun o => o.setBool `trace.class_instances true
              |>.setBool `trace.class_instances.failed true
              |>.setBool `trace.Meta.synthInstance true,
     [`trace.class_instances, `trace.class_instances.failed, `trace.Meta.synthInstance])
  else if containsStr msg "rewrite" || containsStr msg "simp" then
    (fun o => o.setBool `trace.rewrite true
              |>.setBool `trace.simplify true
              |>.setBool `trace.simplify.rewrite true
              |>.setBool `trace.simplify.failure true,
     [`trace.rewrite, `trace.simplify, `trace.simplify.rewrite, `trace.simplify.failure])
  else if containsStr msg "elaboration" then
    (fun o => o.setBool `trace.Elab.term true
              |>.setBool `trace.Elab.app true
              |>.setBool `trace.Elab.definition true
              |>.setBool `trace.Elab.implicit true,
     [`trace.Elab.term, `trace.Elab.app, `trace.Elab.definition, `trace.Elab.implicit])
  else if containsStr msg "split" || containsStr msg "cases" then
    (fun o => o.setBool `trace.split.failure true
              |>.setBool `trace.cases true,
     [`trace.split.failure, `trace.cases])
  else if containsStr msg "match" then
    (fun o => o.setBool `trace.match true, [`trace.match])
  else if containsStr msg "termination" then
    (fun o => o.setBool `trace.termination true, [`trace.termination])
  else if containsStr msg "conv" then
    (fun o => o.setBool `trace.conv true, [`trace.conv])
  else if containsStr msg "command" then
    (fun o => o.setBool `trace.Elab.command true, [`trace.Elab.command])
  else
    (id, [])

-- Simple string join function (replaces String.intercalate)
def joinLines (lines : List String) : String :=
  match lines with
  | [] => ""
  | [x] => x
  | x::xs => x ++ "\n" ++ joinLines xs

elab "hint_and_show_plus" tac:tactic : tactic => do
  let startMs ← IO.monoMsNow
  let _ ← getGoals  -- Store to avoid unused variable warning

  let mut plainError : Option MessageData := none
  let mut flaggedError : Option MessageData := none
  let mut flagsEnabled : List Name := []
  let mut traceLines : List String := []

  try
    evalTactic tac
  catch ex =>
    let msgData := ex.toMessageData
    let msgStr ← msgData.toString
    plainError := some msgData

    let (optsFn, flags) := classifyError msgStr
    flagsEnabled := flags
    
    -- Save current state to restore after capturing messages
    let savedState ← saveState
    let (err2, lines) ← withOptions optsFn do
      captureMessages do
        -- Restore to initial state before running with flags
        restoreState savedState
        evalTactic tac
    flaggedError := err2
    traceLines := lines
    -- Restore state after capturing
    restoreState savedState

  let endMs ← IO.monoMsNow
  let goals ← getUnsolvedGoals
  let diff := endMs - startMs

  -- Build the message step by step to avoid type issues
  let mut msg : MessageData := ""
  
  match plainError with
  | some e => 
    msg := msg ++ m!"Initial error:\n{e}\n"
  | none   => 
    msg := msg ++ m!"Tactic succeeded initially\n"
  
  match flaggedError with
  | some e => 
    msg := msg ++ m!"Error with diagnostic flags enabled:\n{e}\n"
  | none   => 
    if flagsEnabled.isEmpty then 
      msg := msg ++ m!"No extra diagnostic info\n"
    else 
      msg := msg ++ m!"No flagged error, but flags were enabled.\n"
  
  if ¬flagsEnabled.isEmpty then
    msg := msg ++ m!"Flags enabled: {flagsEnabled}\n"
  
  if ¬traceLines.isEmpty then
    msg := msg ++ m!"Trace output:\n{joinLines traceLines}\n"
  
  if goals.isEmpty then
    msg := msg ++ m!"All goals solved\n"
  else
    msg := msg ++ m!"Unsolved goals: {goals}\n"
  
  if diff > 100 then
    msg := msg ++ m!"Execution time: {diff}ms\n"
  
  msg := msg ++ m!"Hints: {(if goals.isEmpty then "No hints found" else "Hints available")}\n"

  logInfo msg

  if ¬goals.isEmpty then
    Mathlib.Tactic.Hint.hint (← `(tactic| hint))


-- TESTTTT


-- Example 1: Type inference/elaboration failure with complex types
example : ((fun (x : Nat) => x) : Nat → Nat) = (fun x => x) := by
  hint_and_show_plus
    -- This will try to apply reflexivity, but there are internal type checking issues
    refine rfl

-- Example 2: Complex typeclass synthesis failure
example : Inhabited (Set (Set (Set (Set (Set (Set Nat)))))) := by
  hint_and_show_plus
    -- This should trigger internal typeclass search with many steps
    infer_instance

-- Example 3: Rewrite failure with hidden constraints
example (h : ∀ x : Nat, x = x) : (1 : Nat) = 1 := by
  hint_and_show_plus
    -- This rewrite has hidden type checking issues
    rewrite [h] at *

-- Example 4: Pattern matching with complex dependencies
structure MyStruct where
  x : Nat
  y : Nat
  h : x = y

example (s : MyStruct) : s.x = s.y := by
  hint_and_show_plus
    -- Cases tactic has internal pattern matching logic
    cases s
    -- This line will fail because we don't have the hypothesis
    assumption

-- Example 5: Coercion chain failure
example : ((1 : Nat) : Int) = (1 : Int) := by
  hint_and_show_plus
    -- This has internal coercion processing
    exact show ((1 : Nat) : Int) = (1 : Int) from ?_

-- Example 6: Complex unification with dependent types
def myFunction (n : Nat) : Fin n → Nat :=
  fun _ => 0

example (n : Nat) (h : n = 0) : myFunction n = (fun _ => 0) := by
  hint_and_show_plus
    -- This will have internal unification failures
    funext x
    -- x has type Fin n, but after rewriting with h, it should be Fin 0
    rw [h] at x
    -- This creates an impossible situation
    cases x
