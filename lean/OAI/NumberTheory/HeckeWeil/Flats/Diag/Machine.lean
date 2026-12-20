module

public import OAI.NumberTheory.HeckeWeil.Flats.SpeedSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Program

/-!
# A shell controller that can run any Plan

Its guesses form a database positioned in rows, one column per lane.
The program gives one two-input equation per bit.
Loops or guesses are fine; sum over all satisfying databases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

/-- Read from a bit representation (total with fallback). -/
@[wire_rule] def receive {α : Type} [Bus α] (fallback : α) (b : Pin α → Bool) : α :=
  (decode? α b).getD fallback

lemma receive_eq {α : Type} [Bus α] {fallback : α} {b : Pin α → Bool} {a : α}
    (h : ∀ i, b i = send a i) : receive fallback b = a := by
  simp [receive, (decode_eq b a).mpr (funext h)]

variable (c : Scale)

/-- Database row count. -/
@[oom_hint] def rows := c.E / c.H / c.J ^ 4

/-- Row index. -/
@[oom_inline] abbrev Row := Fin (rows c)

/-- Column (lane). -/
@[oom_inline] abbrev Col := Fin c.H

/-- Bit position. -/
@[oom_inline] abbrev Position := Row c × Col c

/-- Database bits. -/
@[oom_inline] abbrev Base := Position c → Bool

/-- Database equation. -/
@[oom_inline] abbrev Instruction := Eqn (Position c)

/-- One equation per bit. -/
@[oom_inline] abbrev Software := Position c → Instruction c

/-- Enable flag and exponent. -/
@[oom_inline] abbrev Control := Bool × Signed c.shellExp

/-- Setting and addresses for one tick. -/
@[oom_inline] abbrev Fields := c.Setting × (c.Slot → c.Addr)

/-- Whole command plus flag, in logical groups for filling the database. -/
@[oom_inline] abbrev Display := Control c × (c.Tick → Fields c)

/-- Tick batch index. -/
@[oom_inline] abbrev Batch := Fin (c.T / c.H)

/-- Group ticks into batches, one tick per lane per batch. -/
def stripe : c.Tick ≃ Batch c × Col c :=
  Fintype.equivOfCardEq (by oom)

/-- Lane for storing control. -/
def firstCol : Col c := ⟨0, by oom⟩

/-- Fallback command. -/
def idle : c.Cmd := ⟨default, fun _ _ => ⟨0, by oom⟩, default⟩

/-- Fallback fields. -/
def idleData : Fields c := (default, fun _ => ⟨0, by oom⟩)

/-- Output positions use static rows within each tick stripe.
Batch sized to match the accelerator. -/
def layout : (Pin (Control c) ⊕ (Batch c × Pin (Fields c))) ↪ Row c :=
  embed (by oom)

/-- Row for a control bit. -/
def controlRow (p : Pin (Control c)) := layout c (.inl p)

/-- Row for one field bit in that batch. -/
def fieldRow (i : Batch c) (p : Pin (Fields c)) := layout c (.inr (i, p))

/-- Position of each display bit. -/
def location : Pin (Display c) ↪ Position c where
  toFun
    | .inl p => (controlRow c p, firstCol c)
    | .inr ⟨t, p⟩ => (fieldRow c (stripe c t).1 p, (stripe c t).2)
  inj' := by
    rintro (p | ⟨t, p⟩) (q | ⟨v, q⟩) e
    all_goals have h := (layout c).injective (congrArg Prod.fst e)
    · cases h; rfl
    · cases h
    · cases h
    · have h' := Sum.inr.inj h
      have c1 := congrArg Prod.fst h'
      have c2 := congrArg Prod.snd e
      have tv : t = v := (stripe c).injective (Prod.ext c1 c2)
      subst v; cases h'; rfl

variable {c}

/-- Control decoded. -/
def control (d : Base c) : Control c :=
  receive default (fun p => d (controlRow c p, firstCol c))

/-- Fields decoded. -/
def fields (d : Base c) (t : c.Tick) : Fields c :=
  receive (idleData c) (fun p => d (fieldRow c (stripe c t).1 p, (stripe c t).2))

/-- Whole display decoded. -/
def display (d : Base c) : Display c := (control d, fields d)

lemma display_location (d : Base c) (a : Display c)
    (h : ∀ p, d (location c p) = send a p) :
    display d = a :=
  Prod.ext (receive_eq fun p => h (.inl p))
    (funext fun t => receive_eq fun p => h (.inr ⟨t, p⟩))

/-- Extract command. -/
def readout (v : Display c) : c.Cmd :=
  ⟨fun t => (v.2 t).1, fun t => (v.2 t).2, v.1.2⟩

/-- Encode an optional command. -/
def sendCmd (x : Option c.Cmd) : Display c :=
  let d := x.getD (idle c)
  ((x.isSome, d.exponent), fun t => (d.setting t, d.addr t))

/-- Command decoded. -/
def command (d : Base c) := readout (display d)

/-- Program equations checked, enable on. -/
def runs (p : Software c) (d : Base c) : Prop :=
  Sat p d ∧ (control d).1

/-- Add the command weights from all successful databases. -/
def machine (p : Software c) (w : c.Cmd → ℚ) : ℚ :=
  ∑ d, if runs p d then w (command d) else 0

/-- Load the universal machine to emulate any Plan. The test-function
form lets us substitute the entire contraction and exponent weight. -/
theorem load_plan (u : c.Plan) :
    ∃ p : Software c, ∀ w, machine p w = ∑ b, (u.cmd b).elim 0 w := by
  have cost : Gates (fun b => sendCmd (u.cmd b)) (c.E / c.J ^ 5) := by
    change Gates (fun b => let x := u.cmd b; sendCmd x) _
    wire [sendCmd, u.gates]
    oom
  obtain ⟨p, h⟩ := program cost (by oom) (location c) display display_location
  refine ⟨p, fun w => ?_⟩
  specialize h (fun v => if v.1.1 then w (readout v) else 0)
  unfold machine
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro d _
    by_cases ok : Sat p d <;> simp [ok, runs, display, command] ;
      split <;> simp_all
  · apply Finset.sum_congr rfl
    intro b _
    cases u.cmd b <;> rfl

end OAI.NumberTheory.HeckeWeil.Flats.Diag
