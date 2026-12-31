module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.RealizationActual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.Hammer

/-! # The slot completion applies to plates -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open ArithmeticGeometry.Langlands

open Outboard OrdFrame Filter

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]
  (P : Plate N T C)

/-- Can use Yoke slots, with image read by literal digit condition. -/
structure Ready : Prop where
  cal : P.machine.Calibrated P.console.roller
  full : P.machine.Full
  bill : P.machine.Invoiced
  clear {n : ℕ} {p : Nat.Primes} (v : AbovePrime (T.K n) p) {H : ℝ}
      (h : 0 ≤ H) (f : Piece (T.K n)) (w : ℝ) :
    ∃ U : o.Width, w ≤ U.w ∧ Clear f.f v H U
  digit {n : ℕ} (m : o.Axes) {p : Nat.Primes} (v : AbovePrime (T.K n) p) {H : ℝ}
      (h : 0 ≤ H) (f : Piece (T.K n)) (U : o.Width) :
    Clear f.f v H U →
    ((P.console.disk v).face
      (P.console.roller.image le_rfl v m U f.f 0 H)).state = P.pupil m f.f v H U

variable {P}

/-- Apply the offset slots theorems (including subfield bound) to these data. -/
abbrev Ready.board (h : P.Ready) (n : ℕ) (m : o.Axes) : Yoke o T n :=
  ⟨P.machine,P.console.roller,h.cal,h.full,h.bill,m⟩

lemma ready [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
    [BoxBranchAPI] [ReadTheory]
    (full : P.machine.Full) (bill : P.machine.Invoiced) :
    P.Ready where
  cal := P.calibrated
  full := full
  bill := bill
  clear {n} {p} v {H} h f w :=
    ((larger_tendsto.eventually (eventually_ge_atTop w)).and
      ((bar_good f.step).larger h)).exists
  digit {n} m {p} v {H} h f U hc := by
    have k : (P.console.disk v).Works (bar (views T n p v) f.f) :=
      ⟨P.run trivial v,bar_good f.step⟩
    exact k.face_read h hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
