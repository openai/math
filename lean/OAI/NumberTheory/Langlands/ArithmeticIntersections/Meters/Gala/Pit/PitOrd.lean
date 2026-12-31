module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit.PitPanel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafDisplay
public import OAI.NumberTheory.Langlands.StrongStencil

/-!
# Ordinary credit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {p : E} {S : StudyOf p} {V : Region p}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

namespace Gala

namespace Pit

variable (q : g.Pit s T a p S V) (e : (g.A.prime p).Eval)
open Digit

variable [PacketAPI] [PeriodAPI] [Digit.RowAPI] [MeterMotion.{0}]

open Ordinary

lemma ordinary {o : OrdFrame} (h : g.d.U = o.U) :
    q.Credit e (album o T s E).tailor (strong o) := by
  rintro t _ _ ⟨D,U,hU,_⟩
  let P (j : g.d.Step p) := Ordinary.panel o t j.n
  have hn := q.tends_n e
  rw [h] at hn
  refine MeterMotion.funded_ordinary q.hv.isOpen q.hv.sub D.seq hU (o.finiteRate D) hn
    (t := fun j => (P j).factor * j.m) (w := fun j => (P j).gain) (w' := t.val) ?_ ?_ ?_
  · refine (q.tends_m e).congr' (.of_forall fun j => ?_)
    change _ = fac j.n * j.m / fac j.n
    rw [mul_div_cancel_left₀ _ (fp j.n).ne']
  · refine ((gain_limit (o := o) t).comp hn).congr' (.of_forall fun j => ?_)
    change (P j).gain * fac j.n ^2 * (fac j.n * o.M j.n) =
      (P j).gain * (fac j.n ^3 * (o.M j.n : ℝ))
    ring
  · apply Eventually.of_forall; intro j
    apply q.byReading j (P j) (D.seq j.n) (fun z => U z j.n)
    intro z hz hs
    exact display t (g.d.lamp j) (hU.valid hz) hs

end Pit
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

