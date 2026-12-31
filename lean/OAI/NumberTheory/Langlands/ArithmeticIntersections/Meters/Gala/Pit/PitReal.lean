module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit.PitPanel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.MovesBasic

/-!
# Physical credit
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

open BX Physical

lemma physical {u : Basis} (h : g.d.U = u.U) (d : DialWeight u.single) :
    q.Credit e (album d T).tailor (stencil.multi u.atlas) := by
  rintro t _ _ ⟨w, _, hx⟩
  cases hx with | mk D U hU =>
  let P (j : g.d.Step p) := Physical.panel d t w j.n
  refine MeterMotion.funded_physical q.hv.isOpen q.hv.sub D hU
    (t := fun j => (P j).factor * j.m) (w := fun j => (P j).gain) ?_ ?_ ?_
  · change Tendsto (fun j : g.d.Step p => (1 : ℝ)*j.m) _ _
    simpa only [one_mul] using q.tends_m e
  · have hn := q.tends_n e
    simp only [h] at hn
    exact ((gain_limit d t w).comp hn).isBoundedUnder_le
  · apply Eventually.of_forall; intro j
    apply q.byReading j (P j) D U
    intro z hz hs
    exact display d D t w _ (hU.isShell hz) hs

end Pit
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

