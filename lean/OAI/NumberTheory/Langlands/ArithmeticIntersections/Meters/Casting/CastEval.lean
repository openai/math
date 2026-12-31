module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
public import OAI.NumberTheory.Langlands.LMS.Sections

/-! # Castings over evaluations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting

open MeasureTheory

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {S : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
    (P : Casting S p T F)
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
    (s : LMS.Sections T μ L)

def rep (i : Ω) : Casting S p (L i) F := P.map (fun _ x => s.rep x i)

structure Smooth : Prop where
  anchor (A r) : s.Good (P.anchor A r)
  sample (i) : s.Good (P.sample i)
  shot (i t) : s.Good (P.shot i t)

namespace Smooth

variable {P s} (h : P.Smooth s)
include h

theorem good {A} (x : S.T p A) : s.Good (P.eval x) := by
  induction x with
  | anchor => exact h.anchor ..
  | sample => exact h.sample ..
  | shot => exact h.shot ..
  | push _ _ ih => exact ih.act _
  | tens _ _ hx hy => exact (hx.mul hy).act _

theorem eval_rep (i) {A} (x : S.T p A) :
    (P.rep s i).eval x = s.rep (P.eval x) i := by
  induction x with
  | anchor | sample | shot => rfl
  | push e x ih =>
    change (L i).act _ ((P.rep s i).eval x) = s.rep (T.act _ (P.eval x)) i
    rw [ih,(h.good x).rep_act]
  | tens x y hx hy =>
    change (L i).act _ ((L i).mul ((P.rep s i).eval x) ((P.rep s i).eval y)) =
      s.rep (T.act _ (T.mul (P.eval x) (P.eval y))) i
    rw [hx,hy,((h.good x).mul (h.good y)).rep_act,(h.good x).rep_mul (h.good y)]

theorem continuous_dist {A} (x y : S.T p A) :
    Continuous fun i => dist ((P.rep s i).eval x) ((P.rep s i).eval y) := by
  simp_rw [h.eval_rep]
  exact s.continuous_dist (h.good x) (h.good y)

theorem goodAt {rate m c} (hp : ∀ i, (P.rep s i).GoodAt rate m c) :
    P.GoodAt rate m c := by
  intro A x y r hr
  rw [← s.integral_dist_sq]
  calc
    _ = ∫ _ : Ω, m*r ∂μ := ?_
    _ = _ := by simp
  refine integral_congr_ae (.of_forall fun i => ?_)
  change dist (s.rep (P.eval x) i) (s.rep (P.eval y) i) ^ 2 = _
  rw [← h.eval_rep, ← h.eval_rep]
  exact hp i hr

end Smooth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
