module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksCredible
public import OAI.NumberTheory.Langlands.Row.RowTest
import OAI.NumberTheory.Langlands.Prism.TollLayer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Layer integral of ticks

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open MeasureTheory

variable {R : Arith} [LengthComplete R.G] {T : LMS R.B}
    {A : Row R.B}
    {P : Prism A.bdl.Cut (0 : Weight A.dimPos (T A))}
    (f : R.generic.Solar T)

lemma ticks_layer_at (hp : ∀ x, (P.send (A.toScore x).toScore).val = f x)
    (z : T A) (x : R.generic A) (d : ℝ)
    (hr : (A.toScore x).toScore.InRange 0 d) :
    IntegrableOn (fun t => f.ticks A z (A.test x t)) (Set.Ioc 0 d) ∧
    A.dim * f.J x z = ∫ t in Set.Ioc 0 d, f.ticks A z (A.test x t) := by
  rw [ticks_of_prism A P f hp,dim_J_of_prism A P f hp]
  exact P.toll_layer hr _

variable [LMS.CompletionTheory.{0}] {v : R.Place} (s : Specialization v) [s.Good]

/-- If on `(a,b]` one has levels of a score (in range `[0,b-a]`,
with origin shifted to `a`), the charge integral equals J on that score. -/
lemma ticks_path (z : v.system A) (x : R.generic A) {a b : ℝ} (hab : a ≤ b)
    (hr : (A.toScore x).toScore.InRange 0 (b-a))
    {g : ℝ → A.bdl.Cut} (h : ∀ t ∈ Set.Ioc a b, A.test x (t-a) = g t) :
    IntervalIntegrable (fun t => s.solar.ticks A z (g t)) volume a b ∧
    A.dim * s.solar.J x z = ∫ t in a..b, s.solar.ticks A z (g t) := by
  obtain ⟨hi,he⟩ := ticks_layer_at (P := s.prismSystem A) s.solar (fun _ => rfl) z x _ hr
  have hl := sub_nonneg.mpr hab
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hl] at hi
  rw [← intervalIntegral.integral_of_le hl] at he
  let k t := s.solar.ticks A z (A.test x t)
  have hk : Set.EqOn (fun t => k (t + -a)) (fun t => s.solar.ticks A z (g t))
      (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    exact fun t ht => congrArg (s.solar.ticks A z) (h t ht)
  refine ⟨IntervalIntegrable.congr hk ?_, ?_⟩
  · simpa using hi.comp_add_right (-a)
  · rw [he, ← intervalIntegral.integral_congr_ae (.of_forall hk),
      intervalIntegral.integral_comp_add_right, add_neg_cancel]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
