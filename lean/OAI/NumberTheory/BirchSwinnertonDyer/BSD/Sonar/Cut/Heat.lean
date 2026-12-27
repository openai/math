module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Dip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace remainder with exponential decay
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open Filter MeasureTheory Set Real
open scoped Topology

@[expose] def Cools (f : ℝ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ f =O[atTop] fun y => exp (-η*y)

namespace Cools

variable {f g : ℝ → ℝ}

lemma congr (h : Cools f) (e : f =ᶠ[atTop] g) : Cools g := by
  obtain ⟨η,a,b⟩ := h
  exact ⟨η,a,e.symm.isBigO.trans b⟩

private lemma weaken {c d : ℝ} (e : d ≤ c) :
    (fun y => exp (-c*y)) =O[atTop] fun y => exp (-d*y) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [one_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le]
  gcongr

lemma add (h : Cools f) (j : Cools g) : Cools (fun y => f y + g y) := by
  obtain ⟨c,a,b⟩ := h
  obtain ⟨d,e,j⟩ := j
  exact ⟨_,lt_min a e,(b.trans (weaken (min_le_left ..))).add
    (j.trans (weaken (min_le_right ..)))⟩

lemma neg (h : Cools f) : Cools (fun y => -f y) := by
  obtain ⟨c,a,b⟩ := h
  exact ⟨c,a,b.neg_left⟩

lemma sub (h : Cools f) (j : Cools g) : Cools (fun y => f y - g y) :=
  h.add j.neg

lemma light (h : Cools f) (m : Measurable f)
    (loc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) : Light f := by
  have i : IntegrableOn f (Ioi 0) := by
    obtain ⟨η,a,b⟩ := h
    obtain ⟨C,c⟩ := b.bound
    obtain ⟨B,d⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and c)
    have e := (d _ le_rfl).1
    rw [← Ioc_union_Ioi_eq_Ioi e]
    refine (loc B e).1.union
      (((integrableOn_exp_mul_Ioi (neg_neg_of_pos a) B).integrable.norm.const_mul C).mono'
        m.aestronglyMeasurable ?_)
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => (d _ (le_of_lt hy)).2
  refine ⟨m,i.integrable.mono (m.div (measurable_const.add measurable_id)).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [norm_div, Real.norm_of_nonneg (show 0 ≤ 1+y by positivity)]
  exact div_le_self (norm_nonneg _) (by linarith)

/-- Holomorphic continuation of drop to a strip past the axis. -/
lemma extension (h : Cools f) (m : Measurable f)
    (loc : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable f volume 0 b) :
    ∃ (δ : ℝ) (H : ℂ → ℂ), 0 < δ ∧ AnalyticOnNhd ℂ H {z | -δ < z.re} ∧
      ∀ x : ℝ, H x = (drop f x : ℂ) := by
  obtain ⟨η,a,b⟩ := h
  let d := η/2
  have dp : 0 < d := half_pos a
  let g y := f y * exp (d*y)
  have k : Cools g := by
    refine ⟨d,dp,?_⟩
    have u := b.mul (Asymptotics.isBigO_refl (fun y => exp (d*y)) atTop)
    simpa only [← Real.exp_add, ← add_mul, show -η+d = -d by unfold d; ring] using u
  have l := k.light (by unfold g; fun_prop) (fun r hr => (loc r hr).mul_continuousOn (by fun_prop))
  refine ⟨d,fun z => z * castDrop g (z+d),dp,?_,?_⟩
  · intro z hz
    have : 0 < (z+d).re := by change -d < z.re at hz; simp; linarith
    exact analyticAt_id.mul
      ((analytic_castDrop l.meas l.pay_exp _ this).comp
        (f := fun z : ℂ => z+d) (analyticAt_id.add analyticAt_const))
  · intro x
    rw [drop, Complex.ofReal_mul, ← integral_complex_ofReal]
    unfold castDrop g
    push_cast
    simp_rw [mul_assoc, ← Complex.exp_add, show ∀ y : ℝ, (d:ℂ)*y + -(x+d)*y = -x*y by intro;ring]

end Cools

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
