module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Walls
public import OAI.NumberTheory.Langlands.Bose.NuAPI

/-! Limits of premium gains via Bose intensity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

open ArithmeticIntersections.Measurements
variable [Fintype ι] [NuAPI]

theorem limit {F : ℕ → Mom ι → ℝ} {f g : Mom ι → ℝ}
    (ct : ∀ n, Continuous (F n)) (hf : Integrable f (Λ (Mom ι)))
    (ae : ∀ᵐ x ∂(Λ (Mom ι)), ∀ᶠ n in atTop, F n x = f x)
    (hg : Integrable g (Λ (Mom ι))) (bound : ∀ᶠ n in atTop, ∀ x, ‖F n x‖ ≤ g x) :
    Tendsto (fun n => ∫ x, F n x ∂(nu _ (T n))) atTop (𝓝 (∫ x, f x ∂(Λ _))) := by
  have api := NuAPI.law (Mom ι)
  have dct : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂(Λ _)) atTop (𝓝 0) := by
    rw [← integral_zero (μ := Λ (Mom ι)) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => g x + ‖f x‖)
      (.of_forall fun n => ((ct n).aestronglyMeasurable.sub hf.1).norm) ?_
      (hg.add hf.norm) ?_
    · refine bound.mono (fun n b => .of_forall fun x => ?_)
      rw [norm_norm]
      exact (norm_sub_le ..).trans (add_le_add (b _) le_rfl)
    · refine ae.mono (fun x hx => tendsto_const_nhds.congr' ?_)
      filter_upwards [hx] with n hn
      simp [hn]
  have gap : Tendsto (fun n =>
      (∫ x, F n x ∂(nu _ (T n))) - ∫ x, f x ∂(nu _ (T n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ dct
    filter_upwards [bound] with n b
    have l := api.le (T n)
    have i := hg.mono' (ct n).aestronglyMeasurable (.of_forall b)
    rw [← integral_sub (i.mono_measure l) (hf.mono_measure l)]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_measure l (.of_forall fun _ => norm_nonneg _) (i.sub hf).norm)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    gap.add ((api.tendsto hf).comp T_lim)

variable {a : ℝ} (ha : 0 < a) (ready : Ready ι a)
include ha ready

theorem mark_rate (B : Bundle ι) (c : ℝ≥0) (h : ℝ) :
    Rate z (bill a (raise B c h) - bill a (stock B)) (∫ x, gain a B c h x ∂(Λ _)) := by
  have ct (n) : Continuous (changeMark a B c h n) :=
    continuous_const.mul ((cash_continuous ..).sub (cash_continuous ..))
  have lim := limit ct (gain_integrable ha B c h)
    ((regular_ae _ a).mono fun _ r => mark_event a B c h r)
    (guard ha _) (mark_bound B c h ha)
  apply lim.congr'
  filter_upwards [ready (raise B c h),ready (stock B)] with n x y
  rw [Pi.sub_apply,bill,bill,← integral_sub x y, ← integral_const_mul]
  rfl

theorem overlap_rate (B : Bundle ι) (d : Dir ι) (b : ℝ) :
    Rate z (bill a (red B d b) + bill a (blue B d b) -
      bill a (stock B) - bill a (both B d b)) 0 := by
  have ct (n) : Continuous (overlap a B d b n) := continuous_const.mul
    ((((cash_continuous ..).add (cash_continuous ..)).sub (cash_continuous ..)).sub
      (cash_continuous ..))
  have lim := limit ct (f := fun _ => 0) (integrable_zero _ _ _)
    ((axis_ae d b).mono fun _ ne => overlap_event a B d b ne)
    (guard ha _) (.of_forall (overlap_bound B d b ha))
  rw [integral_zero] at lim
  apply lim.congr'
  filter_upwards [ready (red B d b), ready (blue B d b),
    ready (stock B),ready (both B d b)] with n x y u v
  simp only [Pi.sub_apply,Pi.add_apply,bill]
  have h := integral_sub (x.add y) u
  have k := integral_sub ((x.add y).sub u) v
  simp only [Pi.add_apply] at h
  simp only [Pi.sub_apply,Pi.add_apply] at k
  rw [← integral_add x y, ← h, ← k, ← integral_const_mul]
  rfl

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
