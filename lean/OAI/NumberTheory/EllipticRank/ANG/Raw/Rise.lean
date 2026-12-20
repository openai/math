module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Copy
public import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory.Proof Wind
open ProbabilityTheory MeasureTheory

variable {ι : Type} [Fintype ι] {k : Sector ι} {f : Face ι}
local notation "μ" => stdGaussian (Space ι)

private lemma int (f : Face ι) : Integrable (fun p => |f (mom ι p)|) μ := by
  simpa only [dual_inner] using (Gaussian.integ (dual ι f)).abs

private lemma fee (f : Face ι) :
    rootTau * (∫ p, |f (mom ι p)| ∂μ) = 2 * ‖dual ι f‖ := by
  simpa only [dual_inner,rootTau] using Gaussian.abs_projection (dual ι f)

private lemma compare (h : Space ι → ℝ) (hi : Integrable h μ) (h0 : ∀ p, 0 ≤ h p)
    (hf : ∀ p, mom ι p ∈ k.cone → f (mom ι p) ≤ h p) :
    rise k f ≤ rootTau * (∫ p, h p ∂μ) := by
  apply le_trans (tilt_homogeneous k (fun p => max (f p) 0) (by fun_prop)
    (fun _ => le_max_right ..)
    (fun p r hr => by simp [mul_max_of_nonneg _ _ hr])).le
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ hi ?_) rootTau_pos.le
  · exact .of_forall fun p => Set.indicator_nonneg (fun _ _ => le_max_right ..) _
  · filter_upwards with p
    have nn := h0 p
    by_cases m : mom ι p ∈ k.cone
    · simpa [m] using max_le (hf p m) nn
    · simpa [m]

lemma rise_nonneg (k : Sector ι) (f : Face ι) : 0 ≤ rise k f :=
  integral_nonneg fun _ => le_max_right ..

lemma rise_le (k : Sector ι) (f : Face ι) : rise k f ≤ 2 * ‖dual ι f‖ :=
  (compare _ (int f) (fun _ => abs_nonneg _) (fun _ _ => le_abs_self _)).trans (fee f).le

lemma rise_quadratic (m : k.carrier ⊆ side f) (g : Face ι) :
    ‖dual ι f‖ * rise k (f+g) ≤ 2 * ‖dual ι g‖^2 := by
  let h (p : Space ι) :=
    |(f+g) (mom ι p)| + |(f-g) (mom ι p)| - (|f (mom ι p)| + |f (mom ι p)|)
  have r : rise k (f+g) ≤ rootTau * ∫ p, h p ∂μ := by
    apply compare
    · exact ((int _).add (int _)).sub ((int _).add (int _))
    · intro p
      simp only [h, add_apply, sub_apply]
      generalize f (mom ι p) = a
      generalize g (mom ι p) = b
      grind
    · intro p mp
      have e : f (mom ι p) ≤ 0 := by
        obtain ⟨t,t0,x,mx,w⟩ := mp
        rw [w,map_smul]
        exact mul_nonpos_of_nonneg_of_nonpos t0 (m mx)
      simp only [h, add_apply, sub_apply, abs_of_nonpos e]
      generalize f (mom ι p) = a
      generalize g (mom ι p) = b
      grind
  apply (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans
  unfold h
  rw [integral_sub,integral_add (int _) (int _),integral_add (int _) (int _),
    mul_sub rootTau,mul_add rootTau,mul_add rootTau, fee,fee,fee,map_add,map_sub]
  · generalize dual ι f = a
    generalize dual ι g = b
    nlinarith only [sq_nonneg (‖a+b‖ - ‖a‖), sq_nonneg (‖a-b‖ - ‖a‖),
      parallelogram_law_with_norm ℝ a b]
  · exact (int _).add (int _)
  · exact (int _).add (int _)
end OAI.NumberTheory.EllipticRank.ANG
