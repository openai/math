module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Mean
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.WordForm
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer

/-!
# Euler convergence and fourth moments of grade means
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet Filter Topology
variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Complete] [C.Linear KB]
    {u : Ultrafilter ℕ} {S : Finset TBin} {s : ℕ → Sample C β}

namespace ValidSeq
variable (h : ValidSeq u S s)
include h

theorem tendsto_centeredE : Tendsto (fun i => (s i).centeredE) u (𝓝 0) := by
  rw [Euler.tendsto_nhds_iff_probe]
  rintro ⟨_,x⟩ ⟨_,y⟩
  exact h.tendsto_centeredE_sq x y

open scoped Matrix.Norms.Frobenius in
theorem fourth :
    ∃ B, ∀ᶠ i in u, ∑ α, (s i).chain.mass α * ‖(s i).g α‖ ^ 4 ≤ B := by
  obtain ⟨B,hB⟩ := h.labels.fourth
  refine ⟨B,(eventually_map.mp hB).mono fun i hi => le_trans (Finset.sum_le_sum fun α _ => ?_) hi⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((Form.norm_le_iff (norm_nonneg _)).mpr fun _ => le_rfl) _)
    ((s i).chain.mass_nonneg α)

theorem exists_tendsto_e : ∃ E, Tendsto (fun i => (s i).e) u (𝓝 E) := by
  let K := ‖(Form.Q : β.Form (Fin 2) →L[ℝ] _)‖
  have hK : 0 ≤ K := by unfold K; positivity
  let g (i : ℕ) := ∑ α, (s i).chain.mass α • Form.Q ((s i).g α) ((s i).g α)
  obtain ⟨B,hB⟩ := h.fourth
  have hb : ∀ᶠ i in u, g i ∈ Metric.closedBall 0 (K * (1+B)) := by
    filter_upwards [hB] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (h.valid i).total_mass.le hi) hK))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have hm := (s i).chain.mass_nonneg α
    rw [norm_smul, Real.norm_of_nonneg hm, ← mul_one_add, mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ hm
    refine (Form.Q.le_opNorm₂ ..).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith [sq_nonneg (‖(s i).g α‖ ^ 2 - 1)]
  obtain ⟨E,_,hE⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr hb)
  exact ⟨_, (h.tendsto_centeredE.add (show Tendsto g u (𝓝 E) from hE)).congr
    (fun _ => sub_add_cancel _ _)⟩

variable {I : Type} [Fintype I] [Nonempty I]

omit h in
private theorem lin_fourth (L : (I → β.Form (Fin 2)) →L[ℝ] ℝ) (f) :
    L f ^ 4 ≤ ‖L‖ ^ 4 * ∑ j, ‖f j‖ ^ 4 := by
  rw [← (show Even 4 from ⟨2,rfl⟩).pow_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (L.le_opNorm f) 4).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖) Finset.univ_nonempty
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) hj)
  exact pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun k => hm k (Finset.mem_univ k)) _

theorem fourth_word [DecidableEq I] (x : I × Fin 2 → ℝ) :
    ∃ B, ∀ᶠ i in u, ∑ α, (s i).weight α * ((s i).wordG α).quad x ^ 4 ≤ B := by
  let L : (I → β.Form (Fin 2)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (∑ j, (β.sq (fun k => x (j,k))).dot.comp (LinearMap.proj j))
  obtain ⟨B,hB⟩ := h.fourth
  refine ⟨‖L‖ ^ 4 * (∑ _ : I, B), hB.mono fun i hi => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ((h.valid i).weight_proj (fun a => ‖(s i).g a‖ ^ 4) j).le.trans hi)
    (by positivity))
  rw [Finset.sum_comm (f := fun (j : I) α => _), Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← Finset.smul_sum, smul_eq_mul, mul_left_comm (‖L‖ ^ 4)]
  apply mul_le_mul_of_nonneg_left _ ((s i).weight_nonneg α)
  have e : ((s i).wordG α).quad x = L ((s i).g ∘ α) := by
    simp [wordG, Form.quad_word, L, β.sq_dot]
  rw [e]
  exact lin_fourth L _

end ValidSeq
end OAI.NumberTheory.BSD.RADCOM.C11.Sample
