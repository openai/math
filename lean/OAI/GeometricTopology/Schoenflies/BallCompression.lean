module

public import OAI.GeometricTopology.Schoenflies.ProperQuotient

/-! Radial compression maps a normed space onto an open ball and fixes a smaller concentric ball. -/

namespace OAI

@[expose] public section
namespace GeometricTopology.Schoenflies.BallCompression
open Topology Filter Set Function Metric TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a d : ℝ}
variable (ha : 0 < a) (had : a < d)
noncomputable section
def factor (a d t : ℝ) := d / (d+max 0 (t-a))
include ha had
lemma denominator_pos (t : ℝ) : 0 < d + max 0 (t-a) :=
    add_pos_of_pos_of_nonneg (ha.trans had) (le_max_left ..)
omit ha in
lemma lt_denominator (t : ℝ) : t < d+max 0 (t-a) := by
 have := le_max_right 0 (t-a); linarith
theorem factor_pos (t : ℝ) : 0<factor a d t := div_pos (ha.trans had) (denominator_pos ha had _)
theorem radius_lt (t : ℝ) : factor a d t*t < d := by
 rw [factor, ← mul_div_right_comm, div_lt_iff₀ (denominator_pos ha had _)]
 exact mul_lt_mul_of_pos_left (lt_denominator had _) (ha.trans had)
def compress (a d : ℝ) (x : E) := factor a d ‖x‖ • x
theorem norm_compress (x : E) : ‖compress a d x‖ = factor a d ‖x‖ * ‖x‖ := by
 rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos ha had _)]
theorem compress_eq_self {x : E} (t : ‖x‖ ≤ a) : compress a d x = x := by
 rw [compress, factor, max_eq_left (by linarith), add_zero, div_self (ha.trans had).ne', one_smul]
lemma outer_bound {t : ℝ} (e : a < t) : a < factor a d t * t := by
 unfold factor; rw [max_eq_right (sub_nonneg.mpr e.le),← mul_div_right_comm, lt_div_iff₀ (by linarith)]
 nlinarith
theorem compress_mem (x : E) : compress a d x ∈ ball (0 : E) d := mem_ball_zero_iff.mpr
 ((norm_compress ha had _).trans_lt (radius_lt ha had _))
def targetBall := ball (0 : E) d
def inverseFactor (y : E) := max 1 ((d-a)/(d-‖y‖))
def expand (y : (targetBall (E := E) (d := d) : Set E)) := @inverseFactor E _ a d y.val • y.val
theorem forward_backward (x : E) : expand (a := a)
    (d := d) ⟨compress a d x, compress_mem ha had x⟩ = x := by
 unfold expand inverseFactor; dsimp only
 rcases le_or_gt ‖x‖ a with k|k
 · rw [compress_eq_self ha had k, max_eq_left ((div_le_one (by linarith)).mpr (by linarith)), one_smul]
 have v : a < ‖compress a d x‖ := by rw [norm_compress ha had x]; exact outer_bound ha had k
 have m := mem_ball_zero_iff.mp (compress_mem ha had x)
 rw [max_eq_right ((one_le_div (by linarith)).mpr (by linarith)), norm_compress ha had x,
   compress, factor, max_eq_right (sub_nonneg.mpr k.le), smul_smul]
 rw [show (d-a)/(d-d/(d+(‖x‖-a))*‖x‖)*(d/(d+(‖x‖-a))) = 1 from by
     field_simp [ne_of_gt (show 0 < d+(‖x‖-a) by linarith)]
     ring_nf
     field_simp [ne_of_gt (show -(d*a)+d^2>0 by nlinarith) ]; exact div_self (mul_ne_zero (ha.trans had).ne' (by linarith)), one_smul]
theorem backward_forward (y : (targetBall (E := E) (d := d) : Set E)) : compress a d
    (expand (a := a) (d := d) y) = y.val := by
 have m := mem_ball_zero_iff.mp y.prop
 have h := (show 0<d-‖y.val‖ by linarith)
 unfold expand inverseFactor
 rcases le_or_gt ‖y.val‖ a with e|e
 · rw [max_eq_left ((div_le_one h).mpr (by linarith)), one_smul, compress_eq_self ha had e]
 have v : 1 ≤ (d-a)/(d-‖y.val‖) := (one_le_div h).mpr (by linarith)
 have u : a ≤ (d-a)/(d-‖y.val‖)*‖y.val‖ := e.le.trans (le_mul_of_one_le_left (norm_nonneg _) v)
 rw [max_eq_right v, compress, factor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
   max_eq_right (sub_nonneg.mpr u), smul_smul]
 rw [show d/(d+((d-a)/(d-‖y.val‖)*‖y.val‖-a))*((d-a)/(d-‖y.val‖)) = 1 from by
      have A : d + ((d-a)/(d-‖y.val‖)*‖y.val‖-a) > 0 := by nlinarith
      field_simp
      ring_nf
      field_simp [ne_of_gt (show -(d*a)+d^2>0 by nlinarith) ]; exact div_self (mul_ne_zero (ha.trans had).ne' (by linarith)), one_smul]
def ballHomeomorph : E≃ₜ (targetBall (E:=E) (d:=d):Set E) where
 toFun x := ⟨compress a d x, compress_mem ha had x⟩
 invFun := expand (a := a) (d := d)
 left_inv := forward_backward ha had
 right_inv y := Subtype.ext (backward_forward ha had y)
 continuous_invFun := by
   unfold expand inverseFactor; fun_prop (disch := intro x; exact (sub_pos.mpr (mem_ball_zero_iff.mp x.prop)).ne')
 continuous_toFun := by
   unfold compress factor; fun_prop (disch := intro x; exact (denominator_pos ha had _).ne')

theorem exists_compression_at (e : E) :
 ∃ k : E→E, IsOpenEmbedding k ∧ k =ᶠ[𝓝 e] id ∧ range k⊆ball e d := by
 let W0 := Homeomorph.addRight e; let n := ballHomeomorph (E := E) ha had; let i : targetBall (d := d) (E := E) → E := Subtype.val
 refine ⟨W0 ∘ i ∘ n ∘ W0.symm, W0.isOpenEmbedding.comp ((isOpen_ball.isOpenEmbedding_subtypeVal).comp
   (n.isOpenEmbedding.comp W0.symm.isOpenEmbedding)), ?_, ?_⟩
 · filter_upwards [Metric.ball_mem_nhds e ha] with y hy
   change compress a d (y+ -e) + e = y
   rw [compress_eq_self ha had ((by simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using (show _ from hy)) : ‖y+ -e‖<a).le,
     add_assoc, neg_add_cancel, add_zero]
 rintro _ ⟨x, rfl⟩
 change compress a d (x+ -e) + e ∈ _
 have v := compress_mem ha had (x-e)
 simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using v

omit ha had
variable {Y : Type*} [TopologicalSpace Y]
theorem exists_embedding_into_nhds {i : Y → E} (h : IsOpenEmbedding i) (b : Y) (U : Set Y)
    (o : U ∈ 𝓝 b) :
 ∃ k : Y→Y, IsOpenEmbedding k ∧ k =ᶠ[𝓝 b] id ∧ range k⊆U := by
 obtain ⟨d, j, p⟩ := Metric.mem_nhds_iff.mp (h.image_mem_nhds.mpr o)
 obtain ⟨a, t, t'⟩ := exists_between j
 obtain ⟨k, m, l, v⟩ := exists_compression_at t t' (i b)
 let V : Y → range i := fun x => ⟨k (i x), image_subset_range i U (p (v (mem_range_self _)))⟩
 let L := h.toIsEmbedding.toHomeomorph
 let F := L.symm ∘ V
 have w (x : Y) : i (F x) = k (i x) := congrArg Subtype.val (L.apply_symm_apply (V x))
 refine ⟨F,.of_comp F h (by rw [show i ∘ F = k ∘ i from funext w]; exact m.comp h), ?_, ?_⟩
 · filter_upwards [h.continuous.continuousAt.preimage_mem_nhds l] with x u
   exact h.injective ((w x).trans u)
 rintro _ ⟨x, rfl⟩
 exact (h.injective.mem_set_image).mp (by rw [w]; exact p (v (mem_range_self _)))
end
end GeometricTopology.Schoenflies.BallCompression

end

end OAI
