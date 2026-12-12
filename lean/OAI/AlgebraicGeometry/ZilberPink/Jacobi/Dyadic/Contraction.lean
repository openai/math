module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Parabolic
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Contraction on parabolic
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.ParabolicTest

open OAI.NumberTheory.Transcendence Groups Pink Matrix Filter _root_.Topology
open scoped Matrix.Norms.Elementwise OAI.NumberTheory.Transcendence.MatrixUltra

variable {n : Type} [Fintype n] [DecidableEq n]

lemma scale {R : Type} [Field R] (w : n → ℤ) (t : Rˣ) (g : GL n R) (i j) :
    (weightDiag w t * g * (weightDiag w t)⁻¹).val i j =
      t.val ^ (w i - w j) * g.val i j := by
  rw [← map_inv,Units.val_mul,Units.val_mul,weightDiag_val,weightDiag_val,
    mul_diagonal,diagonal_mul,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val,zpow_sub₀ t.ne_zero,inv_zpow]
  ring

lemma scale_sub {R : Type} [Field R] (w : n → ℤ) (t : Rˣ) (g : GL n R) (i j) :
    ((weightDiag w t * g * (weightDiag w t)⁻¹).val - 1) i j =
      t.val ^ (w i - w j) * (g.val - 1) i j := by
  rw [Matrix.sub_apply,Matrix.sub_apply,scale,Matrix.one_apply]
  split
  · subst j; simp
  · simp

lemma early {f : ℂ → ℂ} (hf : Continuous f) (a : ℂ) (d : ℤ) (hd : d < 0)
    (e : ∀ t : ℂˣ, f t = t.val ^ d * a) : a = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = -((m+1 : ℕ) : ℤ) := ⟨(-d-1).toNat,by omega⟩
  have p (t : ℂˣ) : t.val ^ (m+1) * f t.val = a := by
    rw [e,zpow_neg,zpow_natCast,mul_inv_cancel_left₀ (pow_ne_zero _ t.ne_zero)]
  have h := (isClosed_eq ((continuous_id'.pow (m+1)).mul hf) (continuous_const (y := a))).mem_of_tendsto
    (show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin (fun t ht => p (.mk0 t ht)))
  change 0 ^ (m+1) * f 0 = a at h
  simpa using h.symm

variable {G : QGrp} {u : ℂˣ →* G} (A : ParabolicTest u)

lemma zero (g : group G) (h : Purity.Extends u (emb G g)) {i j}
    (d : A.w i < A.w j) : (A.read g.val).val i j = 0 := by
  obtain ⟨f,hf,e⟩ := h
  have cf : Continuous fun x => A.read (f x).val :=
    (continuous_const.mul (continuous_subtype_val.comp hf.continuous_euclidean)).mul continuous_const
  apply dAlg.injective
  rw [map_zero]
  change (dmap (A.read g.val)).val _ _ = 0
  rw [A.read_two]
  refine early ((Units.continuous_val.comp cf).matrix_elem i j) _ _ (sub_neg.mpr d) (fun t => ?_)
  change (A.read (f t).val).val _ _ = _
  rw [e,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_mul,map_inv,A.read_val,scale]

/-- Size near 1 in the weight basis. -/
def r (g : group G) := ‖(A.read g.val).val - 1‖

lemma cont : Continuous A.r :=
  ((Units.continuous_val.comp ((continuous_const.mul continuous_subtype_val).mul
    continuous_const)).sub continuous_const).norm

lemma shrink {t : ℚˣ} (ht : ‖(mult ℚ_[2] t).val‖ ≤ 1)
    (g : group G) (h : Purity.Extends u (emb G g)) (m : ℕ) :
    A.r (rat G (A.point t) ^ m * g * (rat G (A.point t) ^ m)⁻¹) ≤ A.r g := by
  unfold r
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_mul,map_inv,
    Subgroup.coe_pow,A.at_two, ← map_pow, A.read_μ, Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  rw [scale_sub]
  rcases lt_or_ge (A.w i) (A.w j) with d|d
  · rw [Matrix.sub_apply,A.zero g h d,Matrix.one_apply_ne (ne_of_apply_ne _ d.ne),sub_zero,
      mul_zero,norm_zero]
    exact norm_nonneg _
  rw [norm_mul,norm_zpow, Units.val_pow_eq_pow_val,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
      (zpow_le_one₀ (pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _) (pow_le_one₀ (norm_nonneg _) ht) (sub_nonneg.mpr d))).trans
    ((Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl i j)

lemma tiny : ∃ δ > 0, ∀ g, A.r g < δ → g ∈ K G := by
  let f (x : Mat G) := (A.b ℚ_[2]).val * x * (A.b ℚ_[2])⁻¹.val
  have e : f 1 = 1 := by simp [f]
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt f 1 from (show Continuous f by unfold f; fun_prop).continuousAt)
    (1/4) (by norm_num)
  refine ⟨δ,hδ,fun g hg => ?_⟩
  have b := h (x := (A.read g.val).val) (by rwa [dist_eq_norm])
  have eq : f (A.read g.val).val = g.val.val := by
    change ((A.b ℚ_[2]) * ((A.b ℚ_[2])⁻¹ * _ * (A.b ℚ_[2])⁻¹⁻¹) * _).val = _
    group
  rw [e,eq,dist_eq_norm] at b
  exact b.le

public lemma contracts {t : ℚˣ} (ht : ‖(mult ℚ_[2] t).val‖ ≤ 1) :
    ∃ U ∈ 𝓝 (1 : group G), ∀ g ∈ U, Purity.Extends u (emb G g) → ∀ m : ℕ,
      rat G (A.point t) ^ m * g * (rat G (A.point t) ^ m)⁻¹ ∈ K G := by
  obtain ⟨δ,hδ,h⟩ := A.tiny
  have e : A.r 1 = 0 := by simp [r]
  exact ⟨_, A.cont.continuousAt.preimage_mem_nhds (gt_mem_nhds (e.symm ▸ hδ)), fun g hg h' m =>
    h _ ((A.shrink ht g h' m).trans_lt hg)⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.ParabolicTest
