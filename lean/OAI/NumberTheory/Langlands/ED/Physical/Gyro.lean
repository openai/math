module

public import OAI.NumberTheory.Langlands.ED.Physical.Quaternion
public import OAI.NumberTheory.Langlands.ED.Physical.Stabilizer

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped Quaternion RealInnerProductSpace


private lemma iso (f : ℍ → ℍ) (h : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) :
    ∃ u : ℍ ≃ₗᵢ[ℝ] ℍ, ∀ x, u x = f x := by
  let g : ℍ →ₗ[ℝ] ℍ := {
    toFun := f
    map_add' x y := by
      rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
      ring
    map_smul' c x := by
      rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
        real_inner_smul_right,h,RingHom.id_apply]
      ring
  }
  exact ⟨(g.isometryOfInner h).toLinearIsometryEquiv rfl,fun _ => rfl⟩

variable {f : Labels → Label}

lemma Preserves.extend (p : Preserves f) :
    ∃ u : ℍ ≃ₗᵢ[ℝ] ℍ, ∀ x : Labels, u (quat x.val) = quat (f x) := by
  have r (x y : Labels) : ⟪quat (f x),quat (f y)⟫ = ⟪quat x.val,quat y.val⟫ := by
    rw [Quaternion.inner_def,Quaternion.inner_def]
    have h := p.metric x y
    rw [halo_quat,quat_mul,quat_star,halo_quat,quat_mul,quat_star] at h
    linarith
  choose s hs using normalize
  let g (x : ℍ) := ‖x‖ • quat (f (s x))
  have k (x y) : ⟪g x,g y⟫ = ⟪x,y⟫ := by
    unfold g
    rw [real_inner_smul_left,real_inner_smul_right,r,
      ← real_inner_smul_right,← real_inner_smul_left,hs,hs]
  obtain ⟨u,e⟩ := iso g k
  refine ⟨u,fun x => ?_⟩
  have j : s (quat x.val) = x := by
    apply Subtype.ext
    apply quat.injective
    simpa [norm_label x] using hs (quat x.val)
  rw [e]; unfold g; rw [norm_label,one_smul,j]

private lemma rotate (x y : ℍ) : (x*y).re = (y*x).re := by
  simp
  ring

lemma Preserves.triple_quat (p : Preserves f) (x y z : Labels) :
    ⟪quat (f y) * quat (f z), quat (f x)⟫ =
      ⟪quat y.val * quat z.val,quat x.val⟫ := by
  have h := p.triple x y z
  simp only [halo_quat,quat_mul,quat_star] at h
  rw [Quaternion.inner_def,rotate,Quaternion.inner_def,rotate _ (star (quat x.val))]
  linarith

lemma Preserves.multiplicative (p : Preserves f) :
    ∃ u : ℍ ≃ₗᵢ[ℝ] ℍ, (∀ x y, u (x*y) = u x * u y) ∧
      ∀ x : Labels, u (quat x.val) = quat (f x) := by
  obtain ⟨u,e⟩ := p.extend
  refine ⟨u,fun x y => ?_,e⟩
  apply ext_inner_right ℝ
  intro z'
  obtain ⟨z,rfl⟩ := u.surjective z'
  rw [u.inner_map_map]
  obtain ⟨a,ha⟩ := normalize x
  obtain ⟨b,hb⟩ := normalize y
  obtain ⟨c,hc⟩ := normalize z
  rw [← ha,← hb,← hc]
  simp only [map_smul,smul_mul_assoc,mul_smul_comm,real_inner_smul_left,real_inner_smul_right,
    e,p.triple_quat]

end OAI.NumberTheory.Langlands.ED.Physical
