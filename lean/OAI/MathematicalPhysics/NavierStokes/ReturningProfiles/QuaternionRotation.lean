module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations
public import OAI.Analysis.VectorCalculus.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.Covering.Quotient

/-!
# Rotation by unit quaternion

Conjugation on imaginary quaternions gives the standard double cover of the
proper rotation group. We will use this same model for axis-angle geometry,
for analytic dependence of rotations and, in §17, for covering space theory.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Quaternion Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
open Set

/-- The group of unit quaternions. -/
abbrev Rotor : Type := Metric.sphere (0 : ℍ) 1

-- Cache costly synthesis (instance alias).
@[reducible] local instance : One Rotor := (inferInstance : Group Rotor).toOne

namespace Rotor

/-- Identify vectors with imaginary quaternions. -/
def im : R3 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun x := ⟨0, x 0, x 1, x 2⟩
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }

/-- Vector part of a quaternion. -/
def vec : ℍ →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun q := !₂[q.imI, q.imJ, q.imK]
      map_add' := by intros; ext i; fin_cases i <;> simp
      map_smul' := by intros; ext i; fin_cases i <;> simp }

private theorem im_def (x : R3) : im x = ⟨0, x 0, x 1, x 2⟩ := rfl
private theorem vec_def (q : ℍ) : vec q = !₂[q.imI, q.imJ, q.imK] := rfl

theorem vec_real (x : ℝ) : vec (x : ℍ) = 0 := by
  ext i; fin_cases i <;> rfl

theorem vec_im (x : R3) : vec (im x) = x := by
  ext i; fin_cases i <;> rfl

theorem re_im (x : R3) : (im x).re = 0 := by rw [im_def]

theorem parts (q : ℍ) : (q.re : ℍ) + im (vec q) = q := by
  ext <;> simp [im_def, vec_def]

theorem norm_sq (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + ‖vec q‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← dot_self]
  simp [Quaternion.normSq_def', vec_def, dot, Fin.sum_univ_three]
  ring

theorem norm_im (x : R3) : ‖im x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_sq, re_im, vec_im]; simp)

private theorem vec_mul (q r : ℍ) :
    vec (q * r) = q.re • vec r + r.re • vec q + cross (vec q) (vec r) := by
  ext i
  fin_cases i <;> simp [cross, vec_def] <;> ring

private theorem vec_star (q : ℍ) : vec (star q) = -vec q := by
  ext i; fin_cases i <;> simp [vec_def]

private theorem commutator (q : ℍ) (x : R3) :
    q * im x - im x * q = im ((2 : ℝ) • cross (vec q) x) := by
  have h : (q * im x - im x * q).re = 0 := by simp [mul_comm]
  convert (parts (q * im x - im x * q)).symm using 1
  rw [h, Quaternion.coe_zero, zero_add]
  rw [vec.map_sub, vec_mul, vec_mul, vec_im, cross_skew x]
  congr 1
  rw [two_smul ℝ]
  abel

/-- Quadratic formula on all quaternions. -/
def rot (q : ℍ) : R3 →L[ℝ] R3 :=
  let m := ContinuousLinearMap.mul ℝ ℍ
  vec.comp ((m.flip (star q)).comp ((m q).comp im))

private theorem im_rot (q : ℍ) (x : R3) : im (rot q x) = q * im x * star q := by
  have h : (q * im x * star q).re = 0 := by
    rw [← Quaternion.star_eq_neg, star_mul, star_mul,
      Quaternion.star_eq_neg.mpr (re_im x)]
    simp [mul_assoc]
  have := parts (q * im x * star q)
  rw [h, Quaternion.coe_zero, zero_add] at this
  exact this

private def isom (q : Rotor) : R3 →ₗᵢ[ℝ] R3 where
  toLinearMap := rot q.1
  norm_map' x := by
    change ‖rot q.1 x‖ = _
    rw [← norm_im (rot _ _), im_rot, norm_mul, norm_mul, norm_star, norm_im]
    simp

private theorem im_injective : Function.Injective im :=
  Function.LeftInverse.injective vec_im

theorem contDiff_rot {n} : ContDiff ℝ n rot :=
  letI : StarModule ℝ ℍ := ⟨by intros; ext <;> simp⟩
  contDiff_const.clm_comp
    (((ContinuousLinearMap.mul ℝ ℍ).flip.contDiff.comp (starL' ℝ).contDiff).clm_comp
      ((ContinuousLinearMap.mul ℝ ℍ).contDiff.clm_comp contDiff_const))

/-- Spin covering via quaternion conjugation. -/
def spin : Rotor →* O3 where
  toFun q := (isom q).toLinearIsometryEquiv rfl
  map_one' := LinearIsometryEquiv.ext fun x => by
    change rot 1 x = x
    apply im_injective
    rw [im_rot, star_one, one_mul, mul_one]
  map_mul' q r := LinearIsometryEquiv.ext fun x => by
    change rot (q.1 * r.1) x = rot q.1 (rot r.1 x)
    apply im_injective
    rw [im_rot, im_rot, im_rot, star_mul]
    simp only [mul_assoc]

theorem op_spin (q : Rotor) : O3.op (spin q) = rot q.1 := by rfl

@[fun_prop] theorem continuous_spin : Continuous spin :=
  O3.isometry_op.isEmbedding.continuous_iff.mpr
    ((contDiff_rot (n := 1)).continuous.comp continuous_subtype_val)

@[simp] theorem spin_neg (q : Rotor) : spin (-q) = spin q := by
  refine LinearIsometryEquiv.ext fun x => im_injective ?_
  change im (rot (-q.1) x) = im (rot q.1 x)
  rw [im_rot, im_rot]
  simp

private theorem im_spin_sub (q : Rotor) (x : R3) :
    im (spin q x - x) = im ((2 : ℝ) • cross (vec q.1) x) * star q.1 := by
  change im (rot q.1 x - x) = _
  rw [map_sub, im_rot, ← commutator, sub_mul, mul_assoc (im x),
    Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

theorem spin_apply (q : Rotor) (x : R3) :
    spin q x = x + (2 : ℝ) •
      (q.1.re • cross (vec q.1) x + cross (vec q.1) (cross (vec q.1) x)) := by
  have h := congrArg vec (im_spin_sub q x)
  rw [vec_im, vec_mul, re_im, zero_smul, zero_add, vec_im, vec_star,
    Quaternion.re_star, cross_skew _ (-vec q.1), cross_neg_left, neg_neg,
    cross_smul_right, smul_comm, ← smul_add] at h
  exact sub_eq_iff_eq_add'.mp h

theorem kernel (q : Rotor) (h : spin q = 1) : q = 1 ∨ q = -1 := by
  have z : vec q.1 = 0 := by
    refine cross_ext fun x => ?_
    have := congrArg norm (im_spin_sub q x)
    rw [norm_mul, norm_im, norm_im, norm_smul] at this
    simpa [h] using this.symm
  have n := norm_sq q.1
  have p := parts q.1
  simp [z] at n p
  rcases sq_eq_one_iff.mp n.symm with h | h
  · left; exact Subtype.ext (by rw [← p, h]; simp)
  · right; exact Subtype.ext (by rw [← p, h]; simp)

theorem quat_dim : Module.finrank ℝ ℍ = 4 := by
  rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq]; simp

instance : PathConnectedSpace Rotor :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by rw [quat_dim]; decide)) _ zero_le_one)

@[simp] theorem det_spin (q : Rotor) : O3.det (spin q) = 1 := by
  have hc : IsClopen {Q | O3.det Q = 1} :=
    ⟨isClosed_eq O3.continuous_det continuous_const, O3.isOpen_proper⟩
  exact eq_univ_iff_forall.mp ((hc.preimage continuous_spin).eq_univ ⟨1, by simp⟩) q

private def HasLift (Q : O3) : Prop :=
  ∃ q, ∀ x : R3, spin q x = O3.det Q • Q x

private theorem lift_one : HasLift 1 := ⟨1, by simp⟩

open Submodule in
private theorem lift_householder (a : R3) :
    HasLift (reflection (ℝ ∙ a)ᗮ) := by
  by_cases ha : a = 0
  · have : reflection (ℝ ∙ a)ᗮ = 1 := by
      apply LinearIsometryEquiv.ext; intro x
      rw [reflection_orthogonal_apply, reflection_singleton_apply, ha]; simp
    rw [this]
    exact lift_one
  have d : O3.det (reflection (ℝ ∙ a)ᗮ) = -1 := by
    change (reflection _).toLinearMap.det = _
    rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton ha, pow_one]
  let v := ‖a‖⁻¹ • a
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, ha]
  have e : ℝ ∙ v = ℝ ∙ a := span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr ha))) _
  refine ⟨⟨im v, by simp [norm_im, hv]⟩, fun x => ?_⟩
  rw [d, reflection_orthogonal_apply, ← congrArg (fun K : Submodule ℝ R3 => K.reflection) e,
    reflection_singleton_apply, spin_apply]
  simp only [re_im, vec_im, cross_cross_right, dot_self, dot_eq_inner, hv]
  norm_num; module

theorem surj (Q : O3) (hQ : O3.det Q = 1) : ∃ q, spin q = Q := by
  suffices HasLift Q by
    obtain ⟨q, h⟩ := this
    exact ⟨q, LinearIsometryEquiv.ext fun x => by rw [h, hQ, one_smul]⟩
  clear hQ
  obtain ⟨l, -, rfl⟩ := Q.reflections_generate_dim
  induction l with
  | nil => exact lift_one
  | cons a l ih =>
    obtain ⟨p, hp⟩ := lift_householder a
    obtain ⟨q, hq⟩ := ih
    refine ⟨p * q, fun x => ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, map_mul]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hp, hq, map_smul, mul_smul]

end Rotor

/-! ## The double covering -/

@[expose] section
/-- Proper rotations. -/
def SO3 : Subgroup O3 := O3.det.ker

namespace SO3

open Rotor

/-- Restriction of spin. -/
def cover : Rotor →* SO3 := spin.codRestrict SO3 det_spin

lemma onto : Function.Surjective cover := fun Q ↦
  let ⟨r, hr⟩ := Rotor.surj Q Q.prop
  ⟨r, Subtype.ext hr⟩

lemma continuous : Continuous cover := continuous_induced_rng.mpr continuous_spin

instance : CompactSpace SO3 :=
  isCompact_iff_compactSpace.mp (isClosed_eq O3.continuous_det continuous_const).isCompact

instance : PathConnectedSpace SO3 := onto.pathConnectedSpace continuous

lemma ker_card : Nat.card cover.ker = 2 := by
  have e : (cover.ker : Set Rotor) = {1, -1} := by
    ext r
    constructor
    · intro h
      exact kernel r (congrArg Subtype.val (show cover r = 1 from h))
    · rintro (rfl | rfl)
      · exact cover.map_one
      · exact Subtype.ext ((spin_neg _).trans spin.map_one)
  change Nat.card (cover.ker : Set Rotor) = 2
  rw [e, Nat.card_coe_set_eq]
  refine Set.ncard_pair (fun h ↦ ?_)
  have : (1 : ℝ) = -1 := congrArg (fun r : Rotor ↦ r.val.re) h
  norm_num at this

lemma quotientCover : IsQuotientCoveringMap cover cover.ker := by
  have : Finite cover.ker := Nat.finite_of_card_ne_zero (by rw [ker_card]; decide)
  exact (continuous.isClosedMap.isQuotientMap continuous onto)
    |>.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (Set.Finite.isDiscrete this)

lemma double (Q : SO3) : Nat.card (cover ⁻¹' {Q}) = 2 := by
  obtain ⟨r, hr⟩ := onto Q
  exact (Nat.card_congr (quotientCover.fiberEquivGroup ⟨r, hr⟩)).trans ker_card

lemma open_spin : IsOpenMap spin :=
  O3.isOpen_proper.isOpenMap_subtype_val.comp quotientCover.isCoveringMap.isOpenMap

end SO3
end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
