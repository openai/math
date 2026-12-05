module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Paths in the positive determinant locus

A positive-determinant endomorphism of a finite-dimensional real space can be
joined to the identity by successively enlarging the subspace it fixes. When
the codimension is at least two, three shears suffice to fix one more vector.
In codimension one the map itself is a rank-one perturbation of the identity.
Passing to coordinates gives the same path connectedness result for matrices.
-/

noncomputable section

namespace OAI.LinearAlgebra.PositiveDeterminant

open Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def positiveDet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {A : E →L[ℝ] E | 0 < A.det}

private def shear (φ : Dual ℝ E) (v : E) : E →L[ℝ] E :=
  (LinearMap.transvection φ v).toContinuousLinearMap

private theorem shear_apply (φ : Dual ℝ E) (v x : E) :
    shear φ v x = x + φ x • v := rfl

private theorem det_shear (φ : Dual ℝ E) (v : E) :
    (shear φ v).det = 1 + φ v :=
  LinearMap.transvection.det φ v

private theorem path_shear (φ : Dual ℝ E) {v : E} (hv : 0 < 1 + φ v)
    {A : E →L[ℝ] E} (hA : 0 < A.det) :
    JoinedIn (positiveDet E) A (shear φ v * A) := by
  refine JoinedIn.ofLine (f := fun t => shear φ (t • v) * A) ?_ ?_ ?_ ?_
  · have h : (fun t : ℝ => shear φ (t • v)) =
        fun t => 1 + t • φ.toContinuousLinearMap.smulRight v := by
      ext t x
      change x + φ x • t • v = x + t • φ x • v
      rw [smul_comm]
    apply Continuous.continuousOn
    apply Continuous.mul _ continuous_const
    rw [h]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · ext x
    change A x + φ (A x) • (0 : ℝ) • v = _
    simp
  · rw [one_smul]
  · rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    change 0 < (shear φ (t • v) * A).det
    rw [show ∀ B : E →L[ℝ] E, (B * A).det = B.det * A.det from fun B =>
      LinearMap.det_comp B.toLinearMap A.toLinearMap, det_shear]
    apply mul_pos _ hA
    rw [map_smul, smul_eq_mul]
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · linarith [mul_pos ht hv]

omit [FiniteDimensional ℝ E] in
private theorem separate (F : Submodule ℝ E) {x : E} (hx : x ∉ F) :
    ∃ φ : Dual ℝ E, φ x = 1 ∧ ∀ z ∈ F, φ z = 0 := by
  have hx' : F.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero F).mp hx
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one ℝ hx'
  refine ⟨φ.comp F.mkQ, hφ, fun z hz => ?_⟩
  have : F.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero F).mpr hz
  rw [LinearMap.comp_apply, this, map_zero]

-- Only the endpoint is required to fix the subspace.
private def JoinedFixing (F : Submodule ℝ E) (A B : E →L[ℝ] E) : Prop :=
  JoinedIn (positiveDet E) A B ∧ ∀ z ∈ F, B z = z

private theorem JoinedFixing.compose_shear {F : Submodule ℝ E} {A B : E →L[ℝ] E}
    (h : JoinedFixing F A B) {φ : Dual ℝ E} (hφ : ∀ z ∈ F, φ z = 0)
    {v : E} (hv : φ v = 0) :
    JoinedFixing F A (shear φ v * B) := by
  refine ⟨h.1.trans (path_shear φ (by rw [hv, add_zero]; exact zero_lt_one) h.1.target_mem),
    fun z hz => ?_⟩
  change shear φ v (B z) = z
  rw [h.2 z hz, shear_apply, hφ z hz, zero_smul, add_zero]

-- In codimension at least two, fix a new direction with three shears.
private theorem exists_fix_vector (F : Submodule ℝ E) {A : E →L[ℝ] E} (hA : JoinedFixing F A A)
    {x : E} (hx : x ∉ F) {φ : Dual ℝ E} (hx' : φ x = 1) (hφ : ∀ z ∈ F, φ z = 0)
    {y : E} (hy : y ∉ F) (hy' : φ y = 0) :
    ∃ B, JoinedFixing F A B ∧ B x = x := by
  obtain ⟨ψ, hy'', hψ⟩ := separate F hy
  -- First arrange ψ(Ax) ≠ 0.
  have : ∃ B, JoinedFixing F A B ∧ ψ (B x) ≠ 0 := by
    by_cases h : ψ (A x) ≠ 0
    · exact ⟨A, hA, h⟩
    push Not at h
    have hz : A x ∉ F := by
      intro hm
      have hd : 0 < A.det := hA.1.source_mem
      have hi : Function.Injective A := (A.toLinearMap.equivOfDetNeZero hd.ne').injective
      have eq := hi (hA.2 _ hm)
      rw [eq] at hm
      exact hx hm
    obtain ⟨ρ, hr, hρ⟩ := separate F hz
    refine ⟨_, hA.compose_shear hρ (v := y - ρ y • A x) (by simp [hr]), ?_⟩
    rw [mul_apply_eq_comp, shear_apply]
    simp [hr, h, hy'']
  obtain ⟨B, hB, hz⟩ := this
  -- Now adjust φ(Bx) to equal 1.
  have : ∃ C, JoinedFixing F A C ∧ φ (C x) = 1 := by
    let w := x - ψ x • y
    have hw : ψ w = 0 := by simp [w, hy'']
    have hw' : φ w = 1 := by simp [w, hx', hy']
    refine ⟨_, hB.compose_shear hψ (v := ((1 - φ (B x)) / ψ (B x)) • w)
      (by rw [map_smul, hw, smul_zero]), ?_⟩
    rw [mul_apply_eq_comp, shear_apply, map_add, map_smul, map_smul, hw',
      smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel₀ _ hz]
    abel
  obtain ⟨C, hC, hc⟩ := this
  -- And finally make C fix x.
  refine ⟨_, hC.compose_shear hφ (v := x - C x) (by simp [hx', hc]), ?_⟩
  rw [mul_apply_eq_comp, shear_apply, hc, one_smul]
  abel

omit [FiniteDimensional ℝ E] in
private theorem one_pos : (1 : E →L[ℝ] E) ∈ positiveDet E := by
  change 0 < LinearMap.det (1 : E →ₗ[ℝ] E)
  rw [map_one]
  exact zero_lt_one

private theorem joined_one_of_fixes (F : Submodule ℝ E) {A : E →L[ℝ] E} (hA : A ∈ positiveDet E)
    (hfix : ∀ z ∈ F, A z = z) :
    JoinedIn (positiveDet E) A 1 := by
  induction F using (wellFounded_gt (α := Submodule ℝ E)).induction generalizing A with
  | h F ih =>
    by_cases hall : ∀ x, x ∈ F
    · have : A = 1 := by
        ext x
        exact hfix _ (hall _)
      rw [this]
      exact JoinedIn.refl one_pos
    obtain ⟨x, hx⟩ := not_forall.mp hall
    obtain ⟨φ, hx', hφ⟩ := separate F hx
    by_cases h : ∀ y, φ y = 0 → y ∈ F
    · -- In codimension one, A has the form x ↦ x + φ(x) v.
      have hshear : A = shear φ (A x - x) := by
        ext z
        have hz := hfix (z - φ z • x) (h _ (by simp [hx']))
        rw [map_sub, map_smul] at hz
        rw [shear_apply, smul_sub, sub_eq_iff_eq_add.mp hz]
        abel
      have hj : 0 < 1 + φ (A x - x) := by
        rw [← det_shear, ← hshear]
        exact hA
      simpa only [mul_one, ← hshear] using (path_shear φ hj one_pos).symm
    push Not at h
    obtain ⟨y, hy', hy⟩ := h
    obtain ⟨B, hB, hxB⟩ := exists_fix_vector F ⟨JoinedIn.refl hA, hfix⟩ hx hx' hφ hy hy'
    let F' := B.toLinearMap.eqLocus LinearMap.id
    have hlt : F < F' :=
      lt_of_le_not_ge (fun z hz => LinearMap.mem_eqLocus.mpr (hB.2 z hz))
        (fun he => hx (he (LinearMap.mem_eqLocus.mpr hxB)))
    exact hB.1.trans (ih F' hlt hB.1.target_mem (fun _ hz => LinearMap.mem_eqLocus.mp hz))

/-- Any positive-determinant endomorphism can be joined to the identity
through endomorphisms of positive determinant. -/
public theorem joinedIn_one {A : E →L[ℝ] E} (hA : 0 < A.det) :
    JoinedIn {B : E →L[ℝ] E | 0 < B.det} A 1 := by
  apply joined_one_of_fixes ⊥ hA
  intro z hz
  rw [show z = 0 by simpa using hz, map_zero]

/-- The positive-determinant endomorphisms form a path-connected set. -/
public theorem isPathConnected :
    IsPathConnected {A : E →L[ℝ] E | 0 < A.det} :=
  ⟨1, one_pos, fun _ hA => (joinedIn_one hA).symm⟩

/-- The real square matrices with positive determinant form a path-connected set. -/
public theorem isPathConnected_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsPathConnected {A : Matrix ι ι ℝ | 0 < A.det} := by
  let b := Pi.basisFun ℝ ι
  let e := ((Matrix.toLin b b).trans LinearMap.toContinuousLinearMap).symm
  have he (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) : (e A).det = A.det :=
    LinearMap.det_toMatrix b A.toLinearMap
  have hpreimage : e ⁻¹' {M | 0 < M.det} = {A | 0 < A.det} := by
    ext A
    simp only [mem_preimage, mem_ofPred_eq, he]
  rw [← e.surjective.image_preimage {M | 0 < M.det}, hpreimage]
  exact isPathConnected.image e.toLinearMap.continuous_of_finiteDimensional

end OAI.LinearAlgebra.PositiveDeterminant
