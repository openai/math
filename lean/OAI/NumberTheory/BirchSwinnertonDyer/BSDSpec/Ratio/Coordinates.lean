module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice

/-!
# Coordinates on elliptic curves

We carry a Lie basis around. This makes the archimedean period lattices actual
submodules of ℝ or ℂ, and we can reason by ordinary change-of-basis and scalars
between the coordinates for most of the proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open BSD.Common Abelian CategoryTheory Module

/-- A curve with chosen Lie basis. -/
structure Curve (K : Type) [Field K] extends AV K where
  b : Basis (Fin 1) K toGS.Lie

namespace Curve

variable {K L M : Type} [Field K] [Field L] [Field M]


@[instance_reducible]
def of (E : Points K) (h : E.IsAV) (b : E.LieBasis 1) : Curve K :=
  ⟨h.av, Lie.basis _ b⟩

variable (A B C : Curve K)

def basis : A.spec.LieBasis 1 := Lie.ofBasis _ A.b

@[simp] lemma basis_of (E : Points K) (h : E.IsAV) (b : E.LieBasis 1) :
    (of E h b).basis = b := by
  have key (c : E.LieBasis 1) : c.b = b.b → c = b := by
    cases b; cases c; rintro rfl; rfl
  apply key
  funext i
  exact congrArg (fun x : h.av.Lie => x.val) (Lie.basis_apply h.av.toGS b i)

lemma elliptic : Elliptic A.spec :=
  ⟨A.spec_isAV, ⟨A.basis⟩⟩

lemma dim_eq_one : A.dim = 1 :=
  (lieBasis_iff A.toAV 1).mp A.elliptic.2

@[instance_reducible]
def bc (f : K →+* L) : Curve L := ⟨A.toAV.bc f, A.lieBasisBC f A.b⟩

lemma bc_b (f : K →+* L) (i : Fin 1) :
    (A.bc f).b i = A.lieBaseChange f (A.b i) :=
  A.lieBasisBC_apply f A.b i

lemma bc_bc (f : K →+* L) (g : L →+* M) :
    (A.bc f).bc g = A.bc (g.comp f) := by
  apply congrArg (Curve.mk _)
  ext1 i
  erw [GS.lieBasisBC_apply, bc_b, A.lieBasisBC_apply (g.comp f) A.b i]
  exact A.lieMap_lieBaseChange g rfl _

@[simp] lemma bc_id : A.bc (.id K) = A := by
  apply congrArg (Curve.mk _)
  ext1 i
  rw [GS.lieBasisBC_apply]
  exact A.lieMap_id (f := .id K) _

/-- The scalar coordinates, directed as a parametrization of Lie. -/
def vec : K ≃ₗ[K] A.Lie :=
  (A.b.equivFun.trans (LinearEquiv.funUnique _ _ _)).symm

lemma vec_eq (x) : A.vec x = x • A.b 0 := by
  simp [vec, Basis.equivFun_symm_apply]

lemma lieBaseChange_vec (f : K →+* L) (x) :
    A.lieBaseChange f (A.vec x) = (A.bc f).vec (f x) := by
  rw [vec_eq, map_smulₛₗ, vec_eq, bc_b]

lemma lieMap_vec {f : K →+* L} {g : K →+* M} (i : L →+* M)
    (h : i.comp f = g) (x) :
    A.lieMap i h ((A.bc f).vec x) = (A.bc g).vec (i x) := by
  rw [vec_eq, bc_b, map_smulₛₗ, GS.lieMap_lieBaseChange, vec_eq, bc_b]

lemma lincomb (f : K →+* L) (x) :
    A.spec.lincomb A.basis.b f x = ((A.bc f).vec (x 0)).val := by
  let := f.toAlgebra
  rw [vec_eq, bc_b]
  simpa only [Fin.sum_univ_one] using! Lie.lincomb A.toGS A.b x

/-- Differential scalar of a morphism. Depends on coordinates (A and B). -/
def multiplier (u : A.toGS ⟶ B.toGS) : K :=
  B.vec.symm (u.lie (A.vec 1))

lemma lie_vec (u : A.toGS ⟶ B.toGS) (x) :
    u.lie (A.vec x) = B.vec (A.multiplier B u * x) := by
  rw [mul_comm, ← smul_eq_mul, map_smul, multiplier, LinearEquiv.apply_symm_apply,
    ← map_smul, ← map_smul, smul_eq_mul, mul_one]

@[simp] lemma multiplier_id : A.multiplier A (𝟙 _) = 1 := by
  simp [multiplier]

@[simp] lemma multiplier_zero : A.multiplier B 0 = 0 := by
  simp [multiplier]

lemma multiplier_zsmul (n : ℤ) (u : A.toGS ⟶ B.toGS) :
    A.multiplier B (n • u) = n * A.multiplier B u := by
  rw [multiplier, GS.zsmul_lie, LinearMap.smul_apply, map_zsmul, zsmul_eq_mul]
  rfl

lemma multiplier_comp (u : A.toGS ⟶ B.toGS) (v : B.toGS ⟶ C.toGS) :
    A.multiplier C (u ≫ v) = B.multiplier C v * A.multiplier B u := by
  rw [multiplier, GS.comp_lie, LinearMap.comp_apply, lie_vec A B, mul_one,
    lie_vec B C, LinearEquiv.symm_apply_apply]

lemma multiplier_ne_zero (e : A.toGS ≅ B.toGS) :
    A.multiplier B e.hom ≠ 0 := by
  have h := A.multiplier_comp B A e.hom e.inv
  intro hz
  rw [e.hom_inv_id, multiplier_id, hz, mul_zero] at h
  exact one_ne_zero h

lemma multiplier_bc (f : K →+* L) (u : A.toGS ⟶ B.toGS) :
    (A.bc f).multiplier (B.bc f) (u.bc f) = f (A.multiplier B u) := by
  erw [multiplier, ← map_one f, ← lieBaseChange_vec, GS.NatHom.lie_baseChange u f,
    lie_vec A B, mul_one, lieBaseChange_vec, LinearEquiv.symm_apply_apply]

lemma multiplier_bc_bc (f : K →+* L) (g : L →+* M)
    (u : (A.bc f).toGS ⟶ (B.bc f).toGS) :
    (A.bc (g.comp f)).multiplier (B.bc (g.comp f)) (u.bc g) =
      g ((A.bc f).multiplier (B.bc f) u) := by
  have map (C : Curve K) (x : L) :
      (C.bc f).lieBaseChange g ((C.bc f).vec x) = (C.bc (g.comp f)).vec (g x) :=
    C.lieMap_vec g rfl x
  erw [multiplier, ← map_one g, ← map A, GS.NatHom.lie_baseChange u g,
    lie_vec (A.bc f) (B.bc f), mul_one, map B, LinearEquiv.symm_apply_apply]

/-- rescale the Lie basis by k. -/
@[instance_reducible]
def scale {k : K} (hk : k ≠ 0) : Curve K :=
  ⟨A.toAV, A.b.unitsSMul (fun _ => Units.mk0 k hk)⟩

variable {k : K}

lemma scale_b (hk : k ≠ 0) (i : Fin 1) :
    (A.scale hk).b i = k • A.b i :=
  A.b.unitsSMul_apply _

lemma scale_vec (hk : k ≠ 0) (x : K) :
    (A.scale hk).vec x = A.vec (x * k) := by
  rw [vec_eq, scale_b, ← mul_smul, ← vec_eq]

lemma scale_multiplier_id (hk : k ≠ 0) :
    (A.scale hk).multiplier A (𝟙 _) = k := by
  simp [multiplier, scale_vec]
  exact A.vec.symm_apply_apply k

lemma bc_scale (f : K →+* L) (hk : k ≠ 0) :
    (A.scale hk).bc f = (A.bc f).scale (show f k ≠ 0 from (map_ne_zero f).mpr hk) := by
  apply congrArg (Curve.mk _)
  ext1 i
  rw [GS.lieBasisBC_apply, scale_b, map_smulₛₗ]
  change f k • A.lieBaseChange f (A.b i) = _
  rw [← A.bc_b]
  exact ((A.bc f).scale_b ((map_ne_zero f).mpr hk) i).symm

/-! ## Archimedean coordinates -/

variable {F F' : Type} [RCLike F] [RCLike F']

variable (X Y : Curve F)

def ex : F →+ X.pt (.id F) :=
  X.exp.comp X.vec.toLinearMap.toAddMonoidHom

def grid : Submodule ℤ F :=
  X.lattice.comap (X.vec.restrictScalars ℤ).toLinearMap

lemma mem_grid (x) : x ∈ X.grid ↔ X.ex x = 0 := Iff.rfl

open scoped Analytic in
instance : DiscreteTopology X.grid := by
  let e := (X.vec.restrictScalars ℝ).toContinuousLinearEquiv
  change DiscreteTopology (ZLattice.comap ℝ X.lattice e.toLinearMap)
  infer_instance

open scoped Analytic in
instance : IsZLattice ℝ X.grid := by
  let e := (X.vec.restrictScalars ℝ).toContinuousLinearEquiv
  exact (inferInstance : IsZLattice ℝ (ZLattice.comap ℝ X.lattice e.toLinearMap))


lemma app_ex (u : X.toGS ⟶ Y.toGS) (x) :
    u.app (.id F) (X.ex x) = Y.ex (X.multiplier Y u * x) := by
  change u.app _ (X.exp (X.vec x)) = _
  rw [GS.NatHom.app_exp, lie_vec X Y]; rfl

lemma maps_grid (u : X.toGS ⟶ Y.toGS) {x} (hx : x ∈ X.grid) :
    X.multiplier Y u * x ∈ Y.grid := by
  rw [mem_grid] at hx
  rw [mem_grid, ← app_ex, hx, map_zero]

lemma map_ex (f : K →+* F) (g : K →+* F') (i : F →+* F')
    (h : i.comp f = g) (hi : Continuous i) (x) :
    A.map i h ((A.bc f).ex x) = (A.bc g).ex (i x) := by
  change A.map i h ((A.toGS.bc f).exp ((A.bc f).vec x)) = _
  rw [GS.map_exp _ _ _ hi, A.lieMap_vec]; rfl

lemma mem_grid_map (f : K →+* F) (g : K →+* F') (i : F →+* F')
    (h : i.comp f = g) (hi : Continuous i) (x) :
    i x ∈ (A.bc g).grid ↔ x ∈ (A.bc f).grid := by
  have ff : i.FaithfullyFlat := by
    let := i.toAlgebra
    change Module.FaithfullyFlat F F'
    infer_instance
  rw [mem_grid, ← map_ex A f g i h hi]
  exact (map_eq_zero_iff _ (A.map_injective_ff ff h)).trans (mem_grid _ _).symm

lemma mem_grid_bc (i : F →+* F') (hi : Continuous i) (x) :
    i x ∈ (X.bc i).grid ↔ x ∈ X.grid := by
  simpa using X.mem_grid_map (.id F) i i rfl hi x

lemma mem_grid_scale {k : F} (hk : k ≠ 0) (x) :
    x ∈ (X.scale hk).grid ↔ x * k ∈ X.grid := by
  change (X.scale hk).vec x ∈ X.lattice ↔ _
  rw [scale_vec]
  rfl

/-! ## Real and complex -/

open ComplexConjugate

variable (R : Curve ℝ)

/-- Complexify (ordinary conjugation). -/
abbrev c : Curve ℂ := R.bc (algebraMap ℝ ℂ)

lemma lincomb_c (z : ℂ) :
    tangent R.basis z = (R.c.vec z).val :=
  R.lincomb (algebraMap ℝ ℂ) _

lemma mem_grid_ofReal (x : ℝ) : (x : ℂ) ∈ R.c.grid ↔ x ∈ R.grid :=
  R.mem_grid_bc _ Complex.continuous_ofReal x

lemma conj_ex (z) : conjugation R.spec (R.c.ex z) = R.c.ex (conj z) :=
  map_ex R (algebraMap ℝ ℂ) (algebraMap ℝ ℂ) Complex.conjAe.toAlgHom.toRingHom
    (RingHom.ext Complex.conjAe.commutes) Complex.continuous_conj z

lemma mem_grid_conj (z) : conj z ∈ R.c.grid ↔ z ∈ R.c.grid :=
  mem_grid_map R (algebraMap ℝ ℂ) (algebraMap ℝ ℂ) Complex.conjAe.toAlgHom.toRingHom
    (RingHom.ext Complex.conjAe.commutes) Complex.continuous_conj z

lemma mem_grid_star {σ τ : K →+* ℂ} (h : (starRingEnd ℂ).comp σ = τ) (z) :
    conj z ∈ (A.bc τ).grid ↔ z ∈ (A.bc σ).grid :=
  mem_grid_map A _ _ _ h Complex.continuous_conj z

end Curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
