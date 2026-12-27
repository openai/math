module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Restricting Galois automorphisms; prolongations, inertia and Frobenius

At each place we choose once and for all a prolongation (embedding of algebraic
closures) and hence a localization homomorphism from the local absolute Galois
group to the global one. At each finite place we also fix a lift of arithmetic
Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD


section Krull
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma gal_eventually_one [Algebra.IsIntegral K L] (x : L) :
    ∀ᶠ σ : Gal(L/K) in 𝓝 1, σ x = x :=
  (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds
    (show (1 : Gal(L/K)) ∈ MulAction.stabilizer _ x from Subgroup.one_mem _)

lemma tendsto_gal_one {X : Type*} {l : Filter X} (f : X → Gal(L/K))
    (h : ∀ x : L, ∀ᶠ y in l, f y x = x) :
    Tendsto f l (𝓝 1) := by
  intro s hs
  rw [Filter.mem_map]
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
  let b := Module.finBasis K E
  have hb : ∀ᶠ y in l, ∀ i, f y (b i) = (b i : L) :=
    eventually_all.mpr (fun i => h _)
  refine hb.mono fun y hy => hsub ?_
  apply (E.mem_fixingSubgroup_iff _).mpr
  have hf : (f y).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext hy
  intro x hx
  exact DFunLike.congr_fun hf ⟨x, hx⟩

end Krull

section Restrict
variable {K E L M : Type*} [Field K] [Field E] [Field L] [Field M]
  [Algebra K E] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] [Normal K E]

def galRestrictHom (i : E →ₐ[K] M) : Gal(M/L) →* Gal(E/K) :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K E M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)

lemma galRestrictHom_apply (i : E →ₐ[K] M) (σ : Gal(M/L)) (x : E) :
    i (galRestrictHom i σ x) = σ (i x) :=
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower K E M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
  (σ.restrictScalars K).restrictNormal_commutes E x

variable [Algebra.IsIntegral L M]

/-- Restriction along a field embedding of normal extension into bigger field. -/
def galRestrict (i : E →ₐ[K] M) : Gal(M/L) →ₜ* Gal(E/K) where
  toMonoidHom := galRestrictHom i
  continuous_toFun := continuous_of_continuousAt_one (galRestrictHom (L := L) i) (by
    rw [ContinuousAt, map_one]
    apply tendsto_gal_one
    intro x
    filter_upwards [gal_eventually_one (K := L) (i x)] with σ h
    exact i.injective ((galRestrictHom_apply i σ x).trans h))

lemma galRestrict_apply (i : E →ₐ[K] M) (σ : Gal(M/L)) (x : E) :
    i (galRestrict i σ x) = σ (i x) :=
  galRestrictHom_apply i σ x
end Restrict

namespace GalAbs
variable {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E]

variable (K L) in
/-- A choice of prolongation. -/
def lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift

/-- Restriction along a prolongation. -/
def restrict (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    GalAbs L →ₜ* GalAbs K :=
  galRestrict i

lemma restrict_apply (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (σ : GalAbs L) (x : AlgebraicClosure K) :
    i (restrict i σ x) = σ (i x) :=
  galRestrict_apply i σ x

variable [Normal K E]

/-- Projection to the Galois group of a normal extension. -/
def quotient (i : E →ₐ[K] AlgebraicClosure K) : GalAbs K →ₜ* Gal(E/K) :=
  galRestrict i

lemma quotient_apply (i : E →ₐ[K] AlgebraicClosure K) (σ : GalAbs K) (x : E) :
    i (quotient i σ x) = σ (i x) :=
  galRestrict_apply i σ x

lemma quotient_surjective (i : E →ₐ[K] AlgebraicClosure K) :
    Function.Surjective (quotient i) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K E (AlgebraicClosure K) :=
    .of_algebraMap_eq (fun x => (i.commutes x).symm)
  intro σ
  obtain ⟨τ,h⟩ := AlgEquiv.restrictNormalHom_surjective (E := AlgebraicClosure K) σ
  exact ⟨τ,h⟩
end GalAbs

namespace Place
variable {K : Type} [Field K] [NumberField K] [Places K] (v : Place K)

def prolong : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion :=
  GalAbs.lift _ _

/-- Localization on absolute Galois groups. -/
def loc : GalAbs v.Completion →ₜ* GalAbs K :=
  GalAbs.restrict v.prolong

lemma loc_apply (σ : GalAbs v.Completion) (x : AlgebraicClosure K) :
    v.prolong (v.loc σ x) = σ (v.prolong x) :=
  GalAbs.restrict_apply _ _ _

/-- Decomposition group. -/
def decomp : Subgroup (GalAbs K) := v.loc.toMonoidHom.range
end Place

namespace LocalNorm
variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

/-- On algebraic closures of local fields, use the spectral norm. -/
scoped instance : NormedField (AlgebraicClosure F) :=
  spectralNorm.normedField F _

scoped instance : NormedAlgebra F (AlgebraicClosure F) :=
  spectralNorm.normedAlgebra F _

scoped instance : IsUltrametricDist (AlgebraicClosure F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := F))

end LocalNorm

open scoped LocalNorm

section Local
variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

variable {F} in
lemma GalAbs.norm_apply (σ : GalAbs F) (x : AlgebraicClosure F) : ‖σ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv σ x).symm

/-- Inertia group. -/
def localInertia : Subgroup (GalAbs F) where
  carrier := {σ | ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1}
  one_mem' := by intro x _; simp
  mul_mem' {σ τ} hσ hτ x hx := by
    change ‖σ (τ x) - x‖ < 1
    rw [← sub_add_sub_cancel (σ (τ x)) (τ x) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt (hσ _ ((τ.norm_apply _).trans_le hx)) (hτ _ hx))
  inv_mem' {σ} h x hx := by
    rw [← σ.norm_apply, map_sub, show σ (σ⁻¹ x) = x from by simp, norm_sub_rev]
    exact h _ hx

instance : (localInertia F).Normal where
  conj_mem σ h τ x hx := by
    let y := τ⁻¹ x
    have hy : ‖y‖ ≤ 1 := (GalAbs.norm_apply _ _).trans_le hx
    have e : τ y = x := by simp [y]
    change ‖τ (σ y) - x‖ < 1
    simpa only [map_sub, e] using
      show ‖τ (σ y - y)‖ < 1 from (τ.norm_apply _).trans_lt (h _ hy)

/-- An arithmetic Frobenius acts by `x ↦ x^q` on residue classes. -/
def IsLocalArithFrob (σ : GalAbs F) : Prop :=
  ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 →
    ‖σ x - x ^ Nat.card (LocalRes F)‖ < 1

/-- A choice of arithmetic Frobenius lift. -/
def localFrob : GalAbs F := Classical.epsilon (IsLocalArithFrob F)

end Local

namespace FPlace
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

abbrev prolong : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion :=
  (Place.finite v).prolong

abbrev loc : GalAbs v.Completion →ₜ* GalAbs K :=
  (Place.finite v).loc

abbrev decomp : Subgroup (GalAbs K) := (Place.finite v).decomp

/-- Inertia subgroup at the chosen prolongation. -/
def inertia : Subgroup (GalAbs K) :=
  (localInertia v.Completion).map v.loc.toMonoidHom

/-- Arithmetic Frobenius at the chosen prolongation (a lift). -/
def arithFrob : GalAbs K := v.loc (localFrob v.Completion)

lemma arithFrob_mem_decomp : v.arithFrob ∈ v.decomp := ⟨_,rfl⟩

lemma inertia_le_decomp : v.inertia ≤ v.decomp := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨_, rfl⟩

lemma decomp_le_normalizer_inertia : v.decomp ≤ Subgroup.normalizer v.inertia := by
  have H (g) (hg : g ∈ v.decomp) (x) (hx : x ∈ v.inertia) :
      g * x * g⁻¹ ∈ v.inertia := by
    obtain ⟨g,rfl⟩ := hg
    obtain ⟨x,hx,rfl⟩ := hx
    have n : (localInertia v.Completion).Normal := inferInstance
    exact ⟨_, n.conj_mem x hx g, by rw [map_mul, map_mul, map_inv]⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  exact fun x => ⟨H g hg x, fun h => by
    simpa [mul_assoc] using H _ (v.decomp.inv_mem hg) _ h⟩

lemma arithFrob_mem_normalizer : v.arithFrob ∈ Subgroup.normalizer v.inertia :=
  v.decomp_le_normalizer_inertia v.arithFrob_mem_decomp

end FPlace

namespace IPlace
variable {K : Type} [Field K] [NumberField K] [Places K] (v : IPlace K)

abbrev prolong : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion :=
  (Place.infinite v).prolong

abbrev loc : GalAbs v.Completion →ₜ* GalAbs K :=
  (Place.infinite v).loc

abbrev decomp : Subgroup (GalAbs K) := (Place.infinite v).decomp

end IPlace
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
