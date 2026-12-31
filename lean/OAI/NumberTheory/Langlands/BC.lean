module

public import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
public import OAI.NumberTheory.Langlands.Submodule
public import OAI.NumberTheory.Langlands.Change
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Base change detected after larger extension -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {M N P : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]
variable {σ : R →+* S}

lemma IsBC.injective_projective [Module.Projective R M] {f : M →ₛₗ[σ] N}
    (hf : IsBC f) (iσ : Function.Injective σ) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero R ne
  let g : M →ₛₗ[σ] S :=
    { toFun := fun m ↦ σ (d m)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  apply hd
  apply iσ
  show g x = _
  rw [← hf.lift_apply, hx, map_zero, map_zero]

lemma IsBC.of_longer {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (hM : FiniteProjective R M)
    (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] P)
    (h : IsBC (g.comp f : M →ₛₗ[ρ] P)) (hτ : Function.Injective τ)
    (span : spanMap f ⊤ = ⊤) : IsBC f := by
  let φ := (isBC_toChange σ M).lift f
  apply ((isBC_toChange σ M).iff_bijective_lift).mpr
  constructor
  · have := (hM.baseChange (isBC_toChange σ M)).projective
    have hg : IsBC (g.comp φ) := by
      apply (isBC_toChange σ M).of_comp
      convert h using 1
      ext; simp [φ]
    intro x y hxy
    exact hg.injective_projective hτ (congrArg g hxy)
  · rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← span]
    exact spanMap_le.mpr fun m _ ↦ ⟨toChange σ M m, (isBC_toChange σ M).lift_apply _ _⟩

/-- Entrywise extension on vectors. -/
def latEntry (ι : Type) (σ : R →+* S) : (ι → R) →ₛₗ[σ] (ι → S) where
  toFun m i := σ (m i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma isBC_latEntry (ι : Type) [Finite ι] (σ : R →+* S) : IsBC (latEntry ι σ) := by
  classical
  let := Fintype.ofFinite ι
  intro P _ _ f
  refine ⟨(Pi.basisFun S ι).constr S (fun i ↦ f (Pi.single i 1)), ?_, ?_⟩
  · intro x
    conv_rhs => rw [← (Pi.basisFun R ι).sum_repr x]
    rw [Module.Basis.constr_apply_fintype]
    simp [map_smulₛₗ, latEntry]
  · intro g hg
    apply (Pi.basisFun S ι).ext
    intro i
    rw [Module.Basis.constr_basis, Pi.basisFun_apply, ← hg]
    congr 1
    ext j; by_cases j = i <;> simp [*, latEntry]

end OAI.NumberTheory.Langlands
