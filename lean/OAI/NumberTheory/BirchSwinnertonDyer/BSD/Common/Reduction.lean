module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Bases and reduction

Transport one basis of `Tp` to bases of `Short` and `VpC` so all matrices
(both Galois action and endomorphisms) base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common

namespace Faltings

/-! ## Basis transport -/

variable {ι R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [Fintype ι] (b : Module.Basis ι R M) (c : Module.Basis ι S N) {φ : R →+* S}

lemma map_repr (f : M →ₛₗ[φ] N) (h : ∀ i, f (b i) = c i) (x : M) (i : ι) :
    φ (b.repr x i) = c.repr (f x) i := by
  have hx := congrArg f (b.sum_repr x)
  rw [map_sum] at hx
  simp_rw [map_smulₛₗ, h] at hx
  rw [← hx, c.repr_sum_self]

lemma map_toMatrix [DecidableEq ι] (f : M →ₛₗ[φ] N) (h : ∀ i, f (b i) = c i)
    {g : Module.End R M} {k : Module.End S N} (hk : ∀ x, f (g x) = k (f x)) :
    φ.mapMatrix (LinearMap.toMatrix b b g) = LinearMap.toMatrix c c k := by
  ext i j
  change φ _ = _
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, map_repr b c f h, hk, h]

lemma map_trace [DecidableEq ι] {g : Module.End R M} {k : Module.End S N}
    (hm : φ.mapMatrix (LinearMap.toMatrix b b g) = LinearMap.toMatrix c c k) :
    φ (LinearMap.trace R M g) = LinearMap.trace S N k := by
  rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ c, ← hm]
  simp [Matrix.trace, RingHom.mapMatrix_apply]

lemma map_charpoly [DecidableEq ι] [Module.Finite R M] [Module.Free R M]
    [Module.Finite S N] [Module.Free S N] {g : Module.End R M} {k : Module.End S N}
    (hm : φ.mapMatrix (LinearMap.toMatrix b b g) = LinearMap.toMatrix c c k) :
    g.charpoly.map φ = k.charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ c, ← hm]
  exact (Matrix.charpoly_map _ φ).symm

end Faltings

namespace GS

variable {K : Type} [Field K] (A : GS K) (p : Nat.Primes)

/-- Reduction to the first layer. -/
def firstLayer : A.Tp p →ₛₗ[PadicInt.toZMod (p := p)] A.Short p where
  toFun x := ⟨x 1, (x.step 0).trans x.zero'⟩
  map_add' _ _ := rfl
  map_smul' r x := by
    let f : A.Tp p →+ A.Short p :=
      (Tate.eval 1).codRestrict _ fun y => ntors.mem_iff.mpr ((y.step 0).trans y.zero')
    let n := (PadicInt.toZMod r).val
    have hn : (n : ZMod p) = PadicInt.toZMod r := ZMod.natCast_zmod_val _
    have : (p.val : ℤ_[p]) ∣ r - n := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, hn, sub_self]
    obtain ⟨t, ht⟩ := this
    change f (r • x) = PadicInt.toZMod r • f x
    rw [← hn, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p],
      ← sub_eq_zero, ← map_sub, ← sub_smul, ht, mul_smul, Nat.cast_smul_eq_nsmul,
      map_nsmul, ntors.smul]

lemma firstLayer_ρT (σ : GalAbs K) (x : A.Tp p) :
    A.firstLayer p (A.ρT p σ x) = A.ρₙ p σ (A.firstLayer p x) := rfl

lemma firstLayer_onTp (u : End A) (x : A.Tp p) :
    A.firstLayer p (u.onTp p x) = u.short p (A.firstLayer p x) := rfl

section
variable [CharZero K] [A.IsAV]

lemma firstLayer_surjective : Function.Surjective (A.firstLayer p) := by
  intro x
  have hx : p.val ^ 1 • x.val = 0 := by rw [pow_one, ntors.smul_val]
  obtain ⟨y, hy⟩ := A.surjective_proj p 1 ⟨x, hx⟩
  have := congrArg Subtype.val hy
  exact ⟨y, Subtype.ext this⟩

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ_[p] (A.Tp p))

lemma firstLayer_span :
    ⊤ ≤ Submodule.span (ZMod p) (Set.range (A.firstLayer p ∘ b)) := by
  rintro x -
  obtain ⟨y, rfl⟩ := A.firstLayer_surjective p x
  rw [← b.sum_repr y, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Reduce an integral basis. -/
def basisShort : Module.Basis ι (ZMod p) (A.Short p) :=
  .mk (linearIndependent_of_top_le_span_of_card_eq_finrank
    (A.firstLayer_span p b) (by rw [← Module.finrank_eq_card_basis b, finrank_Tp, finrank_short]))
    (A.firstLayer_span p b)

lemma basisShort_apply (i : ι) : A.basisShort p b i = A.firstLayer p (b i) := by
  rw [basisShort, Module.Basis.coe_mk]
  rfl

variable [DecidableEq ι]

lemma basisShort_ρₙ (σ : GalAbs K) :
    PadicInt.toZMod.mapMatrix (LinearMap.toMatrix b b (A.ρT p σ)) =
      LinearMap.toMatrix (A.basisShort p b) (A.basisShort p b) (A.ρₙ p σ).toLinearMap :=
  Faltings.map_toMatrix _ _ (A.firstLayer p)
    (fun i => (A.basisShort_apply p b i).symm) (A.firstLayer_ρT p σ)

lemma basisShort_short (u : End A) :
    PadicInt.toZMod.mapMatrix (LinearMap.toMatrix b b (u.onTp p)) =
      LinearMap.toMatrix (A.basisShort p b) (A.basisShort p b) (u.short p) :=
  Faltings.map_toMatrix _ _ (A.firstLayer p)
    (fun i => (A.basisShort_apply p b i).symm) (A.firstLayer_onTp p u)

lemma charpoly_ρₙ (σ : GalAbs K) :
    (A.ρT p σ).charpoly.map PadicInt.toZMod = (A.ρₙ p σ).toLinearMap.charpoly :=
  Faltings.map_charpoly _ _ (A.basisShort_ρₙ p (Module.finBasis _ _) σ)

lemma trace_short (u : End A) :
    PadicInt.toZMod (LinearMap.trace _ _ (u.onTp p)) = LinearMap.trace _ _ (u.short p) :=
  Faltings.map_trace _ _ (A.basisShort_short p (Module.finBasis _ _) u)

end

section
variable [Algebra ℚ_[p] ℂ]

/-- The coefficient embedding restricted to the valuation ring. -/
def toCoeff : ℤ_[p] →+* ℂ :=
  (algebraMap ℚ_[p] ℂ).comp (algebraMap _ _)

lemma toCoeff_injective : Function.Injective (toCoeff p) :=
  (algebraMap ℚ_[p] ℂ).injective.comp (FaithfulSMul.algebraMap_injective _ _)

variable {ι : Type*} (b : Module.Basis ι ℤ_[p] (A.Tp p))

/-- Extend an integral basis to a basis of `VpC`. -/
def basisVC : Module.Basis ι ℂ (A.VpC p) :=
  Algebra.TensorProduct.basis ℂ (Algebra.TensorProduct.basis ℚ_[p] b)

variable [Fintype ι] [DecidableEq ι]

lemma basisVC_matrix (f : Module.End ℤ_[p] (A.Tp p)) :
    (toCoeff p).mapMatrix (LinearMap.toMatrix b b f) =
      LinearMap.toMatrix (A.basisVC p b) (A.basisVC p b)
        ((f.baseChange ℚ_[p]).baseChange ℂ) := by
  rw [basisVC, LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange]
  rfl

lemma basisVC_ρVC (σ : GalAbs K) :
    (toCoeff p).mapMatrix (LinearMap.toMatrix b b (A.ρT p σ)) =
      LinearMap.toMatrix (A.basisVC p b) (A.basisVC p b) (A.ρVC p σ) :=
  A.basisVC_matrix p b _

lemma basisVC_onVpC (u : End A) :
    (toCoeff p).mapMatrix (LinearMap.toMatrix b b (u.onTp p)) =
      LinearMap.toMatrix (A.basisVC p b) (A.basisVC p b) (u.onVpC p) :=
  A.basisVC_matrix p b _

variable [CharZero K] [A.IsAV]

lemma charpoly_ρVC (σ : GalAbs K) :
    (A.ρT p σ).charpoly.map (toCoeff p) = (A.ρVC p σ).charpoly :=
  Faltings.map_charpoly _ _ (A.basisVC_ρVC p (Module.finBasis _ _) σ)

lemma trace_onVpC (u : End A) :
    toCoeff p (LinearMap.trace _ _ (u.onTp p)) = LinearMap.trace _ _ (u.onVpC p) :=
  Faltings.map_trace _ _ (A.basisVC_onVpC p (Module.finBasis _ _) u)

end

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
