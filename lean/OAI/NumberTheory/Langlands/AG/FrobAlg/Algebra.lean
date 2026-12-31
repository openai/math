module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Degree of Frobenius

The digit monomials form a basis for Frobenius on a polynomial ring
over a perfect ring. For function fields, the degree is preserved upon
passing to the fraction field and then a finite extension.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.FrobAlg

variable (p : ℕ) [Fact p.Prime]

@[expose]
def degree {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : ℕ :=
  letI := f.toAlgebra
  Module.finrank R S

lemma integral (R : Type) [CommRing R] [ZeroCast R p] : (pfrob R p).IsIntegral := by
  let := (pfrob R p).toAlgebra
  intro x
  change IsIntegral R x
  exact IsIntegral.of_pow (Fact.out : p.Prime).pos (isIntegral_algebraMap (x := x))

lemma naturality {R S : Type} [CommRing R] [CommRing S] [ZeroCast R p] [ZeroCast S p]
    (g : R →+* S) : (pfrob S p).comp g = g.comp (pfrob R p) :=
  RingHom.ext fun x => (map_pow g x p).symm

lemma finite (k R : Type) [CommRing k] [CommRing R] [ZeroCast k p] [PerfectRing k p]
    [Algebra k R] [Algebra.FiniteType k R] [ZeroCast R p] : (pfrob R p).Finite := by
  apply RingHom.Finite.of_isIntegral_of_finiteType (integral p R)
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
  rw [naturality]
  exact (RingHom.finiteType_algebraMap.mpr ‹_›).comp
    (.of_surjective _ (pfrobEquiv k p).surjective)

section frac

private lemma frac_aux {R S K L : Type} [CommRing R] [CommRing S]
    [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsDomain R] [IsDomain S] [IsFractionRing R K] [IsFractionRing S L]
    (f : R →+* S) (g : K →+* L) (hf : f.IsIntegral)
    (he : g.comp (algebraMap R K) = (algebraMap S L).comp f) :
    degree g = degree f := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((algebraMap S L).comp f).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq' he.symm
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr (by
    have h : Function.Injective (g.comp (algebraMap R K)) :=
      g.injective.comp (IsFractionRing.injective _ _)
    rw [he] at h
    exact fun _ _ e => h (congrArg (algebraMap S L) e))
  exact IsFractionRing.finrank_eq R K S L

lemma degree_fraction (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [ZeroCast R p] [ZeroCast K p] :
    degree (pfrob K p) = degree (pfrob R p) :=
  frac_aux _ _ (integral p R) (naturality ..)

lemma degree_comp {F K L : Type} [Field F] [Field K] [Field L]
    (g : K →+* L) (f : F →+* K) :
    degree (g.comp f) = degree f * degree g := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank F K L).symm

lemma degree_finite {K L : Type} [Field K] [Field L] [ZeroCast K p] [ZeroCast L p]
    {g : K →+* L} (hg : g.Finite) :
    degree (pfrob L p) = degree (pfrob K p) := by
  let := g.toAlgebra
  have : Module.Finite K L := hg
  have h : 0 < degree g := Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_left h
  rw [← degree_comp, naturality, degree_comp, mul_comm]

end frac

section basis

open MvPolynomial Module

variable {k σ : Type} [CommRing k] [Finite σ]

private def d (i : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => (i x).val

private lemma digits (n : σ →₀ ℕ) : ∃ m i, p • m + d p i = n := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun x => n x / p,
    fun x => ⟨n x % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩, ?_⟩
  ext x
  rw [d, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact Nat.div_add_mod (n x) p

private lemma unique (m n : σ →₀ ℕ) (i j) :
    p • m + d p i = p • n + d p j ↔ i = j ∧ m = n := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hx (x) : p * m x + (i x).val = p * n x + (j x).val := by
    have := DFunLike.congr_fun h x
    simpa only [d, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul] using this
  have e : i = j := by
    funext x
    apply Fin.ext
    rw [← Nat.mod_eq_of_lt (i x).isLt, ← Nat.mul_add_mod p (m x), hx, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (j x).isLt]
  subst j
  refine ⟨rfl, ?_⟩
  ext x
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_right_cancel (hx x))

variable [ZeroCast k p] [ZeroCast (MvPolynomial σ k) p]

open Classical in
private lemma coeff_digit (f : MvPolynomial σ k) (i j : σ → Fin p) (m) :
    (pfrob _ p f * monomial (d p i) 1).coeff (p • m + d p j) =
    if i = j then pfrob k p (f.coeff m) else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [pfrob_apply, monomial_pow, monomial_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
    simp only [unique, ite_and, apply_ite (pfrob k p), map_zero, pfrob_apply]
  | add x y hx hy =>
    rw [map_add (pfrob (MvPolynomial σ k) p) x y, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      map_add (pfrob k p)]
    split
    · rfl
    · exact add_zero _

variable [PerfectRing k p]

private lemma basis_aux {S : Type} [CommRing S] [Algebra (MvPolynomial σ k) S]
    (e : MvPolynomial σ k ≃+* S)
    (he : ∀ x, algebraMap (MvPolynomial σ k) S x = e (pfrob _ p x)) :
    Nonempty (Basis (σ → Fin p) (MvPolynomial σ k) S) := by
  classical
  refine ⟨.mk (v := fun i => e (monomial (d p i) 1)) ?_ ?_⟩
  · refine linearIndependent_iff'.mpr ?_
    intro s g h j hj
    simp_rw [Algebra.smul_def, he, ← map_mul] at h
    rw [← map_sum, ← map_zero e] at h
    ext m
    have := congrArg (AddMonoidAlgebra.coeff · (p • m + d p j)) (e.injective h)
    rw [coeff_sum] at this
    simp_rw [coeff_digit] at this
    apply (pfrobEquiv k p).injective
    simpa only [Finset.sum_ite_eq' s j, ite_eq_left hj, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      map_zero, coe_pfrobEquiv]
      using this
  · intro y hy
    clear hy
    obtain ⟨x, rfl⟩ := e.surjective y
    induction x using MvPolynomial.induction_on' with
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | monomial n a =>
      obtain ⟨m, i, rfl⟩ := digits p n
      obtain ⟨a, rfl⟩ := (pfrobEquiv k p).surjective a
      have h : e (monomial (p • m + d p i) (pfrobEquiv k p a)) =
          monomial m a • e (monomial (d p i) 1) := by
        rw [Algebra.smul_def, he, ← map_mul, pfrob_apply, monomial_pow, monomial_mul_monomial, mul_one]
        rfl
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[expose]
def WithBasis {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ι : Type) : Prop :=
  letI := f.toAlgebra
  Nonempty (Basis ι R S)

variable (k σ)

lemma poly_basis : WithBasis (pfrob (MvPolynomial σ k) p) (σ → Fin p) := by
  let := (pfrob (MvPolynomial σ k) p).toAlgebra
  exact basis_aux p (RingEquiv.refl _) (fun _ => rfl)

lemma WithBasis.flat {R S ι : Type} [CommRing R] [CommRing S]
    {f : R →+* S} (h : WithBasis f ι) : f.Flat := by
  let := f.toAlgebra
  have : Module.Free R S := .of_basis (Classical.choice h)
  exact inferInstanceAs (Module.Flat R S)

lemma WithBasis.degree {R S ι : Type} [CommRing R] [CommRing S] [Nontrivial R] [Finite ι]
    {f : R →+* S} (h : WithBasis f ι) : degree f = Nat.card ι := by
  let := f.toAlgebra
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (Classical.choice h)

end basis

lemma degree_field (k L : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    [Field L] [Algebra k L] [Algebra.EssFiniteType k L] [ZeroCast L p]
    (ht : Cardinal.toENat (Algebra.trdeg k L) < ⊤) :
    degree (pfrob L p) = p ^ (Cardinal.toENat (Algebra.trdeg k L)).toNat := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  rw [← hs.cardinalMk_eq_trdeg] at ht ⊢
  have := Cardinal.mk_lt_aleph0_iff.mp (Cardinal.toENat_lt_top.mp ht)
  let K := IntermediateField.adjoin k (Set.range (Subtype.val : s → L))
  have : Algebra.IsAlgebraic K L := hs.isAlgebraic_field
  have : Algebra.EssFiniteType K L := .of_comp k K L
  have hm : (algebraMap K L).Finite :=
    RingHom.finite_algebraMap.mpr Algebra.finite_of_essFiniteType_of_isAlgebraic
  let e := hs.1.aevalEquivField
  have := ZeroCast.algebra k (MvPolynomial s k) p
  have := ZeroCast.algebra k (FractionRing (MvPolynomial s k)) p
  rw [degree_finite p (hm.comp (.of_surjective e.toRingHom e.surjective)),
    degree_fraction p (MvPolynomial s k), (poly_basis p k s).degree, Nat.card_fun]
  simp [Set.ncard]

end OAI.NumberTheory.Langlands.AG.FrobAlg
