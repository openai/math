module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The Mackey squares from tensor product decompositions

We give a double-coset description robust to arbitrary choices of prolongations,
including the translator that appears in strict comparisons of cochain complexes.

```
       L   ----->   E i
       ↑             ↑
       K   ----->    F
```

Here `L/K` and `E i/F` are algebraic, `∏ E i ≃ L ⊗ F` over K, and `i` varies in a
finite type. We prolong all arrows of this diagram (to algebraic closures);
there is a unique element of the absolute Galois group of K measuring commutativity.
These elements form double coset representatives.

The idea: right cosets of `G_L` in `G_K` identify with embeddings `L →ₐ[K] Kbar`.
Via `Kbar → Fbar`, each such embedding factors through a unique `E i`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open GalAbs

section Factor
variable {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    {S : Type*} [CommRing S]

lemma exists_factor_pi [Finite I] [IsDomain S] (f : (∀ i, R i) →+* S) :
    ∃ (i : I) (g : R i →+* S), g.comp (Pi.evalRingHom R i) = f := by
  obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  have he : Ideal.comap (Pi.evalRingHom R i) q.asIdeal = RingHom.ker f :=
    congrArg PrimeSpectrum.asIdeal h
  have hk : RingHom.ker (Pi.evalRingHom R i) ≤ RingHom.ker f := by
    rw [← he]
    exact Ideal.ker_le_comap _
  exact ⟨i, _, RingHom.liftOfSurjective_comp _ (Function.surjective_eval _) ⟨f, hk⟩⟩

lemma index_eq_of_factor_pi [Nontrivial S] {i j : I} {f : R i →+* S} {g : R j →+* S}
    (h : f.comp (Pi.evalRingHom R i) = g.comp (Pi.evalRingHom R j)) : i = j := by
  classical
  by_contra hn
  have he := DFunLike.congr_fun h (Pi.single j 1)
  simp [hn] at he

end Factor

variable {K L F : Type} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F]
    (a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (b : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

section Translator

variable {E : Type} [Field E] [Algebra L E] [Algebra F E]
    (c : AlgebraicClosure L →ₐ[L] AlgebraicClosure E)
    (d : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

/-- Measure the discrepancy in a square of prolongations. -/
@[expose]
def IsTranslator (t : GalAbs K) : Prop :=
  ∀ x, c (a (t x)) = d (b x)

lemma exists_translator
    (w : (algebraMap L E).comp (algebraMap K L) =
      (algebraMap F E).comp (algebraMap K F)) :
    ∃ t, IsTranslator a b c d t := by
  let i := c.toRingHom.comp a.toRingHom
  let j := d.toRingHom.comp b.toRingHom
  let := (i.comp (algebraMap K _)).toAlgebra
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := ⟨i, fun _ => rfl⟩
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := ⟨j, fun x => by
    change d (b _) = c (a (algebraMap _ _ x))
    rw [b.commutes, a.commutes, IsScalarTower.algebraMap_apply K F,
      IsScalarTower.algebraMap_apply K L (AlgebraicClosure L), d.commutes, c.commutes,
      IsScalarTower.algebraMap_apply F E, IsScalarTower.algebraMap_apply L E]
    exact congrArg _ (DFunLike.congr_fun w.symm x)⟩
  exact exists_gal_precomp f g

variable {a b c d} {t t' : GalAbs K}

lemma IsTranslator.unique (h : IsTranslator a b c d t) (h' : IsTranslator a b c d t') :
    t = t' :=
  AlgEquiv.ext fun x => embedding_injective a (embedding_injective c ((h x).trans (h' x).symm))

lemma IsTranslator.comm (h : IsTranslator a b c d t) (e : GalAbs E) :
    restrict a (restrict c e) * t = t * restrict b (restrict d e) := by
  refine AlgEquiv.ext fun x => embedding_injective a (embedding_injective c ?_)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, restrict_apply, restrict_apply,
    h, restrict_apply, restrict_apply]

lemma IsTranslator.embedding [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic F E]
    (h : IsTranslator a b c d t) (x) :
    b (t⁻¹ (embedding a x)) = embedding d (algebraMap L E x) := by
  apply embedding_injective d
  rw [embedding_commutes, ← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
    embedding_commutes, c.commutes, IsScalarTower.algebraMap_apply L E]

end Translator

variable {I : Type} {E : I → Type} [∀ i, Field (E i)]
    [∀ i, Algebra L (E i)] [∀ i, Algebra F (E i)]
    (hp : RingPushout (algebraMap K L) (algebraMap K F)
      (.pi fun i => algebraMap L (E i)) (.pi fun i => algebraMap F (E i)))

include hp in
lemma RingPushout.factor [Finite I] {S : Type} [CommRing S] [IsDomain S]
    [Algebra F S] [Algebra K S] [IsScalarTower K F S]
    (u : L →ₐ[K] S) :
    ∃ (i : I) (v : E i →ₐ[F] S), ∀ x, u x = v (algebraMap L (E i) x) := by
  have w : u.toRingHom.comp (algebraMap K L) =
      (algebraMap F S).comp (algebraMap K F) :=
    u.comp_algebraMap.trans (IsScalarTower.algebraMap_eq K F S)
  obtain ⟨i, v, h⟩ := exists_factor_pi (hp.desc _ _ w)
  have vs (x : F) : v (algebraMap F (E i) x) = algebraMap F S x :=
    DFunLike.congr_fun (show (v.comp (Pi.evalRingHom E i)).comp
      (.pi fun i => algebraMap F (E i)) = algebraMap F S from by rw [h, hp.desc_right]) x
  exact ⟨i, ⟨v, vs⟩, fun x => DFunLike.congr_fun
    (show u.toRingHom = (v.comp (Pi.evalRingHom E i)).comp
      (.pi fun i => algebraMap L (E i)) from by rw [h, hp.desc_left]) x⟩

include hp in
lemma RingPushout.factor_unique {S : Type} [CommRing S] [Algebra F S]
    {i j} (v : E i →ₐ[F] S) (v' : E j →ₐ[F] S)
    (h : ∀ x : L, v (algebraMap L _ x) = v' (algebraMap L _ x)) :
    v.toRingHom.comp (Pi.evalRingHom E i) = v'.toRingHom.comp (Pi.evalRingHom E j) :=
  hp.ext (RingHom.ext h) (RingHom.ext fun x => (v.commutes x).trans (v'.commutes x).symm)

variable [Algebra.IsAlgebraic K L] [∀ i, Algebra.IsAlgebraic F (E i)]
    (c : ∀ i, AlgebraicClosure L →ₐ[L] AlgebraicClosure (E i))
    (d : ∀ i, AlgebraicClosure F →ₐ[F] AlgebraicClosure (E i))
    {t : I → GalAbs K}
    (ht : ∀ i, IsTranslator a b (c i) (d i) (t i))

include hp ht in
private lemma stabilize (h) (i j) (δ)
    (he : restrict a h * t i = t j * restrict b δ) :
    (embedding (d i)).toRingHom.comp (Pi.evalRingHom E i) =
      (δ⁻¹.toAlgHom.comp (embedding (d j))).toRingHom.comp (Pi.evalRingHom E j) := by
  apply hp.factor_unique
  intro x
  change _ = δ⁻¹ (embedding _ _)
  rw [← (ht i).embedding, ← (ht j).embedding, ← restrict_apply, ← AlgEquiv.mul_apply,
    map_inv, ← mul_inv_rev, ← he, mul_inv_rev, ← map_inv, AlgEquiv.mul_apply, restrict_embedding]

include hp ht in
/-- Mackey squares for a field tensor product decomposition. -/
theorem galMackey [Finite I] :
    IsCMackey (restrict a) (restrict b)
      (fun i => restrict (c i)) (fun i => restrict (d i)) t where
  comm i := (ht i).comm
  disjoint h i j δ he := index_eq_of_factor_pi (stabilize a b hp c d ht h i j δ he)
  lift h i δ he := by
    have hs := stabilize a b hp c d ht h i i δ he
    have hh : δ ∈ (restrict (d i)).range := by
      rw [mem_range_restrict]
      intro x
      obtain ⟨y, rfl⟩ := Function.surjective_eval (β := E) i x
      have hy : embedding (d i) (y i) = δ⁻¹ (embedding (d i) (y i)) :=
        DFunLike.congr_fun hs y
      simpa using congrArg δ hy
    obtain ⟨e, rfl⟩ := hh
    refine ⟨e, restrict_injective a (mul_right_cancel (((ht i).comm e).trans he.symm)), rfl⟩
  cover g := by
    obtain ⟨i, v, hv⟩ := hp.factor (b.comp (g⁻¹.toAlgHom.comp (embedding a)))
    obtain ⟨δ, hδ⟩ := exists_gal_postcomp (embedding (d i)) v
    have hr : g * restrict b δ * (t i)⁻¹ ∈ (restrict a).range := by
      rw [mem_range_restrict]
      intro x
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
      have hh : restrict b δ ((t i)⁻¹ (embedding a x)) = g⁻¹ (embedding a x) := by
        apply embedding_injective b
        rw [restrict_apply, (ht i).embedding, hδ]
        exact (hv x).symm
      rw [hh]
      simp
    obtain ⟨h, hh⟩ := hr
    refine ⟨h, i, δ⁻¹, ?_⟩
    rw [hh, inv_mul_cancel_right, map_inv]
    exact (mul_inv_cancel_right g (restrict b δ)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
