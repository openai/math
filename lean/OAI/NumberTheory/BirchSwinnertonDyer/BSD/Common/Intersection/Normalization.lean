module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.NoetherNormalization

/-!
Finiteness of normalization over finitely generated algebras over fields, via
Noether normalization, a Cartier operator and the trace pairing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
namespace Normalization

variable {K : Type} [Field K]

variable (K) in
lemma split_field_aux {L : Type} [Field L] [Algebra K L] :
    ∃ c : L →+ K, c 1 = 1 ∧ ∀ a b, c (algebraMap K L a * b) = a * c b := by
  obtain ⟨c,h⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨c.toAddMonoidHom, ?_, ?_⟩
  · simpa using LinearMap.congr_fun h 1
  · intro a b
    exact Algebra.smul_def a b ▸ c.map_smul a b

variable (K) in
lemma split_field (p n : ℕ) [ExpChar K p] :
    ∃ c : K →+ K, c 1 = 1 ∧ ∀ a b, c (a ^ p^n * b) = a * c b :=
  @split_field_aux K _ K _ (iterateFrobenius K p n).toAlgebra

variable (K) in
open MvPolynomial in
lemma split_mvp (σ : Type) (p n : ℕ) [ExpChar K p] :
    ∃ c : MvPolynomial σ K →+ MvPolynomial σ K, c 1 = 1 ∧
      ∀ a b, c (a ^ p^n * b) = a * c b := by
  classical
  have pos := expChar_pow_pos K p n
  have le (x y : σ →₀ ℕ) : p^n • x ≤ p^n • y ↔ x ≤ y := by
    simp [Finsupp.le_def, Nat.mul_le_mul_left_iff pos]
  have inj : Function.Injective (fun x : σ →₀ ℕ => p^n • x) := by
    intro x y h
    exact le_antisymm ((le ..).mp h.le) ((le ..).mp h.ge)
  obtain ⟨f, one, mul⟩ := split_field K p n
  let g (a : MvPolynomial σ K) : MvPolynomial σ K := AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange f (map_zero _) <| Finsupp.comapDomain _ (AddMonoidAlgebra.coeff a) inj.injOn)
  have hg (a) (x) : AddMonoidAlgebra.coeff (g a) x = f (AddMonoidAlgebra.coeff a (p^n • x)) := by rfl
  let c : MvPolynomial σ K →+ MvPolynomial σ K :=
    { toFun := g
      map_zero' := by ext; simp [hg]
      map_add' := by intros; ext; simp [hg] }
  have hc (a) (x) : AddMonoidAlgebra.coeff (c a) x = f (AddMonoidAlgebra.coeff a (p^n • x)) := hg a x
  refine ⟨c, ?_, ?_⟩
  · ext x
    have : 0 = p^n • x ↔ 0 = x := by simpa using (inj.eq_iff (a := 0) (b := x))
    simp [hc, coeff_one, this, apply_ite f, one]
  intro a b
  induction a using MvPolynomial.induction_on' with
  | add a a' ha ha' =>
    rw [add_pow_expChar_pow, add_mul, map_add, ha, ha', add_mul]
  | monomial x a =>
    ext y
    have sub : p^n • y - p^n • x = p^n • (y - x) := by
      ext; simp [Nat.mul_sub]
    rw [monomial_pow, hc, coeff_monomial_mul', coeff_monomial_mul', hc]
    simp [le, apply_ite f, sub, mul]

section Field

variable (R E L : Type) [CommRing R] [IsDomain R]
  [Field E] [Field L] [Algebra R E] [IsFractionRing R E]
  [Algebra R L] [Algebra E L] [IsScalarTower R E L] [FiniteDimensional E L]

include E

lemma exists_functional [IsIntegrallyClosed R] (p : ℕ) [ExpChar R p]
    (split : ∀ n : ℕ, ∃ c : R →+ R, c 1 = 1 ∧ ∀ a b, c (a ^ p^n * b) = a * c b) :
    ∃ f : integralClosure R L →ₗ[R] R, f 1 ≠ 0 := by
  let S := separableClosure E L
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq (by
    intro x
    rw [IsScalarTower.algebraMap_apply R E L, IsScalarTower.algebraMap_apply R E S,
      IsScalarTower.algebraMap_apply E S L])
  have inj := IsFractionRing.injective R E
  have := expChar_of_injective_ringHom inj p
  have : ExpChar S p := expChar_of_injective_ringHom (algebraMap E S).injective p
  let n := IsPurelyInseparable.exponent S L
  let g := IsPurelyInseparable.iterateFrobenius S L p (n := n) le_rfl
  let tr := Algebra.trace E S
  obtain ⟨x, hx : tr x = 1⟩ := Algebra.trace_surjective E S 1
  obtain ⟨d,hne,hd⟩ := exists_integral_multiples R E {x}
  let b := d ^ p^n • x
  have hb : IsIntegral R b := by
    unfold b
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (expChar_pow_pos R p n).ne'
    rw [hk, pow_succ, mul_smul]
    exact (hd x (by simp)).smul _
  let C := integralClosure R L
  have hint (y : C) : IsIntegral R (g (y : L)) := by
    apply (isIntegral_algebraMap_iff (A := S) (B := L)).mp
    unfold g
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact (show IsIntegral R (y : L) from y.property).pow _
  have (y : C) : ∃ z, algebraMap R E z = tr (g y * b) :=
    IsIntegrallyClosed.isIntegral_iff.mp <| Algebra.isIntegral_trace <| (hint y).mul hb
  choose val hval using this
  have smul (r : R) (y : C) : val (r • y) = r ^ p^n * val y := by
    have aux : g (algebraMap R L r) = algebraMap R S (r ^ p^n) := by
      rw [IsScalarTower.algebraMap_apply R S L, map_pow]
      exact IsPurelyInseparable.iterateFrobenius_algebraMap ..
    apply inj
    rw [hval, map_mul (algebraMap R E), hval]
    change tr (g (r • (y : L)) * b) = _
    rw [Algebra.smul_def, map_mul g, aux, mul_assoc, ← Algebra.smul_def,
      tr.map_smul_of_tower, Algebra.smul_def]
  obtain ⟨c,onec,mulc⟩ := split n
  let f : C →ₗ[R] R :=
   { toFun := fun y => c (val y)
     map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      apply inj
      simp [hval, add_mul]
     map_smul' := by
      intro r y
      rw [smul, mulc]
      rfl }
  refine ⟨f, ?_⟩
  have e : val 1 = d ^ p^n * 1 := by
    apply inj
    rw [hval]
    change tr (g 1 * (d ^ p^n • x)) = _
    rw [map_one, one_mul, tr.map_smul_of_tower, hx]
    simp [Algebra.smul_def]
  change c (val 1) ≠ 0
  rwa [e, mulc, onec, mul_one]

lemma finite_of_functional [IsNoetherianRing R]
    (h : ∃ f : integralClosure R L →ₗ[R] R, f 1 ≠ 0) :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,b,hb⟩ := FiniteDimensional.exists_is_basis_integral R E L
  let c (i : s) : integralClosure R L := ⟨b i, hb i⟩
  apply Module.Finite.of_injective (LinearMap.pi fun i => f ∘ₗ LinearMap.mulRight R (c i))
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hz (i) : f (x * c i) = 0 := congrFun hx i
  apply Subtype.ext
  change (x : L) = 0
  by_contra hn
  let y := (x : L)⁻¹
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (b.repr y)
  choose a ha using hd
  have sy : (d:R) • y = ∑ i, a i • b i := by
    calc (d:R) • y
      _ = (d:R) • (∑ i, (b.repr y) i • b i) := by rw [b.sum_repr]
      _ = _ := by
        rw [Finset.smul_sum]
        simp_rw [← smul_assoc, ← ha, algebraMap_smul]
  have e : (d:R) • 1 = x * ∑ i, a i • c i := by
    apply Subtype.ext
    simpa [c] using (show (d:R) • (1 : L) = (x:L) * ∑ i, a i • b i from by
      rw [← sy, mul_smul_comm, mul_inv_cancel₀ hn])
  apply mul_ne_zero (nonZeroDivisors.ne_zero d.prop) hf
  rw [← smul_eq_mul, ← map_smul, e]

  simp [Finset.mul_sum, hz]

end Field

lemma finite_of_tower (R A L : Type) [CommRing R] [CommRing A] [Field L]
    [Algebra R A] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
    [Algebra.IsIntegral R A] (h : Module.Finite R (integralClosure R L)) :
    Module.Finite A (integralClosure A L) := by
  let f : integralClosure R L →ₗ[R] integralClosure A L :=
    { toFun := fun x => ⟨x, IsIntegral.tower_top (show IsIntegral R (x:L) from x.property)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have surj : Function.Surjective f := by
    intro x
    exact ⟨⟨x, isIntegral_trans _ (show IsIntegral A (x:L) from x.property)⟩, rfl⟩
  have := Module.Finite.of_surjective f surj
  exact .of_restrictScalars_finite R _ _

variable (K)

lemma finite_standard (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨n,g,inj,hg⟩ := exists_finite_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  have : Module.Finite R A := hg
  apply finite_of_tower R
  let := FractionRing.liftAlgebra R (FractionRing A)
  obtain ⟨p,_⟩ := ExpChar.exists K
  apply finite_of_functional R (FractionRing R)
  exact exists_functional R (FractionRing R) _ p (fun m => split_mvp K (Fin n) p m)

end Normalization

/-- Finiteness of normalization of affine domains over fields. -/
theorem finite_normalization (K A L : Type) [Field K] [CommRing A] [Field L]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra A L] [IsFractionRing A L] :
    Module.Finite A (integralClosure A L) := by
  have : IsDomain A := Function.Injective.isDomain _ (IsFractionRing.injective A L)
  have := Normalization.finite_standard K A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let e := IsLocalization.algEquiv (nonZeroDivisors A) L (FractionRing A)
  exact Module.Finite.of_injective
    (show integralClosure A L →ₗ[A] integralClosure A (FractionRing A) from
      { toFun := fun x => ⟨e x, IsIntegral.map e
          (show IsIntegral A (x:L) from x.property)⟩
        map_add' := fun x y => Subtype.ext (e.map_add x y)
        map_smul' := fun a x => Subtype.ext (map_smul e a (x : L)) })
    (fun x y h => Subtype.ext <| e.injective (congrArg Subtype.val h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection
