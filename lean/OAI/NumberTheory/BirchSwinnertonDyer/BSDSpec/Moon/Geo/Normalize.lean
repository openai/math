module
public import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Counting points on a normalized chart

Apply Noether normalization generically and clear denominators from the
monic relations in suitably rescaled coordinates. This gives a bound on
point counts away from the zeros of one element of the base.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped nonZeroDivisors
open MvPolynomial

namespace BSDSpec.Moon.Geo

variable {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

omit [IsDomain R] in
/-- Rescale the coordinates of a normalization so each lifts through A. -/
private lemma coordinates (K B : Type)
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B] [Nontrivial B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B]
    [Algebra K B] [Algebra.FiniteType K B] [IsScalarTower R K B] :
    ∃ (d : ℕ) (i : MvPolynomial (Fin d) R →ₐ[R] A) (j : MvPolynomial (Fin d) K →ₐ[K] B),
      Function.Injective j ∧ j.IsIntegral ∧
      (algebraMap A B).comp i.toRingHom = j.toRingHom.comp (algebraMap _ _) := by
  obtain ⟨d, k, hi, hk⟩ := exists_integral_inj_algHom_of_fg K B
  have lift (n : Fin d) : ∃ (c : Kˣ) (x : A),
      algebraMap A B x = algebraMap K B c * k (X n) := by
    obtain ⟨⟨x, _, r, hr, rfl⟩, e⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid A R⁰) (k (X n))
    obtain ⟨c, hc⟩ := IsLocalization.map_units K (⟨r, hr⟩ : R⁰)
    exact ⟨c, x, by rw [hc, ← e, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, mul_comm]⟩
  choose c x e using lift
  let s (c : Fin d → Kˣ) : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
    aeval (fun n => C (c n : K) * X n)
  have inv (c : Fin d → Kˣ) : (s c⁻¹).comp (s c) = AlgHom.id _ _ := by
    apply algHom_ext
    intro n
    simp only [s, AlgHom.comp_apply, aeval_X, map_mul, aeval_C]
    simp [← mul_assoc, ← map_mul]
  have bij : Function.Bijective (s c) :=
    (AlgEquiv.ofAlgHom (s c) (s c⁻¹) (by simpa using inv c⁻¹) (inv c)).bijective
  refine ⟨d, aeval x, k.comp (s c), hi.comp bij.injective,
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ bij.surjective) hk, ?_⟩
  rw [MvPolynomial.algebraMap_def]
  apply ringHom_ext
  · intro r
    simp [← IsScalarTower.algebraMap_apply]
  · intro n
    simp [s, e]

private lemma clear_relations (K B : Type)
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B] [Nontrivial B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B]
    [Algebra K B] [Algebra.FiniteType K B] [IsScalarTower R K B]
    (inj : Function.Injective (algebraMap A B)) :
    ∃ (d : ℕ) (i : MvPolynomial (Fin d) R →ₐ[R] A),
      Function.Injective i ∧
      ∀ x : A, ∃ r : R, r ≠ 0 ∧ i.toRingHom.IsIntegralElem (r • x) := by
  obtain ⟨d, i, j, hj, ht, e⟩ := coordinates (R := R) (A := A) K B
  let P := MvPolynomial (Fin d) R
  let Q := MvPolynomial (Fin d) K
  refine ⟨d, i, ?_, fun x => ?_⟩
  · have h : Function.Injective ((algebraMap A B).comp i.toRingHom) := by
      rw [e]
      exact hj.comp (MvPolynomial.map_injective _ (IsFractionRing.injective R K))
    exact h.of_comp (f := algebraMap A B)
  · let : Algebra P A := i.toRingHom.toAlgebra
    let : Algebra P B := ((algebraMap A B).comp i.toRingHom).toAlgebra
    let : Algebra Q B := j.toRingHom.toAlgebra
    have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower P Q B := IsScalarTower.of_algebraMap_eq' e
    obtain ⟨⟨-, r, hr, rfl⟩, hx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (R := P) (Rₘ := Q) (R⁰.map C) (algebraMap A B x) (ht _)
    refine ⟨r, nonZeroDivisors.ne_zero hr, (isIntegral_algHom_iff (IsScalarTower.toAlgHom P A B) inj).mp ?_⟩
    rw [Algebra.smul_def, ← i.commutes, map_mul]
    exact hx

private lemma normalization (R A : Type) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Algebra.FiniteType R A] :
    ∃ (d : ℕ) (i : MvPolynomial (Fin d) R →ₐ[R] A),
      Function.Injective i ∧
      ∀ x : A, ∃ r : R, r ≠ 0 ∧ i.toRingHom.IsIntegralElem (r • x) := by
  let K := FractionRing R
  let B := Localization (Algebra.algebraMapSubmonoid A R⁰)
  have inj : Function.Injective (algebraMap A B) := IsLocalization.injective B
    (M := Algebra.algebraMapSubmonoid A R⁰) (by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero
        ((FaithfulSMul.algebraMap_injective R A).ne_iff' (map_zero _) |>.mpr (nonZeroDivisors.ne_zero hr)))
  have := inj.nontrivial
  have : IsLocalization (R⁰.map (algebraMap R A)) B :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B)
  let : Algebra K B := localizationAlgebra R⁰ A
  have : IsScalarTower R K B := isScalarTower_localizationAlgebra R⁰ A
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    (RingHom.finiteType_localizationPreserves (algebraMap R A) R⁰ K B
      (RingHom.finiteType_algebraMap.mpr inferInstance))
  exact clear_relations K B inj

end

/-! ## Point count -/

private lemma fiber_count {I J : Type} [Finite J] (u : I → J) (N : ℕ)
    (h : ∀ j, Finite {i // u i = j} ∧ Nat.card {i // u i = j} ≤ N) :
    Finite I ∧ Nat.card I ≤ N * Nat.card J := by
  have (j : J) : Finite {i // u i = j} := (h j).1
  let e := Equiv.sigmaFiberEquiv u
  refine ⟨Finite.of_equiv _ e, ?_⟩
  let := Fintype.ofFinite J
  rw [← Nat.card_congr e, Nat.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => N) (fun j _ => (h j).2)).trans ?_
  simp [mul_comm, Nat.card_eq_fintype_card]

omit [IsDomain R] in
private lemma chart_count (d : ℕ) (F : Type) [Field F] [Finite F]
    [Subsingleton (R →+* F)] :
    Finite (MvPolynomial (Fin d) R →+* F) ∧
    Nat.card (MvPolynomial (Fin d) R →+* F) ≤ Nat.card F ^ d := by
  have h : Function.Injective (fun f : MvPolynomial (Fin d) R →+* F => fun i => f (X i)) :=
    fun f g e => ringHom_ext (fun r => DFunLike.congr_fun (Subsingleton.elim (f.comp C)
      (g.comp C)) r) (congrFun e)
  exact ⟨Finite.of_injective _ h, by simpa [Nat.card_pi] using Nat.card_le_card_of_injective _ h⟩

/-- A chart of relative dimension d on the generic fiber normalized after shrinking the base:
there's an injection of the polynomial algebra, and the open where s ≠ 0
has O(q^d) points over finite fields (with at most one base map). -/
public lemma point_count (R A : Type) [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Algebra.FiniteType R A] :
    ∃ (d : ℕ) (i : MvPolynomial (Fin d) R →ₐ[R] A),
      Function.Injective i ∧
      ∃ (s : A) (N : ℕ), s ≠ 0 ∧ ∀ (F : Type) [Field F] [Finite F] [Subsingleton (R →+* F)],
        Finite {f : A →+* F // f s ≠ 0} ∧
        Nat.card {f : A →+* F // f s ≠ 0} ≤ N * Nat.card F ^ d := by
  classical
  obtain ⟨d, i, hi, h⟩ := normalization R A
  obtain ⟨n, k, hk⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType R A from inferInstance)
  choose r hr hp using fun j => h (k (X j))
  choose p mp hp using hp
  let y (j) := r j • k (X j)
  let s := ∏ j, algebraMap R A (r j)
  let N := ∏ j, (p j).natDegree
  refine ⟨d, i, hi, s, N, Finset.prod_ne_zero_iff.mpr (fun j _ =>
    ((FaithfulSMul.algebraMap_injective R A).ne_iff' (map_zero _)).mpr (hr j)), ?_⟩
  intro F _ _ _
  obtain ⟨hf, hd⟩ := chart_count (R := R) d F
  refine (fiber_count (fun f : {f : A →+* F // f s ≠ 0} => f.1.comp i.toRingHom) N
    ?_).imp_right (fun e => e.trans (Nat.mul_le_mul_left N hd))
  intro t
  let z (j) := ((p j).map t).roots.toFinset
  let D := {f : {f : A →+* F // f s ≠ 0} // f.1.comp i.toRingHom = t}
  let u (f : D) (j) : z j := ⟨f.1.1 (y j), by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots ((mp j).map _).ne_zero).mpr
    rw (occs := .pos [1]) [Polynomial.IsRoot, Polynomial.eval_map, ← f.property, ← Polynomial.hom_eval₂,
      hp, map_zero]⟩
  suffices Function.Injective u by
    refine ⟨Finite.of_injective _ this, (Nat.card_le_card_of_injective _ this).trans ?_⟩
    rw [Nat.card_pi]
    refine _root_.Finset.prod_le_prod fun j _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  rintro ⟨⟨f, hf⟩, ft⟩ ⟨⟨g, hg⟩, gt⟩ e
  apply Subtype.ext; apply Subtype.ext
  refine (RingHom.cancel_right (f := k.toRingHom) hk).mp ?_
  have same (r : R) : f (algebraMap R A r) = g (algebraMap R A r) :=
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap R A))
      (g.comp (algebraMap R A))) _
  change f.comp _ = g.comp _
  apply ringHom_ext
  · simpa using same
  · intro j
    have e' : f (r j • k (X j)) = g (r j • k (X j)) :=
      congrArg Subtype.val (congrFun e j)
    rw [Algebra.smul_def, map_mul, map_mul, ← same] at e'
    dsimp only [s] at hf
    rw [map_prod] at hf
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mp hf j (Finset.mem_univ _)) e'

end BSDSpec.Moon.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
