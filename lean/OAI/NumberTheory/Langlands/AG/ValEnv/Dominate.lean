module

public import OAI.NumberTheory.Langlands.AG.ValEnv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Basic.Real.Embedding
import Mathlib.Algebra.Order.Group.Units
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Prescribing a positive real valuation

For any nonunit, nonnilpotent element in a local ring, we can prescribe
its value by mapping to a real valuation ring of an algebraically
closed field.
-/

open CategoryTheory IsLocalRing

namespace OAI.NumberTheory.Langlands.AG.ValEnv

variable {k : Type} [CommRing k]
  {K : Type} [Field K]

private lemma arch (V : ValuationSubring K) (t : V)
    (hb : ∀ x : K, ∃ n : ℕ, (t : K)^n * x ∈ V)
    (hm : (Ideal.span {t}).radical = maximalIdeal V) :
    Archimedean (Additive V.ValueGroupˣ) := by
  constructor
  intro x y hy
  obtain ⟨a, ha⟩ := V.valuation_surjective x.toMul
  obtain ⟨b, he⟩ := V.valuation_surjective (y.toMul⁻¹ : V.ValueGroupˣ)
  have hlt : V.valuation b < 1 := by
    rw [he]; exact show y.toMul⁻¹ < 1 from inv_lt_one'.mpr hy
  let u : V := ⟨b, (V.valuation_le_one_iff _).mp hlt.le⟩
  have : u ∈ (Ideal.span {t}).radical := by rw [hm]; exact (V.valuation_lt_one_iff _).mpr hlt
  obtain ⟨m, hm⟩ := this
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hm
  have e : b^m = (t : K) * v := congrArg Subtype.val hv
  obtain ⟨n, hn⟩ := hb a
  have : b^(m*n) * a ∈ V := by
    rw [pow_mul, e, mul_pow, mul_comm _ ((v:K)^n), mul_assoc]
    exact mul_mem (V.pow_mem v.property _) hn
  rw [← V.valuation_le_one_iff, map_mul, map_pow, he, ha] at this
  have hh : (y.toMul⁻¹) ^ (m*n) * x.toMul ≤ 1 := this
  rw [inv_pow, inv_mul_le_iff_le_mul, mul_one] at hh
  exact ⟨_, hh⟩

private lemma real_value (V : ValuationSubring K) [Archimedean (Additive V.ValueGroupˣ)]
    {t : K} (ht : t ≠ 0) (ht' : V.valuation t < 1) {r : ℝ} (hr : 0 < r) :
    ∃ v : K → ℝ, v t = r ∧ (∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) ∧
      ∀ x, x ≠ 0 → (0 ≤ v x ↔ x ∈ V) := by
  classical
  obtain ⟨f, hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective
    (Additive V.ValueGroupˣ)
  have sm : StrictMono f := (OrderHomClass.monotone f).strictMono_of_injective hf
  let g (x : K) (h : x ≠ 0) : Additive V.ValueGroupˣ :=
    .ofMul (Units.mk0 (V.valuation x) ((map_ne_zero _).mpr h))
  have hp : 0 < -f (g t ht) := by rw [neg_pos, ← map_zero f, sm.lt_iff_lt]; exact ht'
  let a := r / -f (g t ht)
  refine ⟨fun x => if h : x ≠ 0 then a * -f (g x h) else 0, ?_, ?_, ?_⟩
  · dsimp only
    rw [dite_eq_left ht]
    exact div_mul_cancel₀ _ hp.ne'
  · intro x y hx hy
    have e : g (x*y) (mul_ne_zero hx hy) = g x hx + g y hy :=
      Additive.toMul.injective (Units.ext (map_mul V.valuation x y))
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy), e, map_add, neg_add, mul_add]
  · intro x hx
    dsimp only
    rw [dite_eq_left hx, mul_nonneg_iff_of_pos_left (show 0 < a from div_pos hr hp),
      neg_nonneg, ← map_zero f, sm.le_iff_le]
    exact V.valuation_le_one_iff x

variable {A : CommAlgCat.{0} k}

private lemma of_field [IsLocalRing A] {t : A} (ht : ¬ IsUnit t) {r : ℝ} (hr : 0 < r)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra A K] (hne : algebraMap A K t ≠ 0)
    (hb : ∀ x : K, ∃ n : ℕ, IsIntegral A ((algebraMap A K t)^n * x)) :
    ∃ (B : ValEnv k) (f : A ⟶ B.R), IsAlgClosed B.K ∧ B.ι (f t) ≠ 0 ∧
      B.val (B.ι (f t)) = r := by
  obtain ⟨W, hw, hl⟩ := exists_factor_valuationRing (algebraMap A K)
  let fw : A →+* W := (algebraMap A K).codRestrict W.toSubring hw
  have ht' : ¬ IsUnit (fw t) := fun h => ht (hl.1 _ h)
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp ht')
  have : p.IsPrime := hp.1.1
  let V := W.ofPrime p
  let f : A →+* V := (algebraMap W V).comp fw
  have hm := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes V p _ hp
  rw [Ideal.map_span, Set.image_singleton, IsLocalization.AtPrime.map_eq_maximalIdeal] at hm
  change (Ideal.span {f t}).radical = maximalIdeal V at hm
  let := f.toAlgebra
  have : IsScalarTower A V K := .of_algebraMap_eq fun _ => rfl
  have : Archimedean (Additive V.ValueGroupˣ) := by
    refine arch V (f t) (fun x => ?_) hm
    obtain ⟨n, hn⟩ := hb x
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hn.tower_top (A := V))
    exact ⟨n, hy ▸ y.property⟩
  have ht'' : V.valuation (f t) < 1 :=
    (V.valuation_lt_one_iff _).mp (hm.le (Ideal.le_radical (Ideal.subset_span rfl)))
  obtain ⟨v, hv, vm, vV⟩ := real_value V hne ht'' hr
  let := (f.comp (algebraMap k A)).toAlgebra
  let := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let B : ValEnv k := {
    R := CommAlgCat.of k V
    K := CommAlgCat.of k K
    ι := CommAlgCat.ofHom ⟨algebraMap V K, fun _ => rfl⟩
    field := Field.toIsField K
    inj := Subtype.val_injective
    val := v
    val_mul := vm _ _
    mem {x} hx := (vV x hx).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩;exact y.property⟩
  }
  exact ⟨B, CommAlgCat.ofHom ⟨f, fun _ => rfl⟩,
    @IsAlgClosed.of_ringEquiv K _ B.K B.instFieldCarrierK (.refl K) _, hne, hv⟩

private lemma integral_field (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra R K), IsAlgClosed K ∧ Algebra.IsIntegral R K := by
  obtain ⟨p, hp⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field p
  exact ⟨AlgebraicClosure (R ⧸ p), inferInstance, inferInstance, inferInstance, .trans (R ⧸ p)⟩

/-- For any nonunit, nonnilpotent element in a local ring, we can prescribe
a positive value by mapping to a real valuation ring of an algebraically
closed field. This need not be a local hom on the original ring. -/
public lemma prescribe {k : Type} [CommRing k] {A : CommAlgCat.{0} k}
    [IsLocalRing A] {t : A} (ht : ¬ IsUnit t) (hn : ¬ IsNilpotent t) {r : ℝ} (hr : 0 < r) :
    ∃ (B : ValEnv k) (f : A ⟶ B.R), IsAlgClosed B.K ∧ B.ι (f t) ≠ 0 ∧
      B.val (B.ι (f t)) = r := by
  let R := Localization.Away t
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp
    (mt (IsLocalization.subsingleton_iff (M := .powers t) (S := R)).mp hn)
  obtain ⟨K, _, _, _, _⟩ := integral_field R
  let := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq fun _ => rfl
  refine of_field ht hr K ?_ (fun x => ?_)
  · exact ((IsLocalization.Away.algebraMap_isUnit t (S := R)).map (algebraMap R K)).ne_zero
  · obtain ⟨⟨_, n, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (.powers t) x (show IsIntegral R x from Algebra.IsIntegral.isIntegral _)
    refine ⟨n, ?_⟩
    rw [← map_pow, ← Algebra.smul_def]
    exact h

end OAI.NumberTheory.Langlands.AG.ValEnv
