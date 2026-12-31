module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-!
# House estimates on fractional ideals

Spacing, packing and small representatives (covering) with explicit constants in terms
of any short integral spanning family. For Paper 7 `lem:digits` and related estimates.
We give elementary proofs by pigeonholing (instead of counting via volumes).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.House

open scoped nonZeroDivisors
open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Ideal norm to the power `1/degree`. -/
def radius (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ :=
  (FractionalIdeal.absNorm I : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)

/-- Supply of short algebraic integers spanning. A basis suffices; an integral basis
is not required. -/
def SmallSpan (K : Type*) [Field K] [NumberField K] (B : ℝ) : Prop :=
  Submodule.span ℚ {x : K | IsIntegral ℤ x ∧ house x ≤ B} = ⊤

lemma house_zero : house (0 : K) = 0 := by simp [house]

lemma house_neg (x : K) : house (-x) = house x := by simp [house]

lemma house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [sub_eq_add_neg, house_neg] using house_add_le x (-y)

lemma house_ratCast (a : ℚ) : house (a : K) = |(a : ℝ)| := by
  have h : canonicalEmbedding K (a : K) = fun _ => (a : ℂ) := by
    ext σ : 1
    exact map_ratCast σ a
  rw [house, h, pi_norm_const, Complex.norm_ratCast]

lemma abs_norm_le_house (x : K) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ K := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  apply h.trans
  have hpos : 0 < finrank ℚ K := finrank_pos
  nth_rw 2 [← Nat.sub_add_cancel hpos]
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (norm_embedding_le_house ..)
    (pow_nonneg (house_nonneg _) _)

open FractionalIdeal

variable {I J : FractionalIdeal (𝓞 K)⁰ K}

lemma ideal_norm_pos (hI : I ≠ 0) : 0 < absNorm I :=
  (absNorm_nonneg I).lt_of_ne (Ne.symm (absNorm_eq_zero_iff.not.mpr hI))

lemma radius_nonneg (I : FractionalIdeal (𝓞 K)⁰ K) : 0 ≤ radius I :=
  Real.rpow_nonneg (by exact_mod_cast absNorm_nonneg I) _

lemma radius_pos (hI : I ≠ 0) : 0 < radius I :=
  Real.rpow_pos_of_pos (by exact_mod_cast ideal_norm_pos hI) _

lemma radius_pow (I : FractionalIdeal (𝓞 K)⁰ K) :
    radius I ^ finrank ℚ K = absNorm I :=
  Real.rpow_inv_natCast_pow (by exact_mod_cast absNorm_nonneg I) finrank_pos.ne'

lemma absNorm_anti (hle : J ≤ I) (hJ : J ≠ 0) : absNorm I ≤ absNorm J := by
  have hI : I ≠ 0 := by
    rintro rfl
    exact hJ (le_bot_iff.mp hle)
  have h : J * I⁻¹ ≤ 1 := by
    rw [← mul_inv_cancel₀ hI]
    gcongr
  obtain ⟨A, hA⟩ := le_one_iff_exists_coeIdeal.mp h
  have hmul : J = (A : FractionalIdeal (𝓞 K)⁰ K) * I := by
    rw [hA, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  have hpos := ideal_norm_pos hJ
  rw [hmul, map_mul, coeIdeal_absNorm] at hpos ⊢
  have hApos : 0 < Ideal.absNorm A := by
    exact_mod_cast pos_of_mul_pos_left hpos (absNorm_nonneg I)
  exact le_mul_of_one_le_left (absNorm_nonneg I) (by exact_mod_cast hApos)

/-- Ideal spacing. -/
lemma radius_le_house {x : K} (hxI : x ∈ I) (hx : x ≠ 0) :
    radius I ≤ house x := by
  have hle := absNorm_anti (spanSingleton_le_iff_mem.mpr hxI) (by rwa [Ne, spanSingleton_eq_zero_iff])
  rw [absNorm_span_singleton] at hle
  by_contra! h
  have hp := pow_lt_pow_left₀ h (house_nonneg x) (show finrank ℚ K ≠ 0 from finrank_pos.ne')
  rw [radius_pow] at hp
  exact hp.not_ge (le_trans (by exact_mod_cast hle) (abs_norm_le_house x))

variable {B : ℝ}

lemma smallSpan_of_basis {ι : Type*} (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ B) : SmallSpan K B := by
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hb i)

lemma exists_smallSpan (K : Type*) [Field K] [NumberField K] :
    ∃ B, 0 < B ∧ SmallSpan K B := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => house (integralBasis K i))).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    smallSpan_of_basis (integralBasis K) (fun i => ⟨?_, ?_⟩)⟩
  · rw [integralBasis_apply]
    exact (RingOfIntegers.basis K i).property
  · exact le_trans (hB ⟨i, rfl⟩) (le_max_right ..)

local notation "D" => finrank ℚ K

lemma SmallSpan.exists_basis (h : SmallSpan K B) :
    ∃ b : Basis (Fin D) ℚ K, ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ B := by
  obtain ⟨s, hsub, hspan, hli⟩ :=
    exists_linearIndependent ℚ {x : K | IsIntegral ℤ x ∧ house x ≤ B}
  let b : Basis s ℚ K := Basis.mk hli (by rw [Subtype.range_val, hspan, h])
  have := Module.Finite.finite_basis b
  cases nonempty_fintype s
  refine ⟨b.reindex (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm), fun i => ?_⟩
  simp [b]
  exact hsub (Subtype.property _)

lemma SmallSpan.one_le (h : SmallSpan K B) : 1 ≤ B := by
  obtain ⟨b, hb⟩ := h.exists_basis
  let i : Fin D := ⟨0, finrank_pos⟩
  exact le_trans (one_le_house_of_isIntegral (hb i).1 (b.ne_zero i)) (hb i).2

private lemma house_comb_le (b : Fin D → K) (hb : ∀ i, house (b i) ≤ B)
    (a : Fin D → ℚ) (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i, |(a i : ℝ)| ≤ r) :
    house (∑ i, a i • b i) ≤ D * B * r := by
  apply (house_sum_le_sum_house ..).trans
  calc
    _ ≤ ∑ _i : Fin D, r * B := Finset.sum_le_sum fun i _ => by
      rw [Rat.smul_def]
      refine (house_mul_le ..).trans ?_
      rw [house_ratCast]
      exact mul_le_mul (ha i) (hb i) (house_nonneg _) hr
    _ = _ := by simp [mul_assoc, mul_comm r]

lemma SmallSpan.approx_integer (h : SmallSpan K B) (x : K) :
    ∃ a : K, IsIntegral ℤ a ∧ house (x - a) ≤ D * B := by
  obtain ⟨b, hb⟩ := h.exists_basis
  let m := fun i => ⌊b.repr x i⌋
  refine ⟨∑ i, m i • b i, ?_, ?_⟩
  · exact (integralClosure ℤ K).sum_mem (fun i _ => (integralClosure ℤ K).zsmul_mem (hb i).1 _)
  have hm := house_comb_le b (fun i => (hb i).2)
    (fun i => b.repr x i - m i) 1 zero_le_one ?_
  · simpa only [sub_smul, Finset.sum_sub_distrib, Basis.sum_repr,
      Int.cast_smul_eq_zsmul, mul_one] using hm
  · intro i
    exact_mod_cast (show |b.repr x i - m i| ≤ 1 by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le)

private lemma shortIntegral (A : Ideal (𝓞 K)) (hA : A ≠ ⊥) (h : SmallSpan K B) :
    ∃ x ∈ (A : FractionalIdeal (𝓞 K)⁰ K), x ≠ 0 ∧
      house x ≤ D * B * radius (A : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let r := radius (A : FractionalIdeal (𝓞 K)⁰ K)
  have hr : 0 ≤ r := radius_nonneg _
  have hc : Ideal.absNorm A < (⌊r⌋₊ + 1) ^ D := by
    have hlt := pow_lt_pow_left₀ (Nat.lt_floor_add_one r) hr
      (show D ≠ 0 from finrank_pos.ne')
    rw [radius_pow, coeIdeal_absNorm] at hlt
    exact_mod_cast hlt
  have : Finite (𝓞 K ⧸ A) :=
    Nat.finite_of_card_ne_zero (show Ideal.absNorm A ≠ 0 from Ideal.absNorm_eq_zero_iff.not.mpr hA)
  cases nonempty_fintype (𝓞 K ⧸ A)
  rw [show Ideal.absNorm A = Nat.card (𝓞 K ⧸ A) from rfl, Nat.card_eq_fintype_card] at hc
  obtain ⟨b, hb⟩ := h.exists_basis
  let f (a : Fin D → Fin (⌊r⌋₊ + 1)) : 𝓞 K :=
    ⟨∑ i, ((a i).val : ℚ) • b i, (integralClosure ℤ K).sum_mem fun i _ => by
      rw [Nat.cast_smul_eq_nsmul]
      exact (integralClosure ℤ K).nsmul_mem (hb i).1 _⟩
  obtain ⟨a, c, hac, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => Ideal.Quotient.mk A (f a)) (by simpa using hc)
  let u i := ((a i).val : ℚ) - (c i).val
  refine ⟨∑ i, u i • b i, ?_, ?_, house_comb_le b (fun i => (hb i).2) _ _ hr ?_⟩
  · rw [mem_coeIdeal]
    refine ⟨f a - f c, Ideal.Quotient.eq.mp he, ?_⟩
    rw [map_sub]
    simp only [u, sub_smul, Finset.sum_sub_distrib]
    rfl
  · intro heq
    apply hac
    ext i
    have hu := (Fintype.linearIndependent_iff.mp b.linearIndependent) u heq i
    exact_mod_cast sub_eq_zero.mp hu
  · intro i
    have hval (j : Fin (⌊r⌋₊ + 1)) : (j.val : ℝ) ≤ r :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) (Nat.floor_le hr)
    dsimp [u]
    push_cast
    exact abs_sub_le_of_nonneg_of_le (by positivity) (hval _) (by positivity) (hval _)

lemma exists_nat_mem (hI : I ≠ 0) : ∃ n : ℕ, 0 < n ∧ (n : K) ∈ I := by
  refine ⟨Ideal.absNorm I.num, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (num_eq_zero_iff.not.mpr hI)), I.num_le ?_⟩
  rw [mem_coeIdeal]
  exact ⟨_, I.num.absNorm_mem, map_natCast _ _⟩

lemma radius_nat_mul (n : ℕ) (I : FractionalIdeal (𝓞 K)⁰ K) :
    radius (spanSingleton _ (n : K) * I) = n * radius I := by
  apply pow_left_inj₀ (radius_nonneg _) (mul_nonneg (by positivity) (radius_nonneg _))
    (show D ≠ 0 from finrank_pos.ne') |>.mp
  rw [mul_pow, radius_pow, radius_pow, map_mul, absNorm_span_singleton, Algebra.norm_natCast]
  simp

lemma SmallSpan.short_mem (h : SmallSpan K B) (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ house x ≤ D * B * radius I := by
  obtain ⟨n, hn, hnI⟩ := exists_nat_mem (inv_ne_zero hI)
  let P := spanSingleton (𝓞 K)⁰ (n : K)
  have hple : P ≤ I⁻¹ := spanSingleton_le_iff_mem.mpr hnI
  have hne : P * I ≠ 0 :=
    mul_ne_zero (spanSingleton_eq_zero_iff.not.mpr (Nat.cast_ne_zero.mpr hn.ne')) hI
  have hle : P * I ≤ 1 := by
    rw [← inv_mul_cancel₀ hI]
    gcongr
  obtain ⟨A, hA⟩ := le_one_iff_exists_coeIdeal.mp hle
  have hAne : A ≠ 0 := by
    rintro rfl
    apply hne
    rw [← hA]
    simp
  obtain ⟨y, hy, hyne, hyb⟩ := shortIntegral A hAne h
  rw [hA] at hy hyb
  rw [mem_singleton_mul] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨x, hx, right_ne_zero_of_mul hyne, ?_⟩
  rw [house_nat_mul, radius_nat_mul, mul_left_comm (D * B : ℝ)] at hyb
  exact le_of_mul_le_mul_left hyb (by positivity)

omit [NumberField K] in
lemma mul_mem_of_integral {a x : K} (ha : IsIntegral ℤ a) (hx : x ∈ I) : a * x ∈ I := by
  let M := (I : Submodule (𝓞 K) K)
  exact M.smul_mem ⟨a, ha⟩ hx

/-- Find small representatives modulo any (fractional) ideal. -/
lemma SmallSpan.representative (h : SmallSpan K B) (hI : I ≠ 0) (x : K) :
    ∃ y : K, x - y ∈ I ∧ house y ≤ (D * B)^2 * radius I := by
  obtain ⟨z, hz, hzne, hzb⟩ := h.short_mem hI
  obtain ⟨a, ha, hb⟩ := h.approx_integer (x / z)
  refine ⟨(x / z - a) * z, ?_, ?_⟩
  · rw [sub_mul, div_mul_cancel₀ _ hzne, sub_sub_cancel]
    exact mul_mem_of_integral ha hz
  · rw [sq, mul_assoc]
    exact (house_mul_le ..).trans (mul_le_mul hb hzb (house_nonneg _) ((house_nonneg _).trans hb))

/-- Coloring modulo n times the lattice. -/
private lemma exists_color {M : Type*} [AddCommGroup M] {ι : Type*}
    (b : Basis ι ℤ M) [Fintype ι] (n : ℕ) :
    ∃ f : M → ι → ZMod n, ∀ x y, f x = f y → ∃ z : M, x - y = n • z := by
  refine ⟨fun x i => b.repr x i, fun x y hxy => ?_⟩
  have h (i : ι) : (n : ℤ) ∣ b.repr (x - y) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, map_sub, Finsupp.sub_apply, Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun hxy i)
  choose a ha using h
  refine ⟨∑ i, a i • b i, ?_⟩
  calc
    _ = ∑ i, b.repr (x - y) i • b i := (b.sum_repr _).symm
    _ = _ := by simp only [ha, mul_smul, natCast_zsmul, Finset.smul_sum]

/-- If pairwise differences are in an ideal and have house bounded by `T * radius I`,
at most `(T + 1)^degree` points. Applies to any coset intersected with a ball via triangle
inequality. -/
lemma packing {T : ℝ} {S : Set K} (hT : 0 ≤ T) (hI : I ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ I ∧ house (x - y) ≤ T * radius I) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (T + 1) ^ D := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨o, ho⟩
  · simp
    positivity
  let n := ⌊T⌋₊ + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let g : S → I := fun x => ⟨x - o, (h _ x.property o ho).1⟩
  obtain ⟨f, hf⟩ := exists_color (fractionalIdealBasis K I) n
  have hinj : Function.Injective (f ∘ g) := by
    intro x y hxy
    obtain ⟨z, hz⟩ := hf _ _ hxy
    have he : (x : K) - y = (n : K) * z := by
      have e := congrArg (fun w : I => (w : K)) hz
      change x.val - o - (y.val - o) = n • z.val at e
      simpa using e
    apply Subtype.ext
    by_contra hne
    have hzne : (z : K) ≠ 0 := right_ne_zero_of_mul (he ▸ sub_ne_zero.mpr hne)
    have hb := (h _ x.property _ y.property).2
    rw [he, house_nat_mul] at hb
    have htn : T < n := by simpa [n] using Nat.lt_floor_add_one T
    exact hb.not_gt (mul_lt_mul_of_pos_right htn (radius_pos hI) |>.trans_le
      (mul_le_mul_of_nonneg_left (radius_le_house (show z.val ∈ I from z.property) hzne)
        (by positivity)))
  have := Finite.of_injective _ hinj
  refine ⟨Set.toFinite S, ?_⟩
  classical
  cases nonempty_fintype S
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, ZMod.card] at hc
  have he := (finrank_eq_card_basis (basisOfFractionalIdeal K (Units.mk0 I hI))).symm
  have hc' : Fintype.card S ≤ n ^ D := by
    rw [← he]
    exact hc
  have hn : (n : ℝ) ≤ T + 1 := by simpa [n] using add_le_add_left (Nat.floor_le hT) 1
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hn _)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact_mod_cast hc'

end OAI.ArithmeticGeometry.Langlands.House
