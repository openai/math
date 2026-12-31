module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic
public import OAI.ArithmeticGeometry.Langlands.Pack.Height

/-!
# An elementary denominator growth lemma

In a number field, if dx^n is integral for x nonintegral, then
d^degree ≥ 2^n. Indeed dx^j is integral for all j≤n; and all the
binary sums with weights x^j are distinct mod the ring of integers
(otherwise a difference yields a monic relation).
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Polynomial Finset

abbrev Bits (n : ℕ) := Fin n → Fin 2

variable {n : ℕ}

def word (w : Bits n) : ℤ[X] :=
  ∑ i, C ((w i).val : ℤ) * X^(i.val+1)

theorem word_coeff (w : Bits n) (i : Fin n) :
    (word w).coeff (i.val+1) = (w i).val := by
  simp only [word, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ h; rw [ite_eq_right]; omega
  · simp

theorem word_zero (w : Bits n) (k : ℕ) (h : k = 0 ∨ n < k) :
    (word w).coeff k = 0 := by
  simp only [word, finsetSum_coeff, coeff_C_mul_X_pow]
  exact sum_eq_zero fun i _ ↦ ite_eq_right (by omega)

theorem word_inj : Function.Injective (word (n := n)) := by
  intro w z h
  funext i
  have g := word_coeff w i
  rw [h, word_coeff] at g
  omega

variable {E : Type} [Field E]

theorem word_distinct {x : E} (hx : ¬ IsIntegral ℤ x) (w z : Bits n)
    (h : IsIntegral ℤ (aeval x (word w) - aeval x (word z))) :
    w = z := by
  by_contra ne
  let p := word w - word z
  have lead : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr (fun e ↦ ne (word_inj e)))
  have hs : ¬ (p.natDegree = 0 ∨ n < p.natDegree) := by
    intro hs
    apply lead
    rw [leadingCoeff]
    change (word w - word z).coeff p.natDegree = 0
    rw [coeff_sub, word_zero _ _ hs, word_zero _ _ hs, sub_zero]
  let i : Fin n := ⟨p.natDegree - 1,by omega⟩
  have hi : p.natDegree = i.val+1 := by unfold i; simp; omega
  have e : p.leadingCoeff = (w i).val - ((z i).val : ℤ) := by
    rw [leadingCoeff, hi]
    unfold p
    rw [coeff_sub, word_coeff, word_coeff]
  have deg : p.natDegree ≠ 0 := by omega
  apply hx
  have hp : IsIntegral ℤ (aeval x p) := by rw [show p = _ from rfl, map_sub]; exact h
  by_cases hm : p.leadingCoeff = 1
  · exact IsIntegral.of_aeval_monic hm deg hp
  · have mon : (-p).Monic := by rw [Monic, leadingCoeff_neg]; omega
    exact IsIntegral.of_aeval_monic mon (by simpa) (by rw [map_neg]; exact hp.neg)

theorem word_den {x : E} (hn : 0 < n) (d : ℕ) (h : IsIntegral ℤ (d*x^n)) (w : Bits n) :
    IsIntegral ℤ (d * aeval x (word w)) := by
  have hi (k : ℕ) (hk : k ≤ n) : IsIntegral ℤ (d*x^k) := by
    apply IsIntegral.of_pow hn
    have e : (d*x^k)^n = d^(n-k) * ((d:E)*x^n)^k := by
      rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk,
        ← pow_mul, Nat.mul_comm, pow_mul]
    rw [e]
    exact ((isIntegral_natCast _).pow _).mul (h.pow _)
  rw [word, map_sum, mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [map_mul, aeval_C, map_pow, aeval_X, mul_left_comm]
  exact (isIntegral_algebraMap).mul (hi _ i.isLt)

variable [NumberField E]

theorem residue_card {W : Type} [Fintype W] (y : W → E) {d : ℕ} (hd : 0 < d)
    (h : ∀ w, IsIntegral ℤ (d * y w))
    (sep : ∀ w z, IsIntegral ℤ (y w - y z) → w = z) :
    Fintype.card W ≤ d^rank E := by
  choose c hc using fun w ↦ icoord (h w)
  let r (w) (i) : ZMod d := c w i
  have hr : Function.Injective r := by
    intro w z e
    apply sep
    apply coord_integral
    intro i
    have hdiv : (d : ℤ) ∣ c w i - c z i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
        rw [Int.cast_sub]
        exact sub_eq_zero.mpr (congrFun e i))
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨k,mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity) ?_⟩
    have g : coord (d * (y w - y z)) i = d * coord (y w - y z) i := by
      rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [← g, mul_sub, map_sub, Pi.sub_apply, hc, hc]
    exact_mod_cast hk
  let : NeZero d := ⟨hd.ne'⟩
  simpa [ZMod.card, rank] using Fintype.card_le_of_injective _ hr

public theorem den_growth {x : E} (hx : ¬ IsIntegral ℤ x) {d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (h : IsIntegral ℤ (d*x^n)) :
    2^n ≤ d^rank E := by
  simpa [Bits] using residue_card (fun w : Bits n ↦ aeval x (word w)) hd
    (word_den hn d h) (word_distinct hx)

end OAI.ArithmeticGeometry.Langlands.Pack.NF

@[expose] public section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Real Finset Filter

variable {L : Type} [Field L] {f g : ℕ → L}

/-- Tiny denominator growth along a sequence. -/
def Light (f : ℕ → L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 0 < d ∧
    (d : ℝ) ≤ exp (n * ε) ∧ IsIntegral ℤ (d * f n)

namespace Light

theorem congr (h : Light f) (e : f =ᶠ[atTop] g) : Light g := by
  intro ε hε
  filter_upwards [h ε hε,e] with n hn he
  rw [← he]; exact hn

theorem shift (h : Light f) (k : ℕ) : Light (fun n ↦ f (n+k)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k] with n hn hk
  obtain ⟨d,dp,hd,hi⟩ := hN (n+k) (by omega)
  refine ⟨d,dp,hd.trans (exp_le_exp.mpr ?_),hi⟩
  rw [Nat.cast_add]
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right hk' hε.le]

theorem pair (h : Light f) (j : Light g) {t : ℕ → L}
    (combine : ∀ (n d e : ℕ), IsIntegral ℤ (d * f n) → IsIntegral ℤ (e * g n) →
      IsIntegral ℤ (d * (e : L) * t n)) : Light t := by
  intro ε hε
  have half : 0 < ε/2 := by positivity
  filter_upwards [h _ half,j _ half] with n hn jn
  obtain ⟨d,dp,hd,di⟩ := hn
  obtain ⟨e,ep,he,ei⟩ := jn
  refine ⟨d*e,by positivity,?_, ?_⟩
  · rw [Nat.cast_mul]
    apply (mul_le_mul hd he (by positivity) (exp_pos _).le).trans_eq
    rw [← exp_add]; congr 1; ring
  · rw [Nat.cast_mul]
    exact combine _ _ _ di ei

theorem mul (h : Light f) (j : Light g) : Light (fun n ↦ f n * g n) := by
  apply pair h j
  intro _ _ _ hf hg
  rw [mul_mul_mul_comm]
  exact hf.mul hg

theorem add (h : Light f) (j : Light g) : Light (fun n ↦ f n + g n) := by
  apply pair h j
  intro _ _ _ hf hg
  rw [mul_add, mul_assoc, mul_left_comm, mul_assoc]
  exact ((isIntegral_natCast _).mul hf).add ((isIntegral_natCast _).mul hg)

theorem const_of_clear (x : L) {d : ℕ} (dp : 0 < d) (hx : IsIntegral ℤ (d*x)) :
    Light (fun _ ↦ x) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((d:ℝ)/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨d,dp,?_,hx⟩
  have cmp := (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.mpr hn))
  linarith [add_one_le_exp (n*ε)]

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℕ → L) (h : ∀ i, Light (f i)) :
    Light (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty]
    exact const_of_clear 0 (show 0 < 1 by decide) (by rw [mul_zero]; exact isIntegral_zero)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem integral_nf [NumberField L] (x : L) (h : Light (fun n ↦ x^n)) :
    IsIntegral ℤ x := by
  let r : ℝ := NF.rank L
  have hr : 0 < r := by unfold r; exact_mod_cast NF.rank_pos L
  have l := log_pos (by norm_num : (1:ℝ) < 2)
  let ε := log 2 / (2*r)
  obtain ⟨n,⟨d,dp,hd,hi⟩,hn⟩ := ((h ε (by unfold ε; positivity)).and (eventually_gt_atTop 0)).exists
  by_contra nx
  have lo : (2 : ℝ)^n ≤ (d : ℝ)^NF.rank L := by
    exact_mod_cast NF.den_growth nx hn dp hi
  have cmp : (2 : ℝ)^n ≤ exp (r * (n * ε)) := by
    rw [show r = _ from rfl, exp_nat_mul]
    exact lo.trans (pow_le_pow_left₀ (by positivity) hd _)
  apply (show exp (r * (n * ε)) < (2 : ℝ)^n from ?_).not_ge cmp
  rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul, exp_lt_exp]
  rw [show r * (n * ε) = n * log 2 / 2 by unfold ε; field_simp]
  linarith [show 0 < n * log 2 by positivity]

open IntermediateField
variable [CharZero L]

theorem nf_singleton {x : L} (hx : IsAlgebraic ℚ x) : NumberField ℚ⟮x⟯ := by
  let := adjoin.finiteDimensional hx.isIntegral
  exact NumberField.mk

theorem const {x : L} (hx : IsAlgebraic ℚ x) : Light (fun _ ↦ x) := by
  let := nf_singleton hx
  let j := ℚ⟮x⟯.val.restrictScalars ℤ
  obtain ⟨d,dp,-,hi⟩ := NF.clear (AdjoinSimple.gen ℚ x)
  apply const_of_clear _ dp
  have g := hi.map j
  rw [map_mul, map_natCast] at g
  exact g

theorem integral {x : L} (hx : IsAlgebraic ℚ x) (h : Light (fun n ↦ x^n)) :
    IsIntegral ℤ x := by
  let := nf_singleton hx
  let j := ℚ⟮x⟯.val.restrictScalars ℤ
  suffices g : IsIntegral ℤ (AdjoinSimple.gen ℚ x) from g.map j
  apply integral_nf
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨d,dp,hd,hi⟩ := hn
  refine ⟨d,dp,hd,(isIntegral_algHom_iff j j.injective).mp ?_⟩
  rw [map_mul, map_natCast, map_pow]
  exact hi

end Light
end OAI.ArithmeticGeometry.Langlands.Pack
