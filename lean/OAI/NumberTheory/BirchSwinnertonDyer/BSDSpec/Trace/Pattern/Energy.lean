module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Pattern
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Schreier

/-!
# Pattern counts from character estimates

Explicit discrete Parseval after principal coefficient removal.
Includes the quotient estimate: deterministic bound on subgroup size;
probabilistic simultaneous control of exception fraction in all cosets
by product moments (binomial tail argument).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open scoped Classical

section Quotient

variable {H : Type} [CommGroup H] [Fintype H]
  {r m : ℕ} {W : H → ℝ} {N τ : ℝ} {A : Finset H}

lemma card_generated (hm : 0 < m) (he : ∀ a : H, a^m = 1) (u : Fin r → H) :
    Nat.card (generated u) ≤ m^r := by
  have h := card_dvd_exponent_pow_rank' (generated u)
    (n := m) (fun g => Subtype.ext (he g.val))
  refine (Nat.le_of_dvd (pow_pos hm _) h).trans (Nat.pow_le_pow_right hm ?_)
  refine (Subgroup.rank_closure_finite_le_nat_card (Set.range u)).trans ?_
  simpa [Nat.card_eq_fintype_card] using Fintype.card_range_le u

private def spot (A : Finset H) (x : H) : ℝ := if x ∈ A then 1 else 0

/-- Averaging the pointwise exception bound over the coset. -/
private lemma coset_exceptions (hr : 0 < (r : ℝ)) (u : Fin r → H)
    (hu : ∀ x, ∑ i, spot A (x * u i) ≤ r * (τ/2)) (x : H) :
    ∑ j : generated u, spot A (x * j.val) ≤ Nat.card (generated u) * (τ/2) := by
  let J := generated u
  apply le_of_mul_le_mul_left _ hr
  calc
    _ = ∑ _i : Fin r, ∑ j : J, spot A (x * j.val) := by simp [J]
    _ = ∑ i, ∑ j : J, spot A (x * j.val * u i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let ui : J := ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩
      simp_rw [mul_assoc]
      exact (Equiv.sum_comp (Equiv.mulRight ui) (fun j => spot A (x * j.val))).symm
    _ ≤ ∑ _ : J, (r : ℝ) * (τ/2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun _ _ => hu _
    _ = _ := by simp [J, Nat.card_eq_fintype_card]; ring

private lemma quotient_ok (hr : 0 < (r : ℝ)) (hN : 0 < N) (ht : 0 < τ)
    (good : ∀ x ∉ A, Fits (τ/2) (N / Nat.card H) (W x))
    (u : Fin r → H) (hu : ∀ x, ∑ i, spot A (x * u i) ≤ r * (τ/2)) :
    QuotientOK W N τ A (generated u) := by
  let n := N / Nat.card H
  let Y x := if x ∈ A then (0:ℝ) else W x
  have hn : 0 < n := div_pos hN (Nat.cast_pos.mpr Nat.card_pos)
  have err (x) : |Y x - n| ≤ τ/2 * n + spot A x * n := by
    by_cases hx : x ∈ A
    · simpa [Y, spot, hx, abs_of_pos hn] using (show n ≤ τ/2 * n + n by nlinarith)
    · simpa [n, Fits, Y, spot, hx] using good x hx
  intro x
  let J := generated u
  unfold Fits
  rw [← div_mul_eq_mul_div]
  calc
    _ = |∑ j : J, (Y (x * j.val) - n)| := by
      simp [J, Y, n, Finset.sum_sub_distrib, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ j : J, (τ/2 * n + spot A (x * j.val) * n) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => err _)
    _ = Nat.card J * (τ/2 * n) + (∑ j : J, spot A (x * j.val)) * n := by
      simp [Finset.sum_add_distrib, ← Finset.sum_mul, Nat.card_eq_fintype_card]
    _ ≤ Nat.card J * (τ/2 * n) + (Nat.card J * (τ/2)) * n := by
      gcongr; exact coset_exceptions hr u hu x
    _ = τ * (n * Nat.card J) := by ring

/-- Score for exceptions among translated generators. The moment of
Z raised to the count of exceptions (counting multiplicity). -/
private lemma moment {Z : ℝ} (hZ : 0 < Z)
    (hA : A.card * Z ≤ Nat.card H) (x : H) :
    (∑ u : Fin r → H, Z ^ (∑ i, spot A (x * u i))) ≤ (2 * Nat.card H)^r := by
  have single : ∑ a : H, Z ^ spot A (x * a) ≤ 2 * Nat.card H := calc
    _ = ∑ a : H, Z ^ spot A a :=
      Equiv.sum_comp (Equiv.mulLeft x) (fun a => Z ^ spot A a)
    _ ≤ ∑ a : H, (1 + (if a ∈ A then Z else 0)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ A <;> simp [spot, ha]
    _ = Nat.card H + A.card * Z := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
      simp
    _ ≤ _ := by linarith
  simp_rw [Real.rpow_sum_of_pos hZ]
  rw [← Fintype.prod_sum (fun (_ : Fin r) a => Z ^ spot A (x * a))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr

variable {δ X : ℝ}

/-- Score threshold beats union bound. -/
private lemma threshold (hx : 1 < X) (hb : 2 ≤ X ^ (τ * δ / 16))
    (hr : 4 ≤ (r : ℝ) * τ * δ) :
    2^r * X ^ (3/2 : ℝ) ≤ (X ^ (7*δ/8)) ^ ((r : ℝ) * (τ/2)) := by
  have hx0 : 0 < X := by linarith
  calc
    _ ≤ (X ^ (τ * δ / 16))^r * X ^ (3/2 : ℝ) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
        ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)

lemma quotient_tail
    (hN : 0 < N) (ht : 0 < τ) (hd : 0 < δ) (hx : 1 < X)
    (hm : 0 < m) (he : ∀ a : H, a^m = 1)
    (hb : 2 ≤ X ^ (τ * δ / 16)) (hH : (Nat.card H : ℝ) ≤ X)
    (good : ∀ x ∉ A, Fits (τ/2) (N / Nat.card H) (W x))
    (hA : A.card * X ^ (7*δ/8) ≤ Nat.card H)
    (r : ℕ) (hr : 4 ≤ (r : ℝ) * τ * δ) :
    ({u : Fin r → H |
        ¬ (Nat.card (generated u) ≤ m^r ∧ QuotientOK W N τ A (generated u))}.ncard : ℝ)
        ≤ X ^ (-(1/2) : ℝ) * (Nat.card H : ℝ)^r := by
  have hr' : 0 < (r : ℝ) := by
    by_contra! hn; linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn ht.le) hd.le]
  have hx0 : 0 < X := by linarith
  let Z := X ^ (7*δ/8)
  have hZ : 1 ≤ Z := Real.one_le_rpow hx.le (by positivity)
  have hZ0 : 0 < Z := by linarith
  let T (u : Fin r → H) x := Z ^ (∑ i, spot A (x * u i))
  let B := {u : Fin r → H |
      ¬ (Nat.card (generated u) ≤ m^r ∧ QuotientOK W N τ A (generated u))}
  apply le_of_mul_le_mul_right _ (show 0 < 2^r * X ^ (3/2 : ℝ) by positivity)
  calc
    (B.ncard : ℝ) * _ =
        ∑ _ ∈ B.toFinite.toFinset, 2^r * X ^ (3/2 : ℝ) := by
      rw [B.ncard_eq_toFinset_card, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ B.toFinite.toFinset, ∑ x, T u x := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu : u ∈ B := (Set.Finite.mem_toFinset _).mp hu
      have hn : ¬ ∀ x, ∑ i, spot A (x * u i) ≤ r * (τ/2) :=
        fun h => hu ⟨card_generated hm he _, quotient_ok hr' hN ht good u h⟩
      push Not at hn
      obtain ⟨x, hx'⟩ := hn
      refine (threshold hx hb hr).trans ?_
      apply le_trans (b := T u x)
      · exact Real.rpow_le_rpow_of_exponent_le hZ hx'.le
      · apply Finset.single_le_sum (fun _ _ => by unfold T; positivity) (Finset.mem_univ x)
    _ ≤ ∑ u, ∑ x, T u x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; unfold T; positivity)
    _ ≤ ∑ _x : H, (2 * (Nat.card H : ℝ))^r := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun x _ => moment hZ0 hA x
    _ ≤ X * (2 * (Nat.card H : ℝ))^r := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      gcongr
    _ = _ := by
      have e : X ^ (-(1/2) : ℝ) * X ^ (3/2 : ℝ) = X := by
        rw [← Real.rpow_add hx0]; norm_num
      nth_rw 1 [← e]; ring

/--
Exception and quotient estimates from the fluctuation energy. Here T is
normalized so that the exceptional set consists of those patterns with
T > 1.
-/
lemma estimates_of_energy
    (hN : 0 < N) (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < δ) (hx : 1 < X)
    (hm : 0 < m) (he : ∀ a : H, a^m = 1)
    (hb : 2 ≤ X ^ (τ * δ / 16)) (hH : (Nat.card H : ℝ) ≤ X ^ (1-δ))
    (T : H → ℝ)
    (energy : ∑ a, 2 * (T a)^2 ≤ (Nat.card H : ℝ)^2 * X ^ (-1+δ/8))
    (pointwise : ∀ a, Fits (τ/4 * (1 + T a)) (N / Nat.card H) (W a)) :
    Estimates W N X m δ τ := by
  obtain ⟨ht, ht'⟩ := ht
  have hx0 : 0 < X := by linarith
  let d : ℝ := Nat.card H
  let n := N / d
  have hd' : 0 < d := Nat.cast_pos.mpr Nat.card_pos
  have hn : 0 < n := div_pos hN hd'
  let A := Finset.univ.filter fun a => 1 < T a
  have large {a} (ha : a ∈ A) : 1 < T a := (Finset.mem_filter.mp ha).2
  have good : ∀ a ∉ A, Fits (τ/2) n (W a) := by
    intro a ha
    have sm : T a ≤ 1 := by simpa [A] using ha
    exact le_trans (pointwise a) (mul_le_mul_of_nonneg_right (by nlinarith) hn.le)
  have card : (A.card : ℝ) ≤ ∑ a ∈ A, 2 * (T a)^2 := by
    simpa using Finset.sum_le_sum (s := A) (f := fun _ => (1:ℝ))
      (g := fun a => 2 * (T a)^2) (fun a ha => by nlinarith [large ha])
  have sumT : ∑ a ∈ A, 2 * (T a)^2 ≤ d^2 * X ^ (-1+δ/8) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) (by intros; positivity)) energy
  have e1 : ∑ a ∈ A, 2 * (T a)^2 ≤ X ^ (-(7*δ/8)) * d := calc
    _ ≤ d^2 * X ^ (-1+δ/8) := sumT
    _ ≤ d * (X ^ (1-δ)) * X ^ (-1+δ/8) := by rw [sq]; gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
  have e2 : ∑ a ∈ A, 2 * (T a)^2 ≤ X ^ (-δ/2) * d :=
    e1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) hd'.le)
  refine ⟨A, card.trans e2, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ a ∈ A, 2 * (T a)^2 * n := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h : W a - n ≤ τ/4 * (1 + T a) * n :=
          le_trans (le_abs_self _) (pointwise a)
        have h' : τ/4 * (1 + T a) ≤ 2 * (T a)^2 - 1 := by
          nlinarith [large ha]
        linarith [mul_le_mul_of_nonneg_right h' hn.le]
      _ ≤ X ^ (-δ/2) * d * n := by rw [← Finset.sum_mul]; gcongr
      _ = _ := by unfold n; field_simp
  · intro small
    have h : (A.card : ℝ) < 1 := calc
      _ ≤ d^2 * X ^ (-1+δ/8) := card.trans sumT
      _ ≤ (X ^ (1/2 - δ))^2 * X ^ (-1+δ/8) := by gcongr
      _ < X ^ (0:ℝ) := by
        rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
      _ = 1 := Real.rpow_zero _
    have h' : A.card < 1 := by exact_mod_cast h
    exact Finset.card_eq_zero.mp (by omega)
  · exact fun a ha => le_trans (good a ha)
      (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  · apply quotient_tail hN ht hd hx hm he hb _ good
    · have c := card.trans e1
      rw [Real.rpow_neg hx0.le, inv_mul_eq_div] at c
      exact (le_div_iff₀ (by positivity)).mp c
    · refine hH.trans (le_trans
        (Real.rpow_le_rpow_of_exponent_le hx.le (show 1-δ ≤ 1 by linarith)) ?_)
      simp

end Quotient

open scoped ComplexConjugate
open Additive

variable {H : Type} [CommGroup H] [Fintype H]

abbrev PatternChar (H : Type) [CommGroup H] := AddChar (Additive H) ℂ

section Fourier

variable (S : H → ℂ) (M : ℂ)

def coeff (θ : PatternChar H) : ℂ :=
  (∑ a, θ (ofMul a) * S a) - if θ = 0 then M else 0

def fluct (a : H) : ℂ := Nat.card H * S a - M

lemma fluct_eq (a : H) :
    fluct S M a = ∑ θ, coeff S M θ * conj (θ (ofMul a)) := by
  have atom (b : H) :
      (∑ θ : PatternChar H, θ (ofMul b) * S b * conj (θ (ofMul a)))
        = if b = a then Nat.card H * S a else 0 := by
    calc
      _ = (∑ θ : AddChar (Additive H) ℂ, θ (ofMul b - ofMul a)) * S b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        ring
      _ = _ := by
        rw [AddChar.sum_apply_eq_ite]
        by_cases h : b = a <;> simp [sub_eq_zero, h]
  unfold coeff fluct
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [atom]
  simp

lemma fluct_coeff (θ : PatternChar H) :
    (∑ a, θ (ofMul a) * fluct S M a) = Nat.card H * coeff S M θ := by
  have orth : (∑ a, θ (ofMul a)) = if θ = 0 then (Nat.card H : ℂ) else 0 := by
    rw [ofMul.sum_comp]
    simpa using AddChar.sum_eq_ite θ
  unfold coeff fluct
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, orth, Finset.mul_sum]
  simp [mul_left_comm]

lemma fluct_parseval :
    (∑ a, ‖fluct S M a‖^2) = Nat.card H * ∑ θ, ‖coeff S M θ‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  calc
    _ = ∑ a, ∑ θ, coeff S M θ * conj (θ (ofMul a) * fluct S M a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [map_mul, ← mul_assoc]
      rw [← Finset.sum_mul, ← fluct_eq]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.mul_sum, ← map_sum, fluct_coeff, map_mul, map_natCast]
      ring

lemma fluct_energy {E : ℝ} (h : ∀ θ, ‖coeff S M θ‖ ≤ E) :
    ∑ a, ‖fluct S M a‖^2 ≤ (Nat.card H : ℝ)^2 * E^2 := calc
  _ = _ := fluct_parseval S M
  _ ≤ Nat.card H * ∑ _θ : PatternChar H, E^2 := by gcongr; exact h _
  _ = _ := by simp [PatternChar]; ring

end Fourier

section Sandwich

variable {M κ τ : ℝ}

private def noise (U L : H → ℂ) (u l : ℂ) (κ : ℝ) (a : H) : ℝ :=
  max ‖fluct U u a‖ ‖fluct L l a‖ / κ

private lemma noise_energy
    {X δ : ℝ} (hx : 1 < X) (hk : 0 < κ)
    (hX : 4 / κ^2 ≤ X ^ (δ/16))
    {U L : H → ℂ} {u l : ℂ}
    (hU : ∀ θ, ‖coeff U u θ‖ ≤ X ^ (-1/2 + δ/32))
    (hL : ∀ θ, ‖coeff L l θ‖ ≤ X ^ (-1/2 + δ/32)) :
    ∑ a, 2 * (noise U L u l κ a)^2 ≤ (Nat.card H : ℝ)^2 * X ^ (-1 + δ/8) := by
  let E := X ^ (-1/2 + δ/32)
  have hx0 : 0 < X := by linarith
  calc
    _ ≤ ∑ a, (2 / κ^2) * (‖fluct U u a‖^2 + ‖fluct L l a‖^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [noise, div_pow, mul_div_assoc', ← div_mul_eq_mul_div]
      gcongr
      rcases le_total ‖fluct U u a‖ ‖fluct L l a‖ with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    _ ≤ (2 / κ^2) * ((Nat.card H : ℝ)^2 * E^2 + (Nat.card H : ℝ)^2 * E^2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      gcongr
      · exact fluct_energy _ _ hU
      · exact fluct_energy _ _ hL
    _ = (4 / κ^2) * ((Nat.card H : ℝ)^2 * E^2) := by ring
    _ ≤ X ^ (δ/16) * ((Nat.card H : ℝ)^2 * E^2) := by gcongr
    _ = _ := by
      unfold E
      rw [mul_left_comm, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]; ring_nf

private lemma pointwise_fits
    {r N : ℝ} (hr : 0 < r) (hN : r * N = M) (hk : 0 < κ) (hk' : κ = τ/4 * M)
    (U L : H → ℂ) (u l : ℂ)
    (mu : u.re ≤ M + κ) (ml : M - κ ≤ l.re)
    (a : H) {W : ℝ} (hu : r * W ≤ (U a).re) (hl : (L a).re ≤ r * W) :
    Fits (τ/4 * (1 + noise U L u l κ a)) (N / Nat.card H) W := by
  let T := noise U L u l κ a
  let d : ℝ := Nat.card H
  let B := max ‖fluct U u a‖ ‖fluct L l a‖
  have hd : 0 < d := Nat.cast_pos.mpr Nat.card_pos
  have h1 : d * (U a).re - u.re ≤ B := by
    have h := Complex.re_le_norm (fluct U u a)
    apply le_trans _ (le_max_left _ _)
    simpa [fluct, d] using h
  have h2 : -(d * (L a).re - l.re) ≤ B := by
    have h := Complex.re_le_norm (-fluct L l a)
    apply le_trans _ (le_max_right _ _)
    rw [norm_neg] at h
    simpa [fluct, d] using h
  have main : |d * (r * W) - M| ≤ κ + B := by
    have gu := mul_le_mul_of_nonneg_left hu hd.le
    have gl := mul_le_mul_of_nonneg_left hl hd.le
    exact abs_le.mpr ⟨by linarith only [ml,h2,gl], by linarith only [mu,h1,gu]⟩
  apply le_of_mul_le_mul_left _ (mul_pos hr hd)
  calc
    r * d * |W - N / d| = |d * (r * W) - M| := by
      rw [← abs_of_pos (mul_pos hr hd), ← abs_mul, ← hN]
      congr 1
      field_simp
    _ ≤ κ + B := main
    _ = κ * (1 + T) := by change _ = κ * (1 + B / κ); field_simp
    _ = r * d * (τ/4 * (1 + T) * (N / d)) := by
      rw [hk', ← hN]
      field_simp

lemma estimates_of_sandwich
    {X δ : ℝ} (hx : 1 < X) (hd : 0 < δ) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (hM : 0 < M) (hk : κ = τ/4 * M)
    (hb : 2 ≤ X ^ (τ * δ / 16)) (hX : 4 / κ^2 ≤ X ^ (δ/16))
    {m : ℕ} (hm : 0 < m) (he : ∀ a : H, a^m = 1)
    (hH : (Nat.card H : ℝ) ≤ X ^ (1-δ))
    {W : H → ℝ} (U L : H → ℂ) (u l : ℂ)
    (mu : u.re ≤ M + κ) (ml : M - κ ≤ l.re)
    (hU : ∀ θ, ‖coeff U u θ‖ ≤ X ^ (-1/2 + δ/32))
    (hL : ∀ θ, ‖coeff L l θ‖ ≤ X ^ (-1/2 + δ/32))
    (hu : ∀ a, (Real.log X / X) * W a ≤ (U a).re)
    (hl : ∀ a, (L a).re ≤ (Real.log X / X) * W a) :
    Estimates W (M * X / Real.log X) X m δ τ := by
  have hk0 : 0 < κ := hk ▸ mul_pos (by linarith [ht.1]) hM
  have hx0 : 0 < X := by linarith
  have hlog := Real.log_pos hx
  exact estimates_of_energy (by positivity) ht hd hx hm he hb hH _
    (noise_energy hx hk0 hX hU hL)
    (fun a => pointwise_fits (div_pos hlog hx0) (by field_simp)
      hk0 hk U L u l mu ml a (hu a) (hl a))

end Sandwich

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
