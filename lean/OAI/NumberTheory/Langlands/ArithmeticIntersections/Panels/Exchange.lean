module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.Band.Trades
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych.API

/-!
### Diptych cost comparison from Lyre estimate and integrated ridge

Part of a shortcut proof target for Paper 3 classical RH via Paper 1 KRIN.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels

open Real Set MeasureTheory Filter Topology
set_option autoImplicit false
open Measurements.Entropy Ridge

def credit (C : ℝ) := 400 * A 1 C
def cap (C : ℝ) := 2 * (20 * credit C + 5)

lemma credit_nonneg {C} (hC : 1 ≤ C) : 0 ≤ credit C :=
  mul_nonneg (by norm_num) (zero_le_one.trans (A_one le_rfl hC))

/-- Eligibility to get ridge bound at this order and side. -/
structure Eligible (s : ℝ) (m N : ℕ) : Prop where
  hs : 0 < s
  hm : 0 < m
  hN : 0 < N
  dvd : 2^m ∣ N
  tax : s * log 2 ≤ m
  bound (R : Room) : R.h = 2*R.l → ∀ z, |z| ≤ 3 →
    R.J m z 0.60 N s ≤ 400 * A R.d R.C * m

lemma eventually_eligible {s I : ℝ} (hs : 0 < s) (hI : 1 ≤ I) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 0 < N → 2^m ∣ N → log N ≤ I * m → Eligible s m N := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s * log 2)),
    eventually_integrated s hs hI] with m hm ht hb N hN dvd hw
  exact ⟨hs,hm,hN,dvd,ht,fun R ho _ hz => hb hN hw R ho hz⟩

section
variable {s C : ℝ} {m n N : ℕ} (hC : 1 ≤ C) (S : Model 1 C)

def band (h : Eligible s m N) {r : ℝ} (hr : 0 < r) : Band where
  R := ⟨1,C,le_rfl,hC,S,1,2,r/m,le_rfl,one_lt_two,div_pos hr (Nat.cast_pos.mpr h.hm)⟩
  m := m
  N := N
  s := s
  M := credit C
  hd := rfl
  hm := h.hm
  hN := h.hN
  hs := h.hs.le
  dvd := h.dvd
  tax := h.tax
  energy := h.bound _ (mul_one 2).symm

include hC in
lemma pair (hm : Eligible s m N) (hn : Eligible s n N) (X : ℝ) :
    ∃ (a : ℝ) (_ha : 0 < a) (Y Z : Report),
      S.pack 1 2 m (low a) a N Y ∧ S.pack 1 2 n (low (a / exp X)) (a / exp X) N Z ∧
      Fit (cap C) s m a (log N) Y.height Y.entropy ∧
      Fit (cap C) s n (a / exp X) (log N) Z.height Z.entropy := by
  let P := band hC S hm zero_lt_one
  let Q := band hC S hn (one_div_pos.mpr (exp_pos X))
  obtain ⟨t,ht,hP,hQ⟩ := P.cheap Q rfl
  have hf : P.R.freq P.m (u - t/2) = exp (u-t/2) := by
    have := hm.hm
    change m * (1 / (m:ℝ)) * _ = _
    field_simp
  have hg : Q.R.freq Q.m (u - t/2) = exp (u-t/2) / exp X := by
    have := hn.hm
    change n * ((1 / exp X) / n) * _ = _
    field_simp
  obtain ⟨Y,hY,cY⟩ := P.buy ht (credit_nonneg hC) hP hf
  obtain ⟨Z,hZ,cZ⟩ := Q.buy ht (credit_nonneg hC) hQ hg
  exact ⟨_,exp_pos _,Y,Z,hY,hZ,cY,cZ⟩

include hC in
lemma paid (hl : Diptych.Lyre S.pack)
    {X : ℝ} (hX : 2 ≤ X) {T : Finset Nat.Primes} {j : Nat.Primes → ℕ}
    (hm : Eligible (penalty X T j) m N) (hn : Eligible (penalty X T j) n N)
    {q : Nat.Primes} (hq : exp X * exp u ≤ q.val)
    (dq : q.val^m ∣ N) (d : ∀ p ∈ T, p.val^n ∣ N)
    (hmn : n ≤ m) (hc : b X * m ≤ 2 * n) :
    n * ((m:ℝ) - n) * fees X T j ≤ due X (cap C + 1) m n := by
  obtain ⟨a,ha,Y,Z,hY,hZ,cY,cZ⟩ := pair hC S hm hn X
  refine clears ha hX (by exact_mod_cast hmn) (by positivity) hc hm.tax cY cZ ?_
  have hp : 0 < a / exp X := by positivity
  refine hl _ _ _ _ m n N Y Z q T j (low_pos hp) (low_lt hp) ?_ (low_lt ha) (low_double hp)
    ?_ hn.hm hmn hm.hN dq d hY hZ
  · exact div_le_div_of_nonneg_left ha.le (exp_pos _) (exp_le_exp.mpr (by unfold u; linarith))
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hq (low_pos hp).le)
    rw [low]; field_simp

end

lemma receipts {C} (hC : 1 ≤ C) (S : Model 1 C) (hl : Diptych.Lyre S.pack) :
    Receipts (cap C + 1) := by
  intro X hX T j _
  obtain ⟨q,hq⟩ : ∃ q : Nat.Primes, exp X * exp u ≤ q.val := by
    obtain ⟨k,hk⟩ := exists_nat_gt (exp X * exp u)
    obtain ⟨q,ge,hp⟩ := Nat.exists_infinite_primes k
    exact ⟨⟨q,hp⟩, hk.le.trans (Nat.cast_le.mpr ge)⟩
  let k : ℕ := 2 * q.val * ∏ p ∈ T, p.val
  have hk : 0 < k := mul_pos (mul_pos (by decide) q.2.pos) (Finset.prod_pos fun p _ => p.2.pos)
  let I : ℝ := 1 + (2 / b X) * log k
  have hb := b_pos X
  have hw : 0 ≤ log k := log_nonneg (Nat.one_le_cast.mpr hk)
  have hI : 1 ≤ I := le_add_of_nonneg_right (by positivity)
  obtain ⟨n₀,he⟩ := eventually_atTop.1 (eventually_eligible (penalty_pos X T j) hI)
  filter_upwards [eventually_ge_atTop n₀] with n hn m hmn hc
  have d2 : 2 ^ m ∣ k ^ m := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bound : log ↑(k^m : ℕ) ≤ I * n := by
    rw [Nat.cast_pow, log_pow]
    apply (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 2 / b X * n by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]; exact hc) hw).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine paid hC S hl hX (N := k^m)
    (he _ (hn.trans hmn) _ (pow_pos hk _) d2 (bound.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hmn) (zero_le_one.trans hI))))
    (he _ hn _ (pow_pos hk _) (dvd_trans (pow_dvd_pow _ hmn) d2) bound)
    hq ?_ ?_ hmn hc
  · exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  · intro p hp
    have d : p.val ∣ k :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hp) _
    exact dvd_trans (pow_dvd_pow _ hmn) (pow_dvd_pow_of_dvd d _)

/-- Classical pulse kernel criterion, from the KRIN packet estimates
(the axioms in `Ridge.Model` plus Lyre). -/
lemma pulse_bound_of_lyre (h : Diptych.LyreExists) :
    ∃ C : ℝ, ∀ x, C ≤ (pulseK ∅ 1 1 (1/2) u x).re := by
  obtain ⟨C,hC,S,hl⟩ := h
  refine pulse_bound_of_comparison (comparison_of_receipts ?_ (receipts hC S hl))
  unfold cap
  have := credit_nonneg hC
  positivity

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels
