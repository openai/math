module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Tiny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-! Marker charge: a common large root bit plus secondary noise bits. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Real
open scoped RealInnerProductSpace

noncomputable section

variable {N I L : Type}

namespace Marker

private def tariff (r : Receiver I Unit) : Tariff Unit :=
  ⟨0, decide (0 ≤ r.point.im), ()⟩

private lemma tariff_valid {r : Receiver I Unit} (hr : r.Valid) (hv : r.point.re = 0) (i : I) :
    (tariff r).Valid r i := by
  refine ⟨by simp [tariff], fun _ => ?_⟩
  suffices (tariff r).leakSet r i = ∅ by simp [Tariff.leakage, this]
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro q ⟨h, w | h'⟩
  · have hq := (hr.g_nonneg q).trans h
    have : ⟪r.point, q⟫ = r.point.im * q.im := by
      change (q * starRingEnd ℂ r.point).re = _
      simp [hv, mul_comm]
    rw [Receiver.head, this] at hq
    unfold Tariff.wrong at w
    by_cases h : 0 ≤ r.point.im
    · simp [tariff, h] at w
      linarith [hr.h_neg i, mul_nonpos_of_nonneg_of_nonpos h w.le]
    · simp [tariff, h] at w
      linarith [hr.h_neg i, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) w.le]
  · simp at h'

variable (P : Nat.Primes)

private lemma norm_prime (p : Nat.Primes) :
    ‖(P.val : QpBar p)‖ = if p.val = P.val then (P.val : ℝ)⁻¹ else 1 := by
  have k := norm_algebraMap' (QpBar p) (P.val : ℚ_[p.val])
  rw [map_natCast] at k
  rw [k]
  split_ifs with h
  · rw [← h, Padic.norm_p]
  · exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.2 P.2).mpr h)

private lemma prime_ge : (1 : ℝ) ≤ P.val := by exact_mod_cast P.2.one_le

variable [DecidableEq I] (r : Receiver I Unit) (n : I → ℕ) (F : GField)

open Polynomial

private def Z (i : I) : ℝ := n i * log P.val

omit [DecidableEq I] in
private lemma exp_Z (i : I) : exp (Z P n i) = (P.val : ℝ) ^ (n i) := by
  rw [Z, exp_nat_mul, exp_log (one_pos.trans_le (prime_ge P))]

private def gauge : Gauge I F where
  P i := X * (X - C (if i = r.root then (P.val : F) ^ n i else 1))
  c i := if i = r.root then 0 else (P.val : F) ^ n i / (P.val : F) ^ n r.root

private lemma gauge_n (i) : (gauge P r n F).n i = 2 := by
  simp only [gauge, Gauge.n]
  rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]

private lemma int_prime : IsIntegral ℤ (P.val : F) := isIntegral_natCast _

private lemma gauge_valid {E : Finset Nat.Primes} (he : P ∈ E)
    (hh : ∀ i, i ≠ r.root → r.h i + Z P n r.root < r.h r.root) :
    (gauge P r n F).Valid r E (fun _ => 1) where
  monic _ := monic_X.mul (monic_X_sub_C _)
  integral i k := by
    cases k with
    | zero => simpa [gauge] using (isIntegral_zero (R := ℤ) (B := F))
    | succ k =>
      simp only [gauge, coeff_X_mul, coeff_sub, coeff_X, coeff_C]
      apply IsIntegral.sub
      · split <;> [exact isIntegral_one; exact isIntegral_zero]
      · split_ifs
        · exact (int_prime P F).pow _
        · exact isIntegral_one
        · exact isIntegral_zero
  degree i := by rw [gauge_n]; decide
  tilt i h := by
    have hi : i ≠ r.root := by rintro rfl; simp [gauge] at h
    refine lt_of_le_of_lt ?_ (hh _ hi)
    unfold Z
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg (prime_ge P)))
  small p hp σ i := by
    have h : p.val ≠ P.val := fun h =>
      (hp.resolve_right one_ne_zero) (by
        rwa [show p = P from Subtype.ext h])
    by_cases hi : i = r.root
    · simp [gauge, hi]
    · simp [gauge, hi, norm_prime, h]
  root_margin p _ _ σ i := by
    by_cases hi : i = r.root
    · simp [gauge, hi]
    apply lt_of_le_of_lt _ (exp_lt_exp.mpr (show Z P n r.root < _ by linarith [hh i hi]))
    simp [gauge, hi, norm_prime, exp_Z]
    split
    · simp only [div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (prime_ge P)))
    · simp only [div_one]; exact one_le_pow₀ (prime_ge P)

/-- Two-point disk estimate, at exponential scales. -/
private lemma disk_pair {x b : ℂ} {M D G : ℝ} (hG : 0 ≤ G) (hD : D ≤ M - G)
    (hb : ‖b‖ ≤ exp M) (c : Bool)
    (hx : ‖x - b * c.toNat‖ ≤ exp D * (1 + 2 * exp (-G))) :
    ‖x‖ * ‖x - b‖ ≤ exp (D + M + 200 * exp (-G)) := by
  have h2 : ‖x - b * c.toNat‖ ≤ exp M * (3 * exp (-G)) := by
    calc
      _ ≤ _ := hx
      _ ≤ exp (M - G) * 3 := by
        have : exp (-G) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        gcongr
        linarith
      _ = _ := by rw [sub_eq_add_neg, exp_add]; ring
  have k : ‖x - b * c.toNat‖ + ‖b‖ ≤ exp M * exp (3 * exp (-G)) := by
    nlinarith [add_one_le_exp (3 * exp (-G)), exp_pos M]

  calc
    _ ≤ ‖x - b * c.toNat‖ * (‖x - b * c.toNat‖ + ‖b‖) := by
      cases c
      · simpa using mul_le_mul_of_nonneg_left (norm_sub_le x b) (norm_nonneg x)
      · rw [mul_comm]
        simpa using mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x b) (norm_nonneg (x-b))
    _ ≤ (exp D * exp (2 * exp (-G))) * (exp M * exp (3 * exp (-G))) := by
      have : 1 + 2 * exp (-G) ≤ exp (2 * exp (-G)) := by rw [add_comm]; exact add_one_le_exp _
      exact mul_le_mul (hx.trans (by gcongr)) k (by positivity) (by positivity)
    _ ≤ _ := by rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]; linarith [exp_pos (-G)]

private def D (G : ℝ) (i : I) : ℝ :=
  if i = r.root then Z P n r.root / 2 else -G
private def H (G : ℝ) (i : I) : ℝ :=
  (if i = r.root then Z P n r.root / 4 else G / 2) + 100 * exp (-G)

private lemma disk {G : ℝ} (hG : 0 ≤ G) (h0 : 2 * G ≤ Z P n r.root / 2)
    (hn : ∀ i, i ≠ r.root → Z P n i + 2 * G ≤ Z P n r.root / 2)
    (σ : F →+* ℂ) (z : I → ℂ) (b : Bool) (e : I → Bool)
    (h : ∀ i, ‖z i - ((P.val : ℂ)^n i * b.toNat + (e i).toNat)‖ ≤ exp (D P r n G i))
    (i) :
    ‖((gauge P r n F).map σ).eval r.root i z‖ ≤
      exp (2 * (D P r n G i + H P r n G i)) := by
  let Z₀ := Z P n r.root
  let B : ℂ := (P.val : ℂ) ^ n r.root
  have hz : ‖z r.root - B * b.toNat‖ ≤ exp (Z₀/2) + 1 := by
    calc
      _ ≤ _ := norm_le_norm_sub_add _ ((e r.root).toNat : ℂ)
      _ ≤ _ := by
        rw [sub_sub]
        refine add_le_add ?_ ?_
        · simpa [D, Z₀, B] using h r.root
        · cases e r.root <;> simp
  change _ ≤ Z₀ / 2 at h0
  by_cases hi : i = r.root
  · subst i
    simp [Gauge.eval, gauge, D, H]
    apply (disk_pair (D := Z₀/2) (M := Z₀) hG (by linarith) _ b _).trans
    · unfold Z₀; exact le_of_eq (by congr 1; ring)
    · simp [Z₀, exp_Z]
    · apply hz.trans
      have h1 := one_le_exp_iff.mpr (show 0 ≤ Z₀ / 2 + -G by linarith)
      rw [exp_add] at h1
      linarith
  simp [Gauge.eval, gauge, hi, D, H]
  apply (disk_pair (D := -G) (M := 0) hG (by linarith) _ (e i) _).trans
  · exact le_of_eq (by congr 1; ring)
  · simp
  rw [one_mul]
  let c := (P.val : ℂ) ^ n i / B
  change ‖z i - c * _ - _‖ ≤ _
  have hc : c * B = (P.val : ℂ) ^ n i := div_mul_cancel₀ _
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr P.2.ne_zero))
  rw [show z i - c * z r.root - (e i).toNat =
      z i - ((P.val : ℂ) ^ n i * b.toNat + (e i).toNat) - c * (z r.root - B * b.toNat) by
    rw [← hc]
    ring]
  have nc : ‖c‖ = exp (Z P n i - Z₀) := by simp [c, B, Z₀, exp_sub, exp_Z]
  apply (norm_sub_le ..).trans
  rw [norm_mul, mul_add, mul_one]
  apply add_le_add
  · simpa [D, hi] using h i
  calc
    _ ≤ ‖c‖ * (exp (Z₀/2) + exp (Z₀/2)) := by
      refine mul_le_mul_of_nonneg_left (hz.trans ?_) (norm_nonneg _)
      gcongr
      exact one_le_exp_iff.mpr (by linarith)
    _ = 2 * exp (Z P n i - Z₀ + Z₀/2) := by rw [nc, exp_add]; ring
    _ ≤ 2 * exp (-G + -G) := by unfold Z₀; gcongr 2; linarith [hn i hi]
    _ = _ := by rw [exp_add]; ring

end Marker

variable [Nontrivial N] [VerticalSystem] {B : Samples N} (M : Market B) [M.Law]
variable [Finite I] [Finite L] [DecidableEq I]

/-- Sensor comparison for one receiver carrying a common bit and
noise bits. All profiles except root rise at speed `G`. -/
theorem Market.compare_marker_prime
    (a : Apt N) (P : Nat.Primes) {r : Receiver I Unit} {E : Finset Nat.Primes}
    (n : I → ℕ) (b : L → Bool) (e : I → L → Bool)
    {y : I → L → AlgClosure ℚ}
    (hy : ∀ i l, y i l = (P.val : AlgClosure ℚ) ^ n i * (b l).toNat + (e i l).toNat)
    (hr : r.Valid) (hv : r.point.re = 0)
    (he : P ∈ E)
    {G : ℝ} (hG : 0 ≤ G) :
    let Z := n r.root * log P.val
    (∀ i, i ≠ r.root → r.h i + Z < r.h r.root) →
    2 * G ≤ Z / 2 →
    (∀ i, i ≠ r.root → n i * log P.val + 2 * G ≤ Z / 2) →
    M.Compare E
      (fun δ => B.sensor a y r 1 (fun i => if i = r.root then 0 else δ * G))
      (B.sensor a y r 1 0)
      (∑ᶠ i, if i = r.root then
        r.exposure i * (Z/2) + r.aperture i * (Z/4 + 100 * exp (-G))
      else r.aperture i * (G/2 + 100 * exp (-G))) := by
  intro Z₀ hh h0 hn
  let F : GField := ⊥
  let y' : I → L → F := fun i l => (P.val : F) ^ n i * (b l).toNat + (e i l).toNat
  have yy : y = includeY F y' := by funext i l; simp [includeY, y', hy]
  rw [yy]
  have bit (c : Bool) : IsIntegral ℤ (c.toNat : F) := by
    cases c <;> simp [isIntegral_zero, isIntegral_one]
  have yi i l : IsIntegral ℤ (y' i l) :=
    (((Marker.int_prime P F).pow _).mul (bit _)).add (bit _)
  let d := fun i => if i = r.root then 0 else -G
  have zn : 0 ≤ Marker.Z P n r.root / 2 := (mul_nonneg (by norm_num) hG).trans h0
  have zp : 0 ≤ Marker.Z P n r.root := by linarith
  have hp i : 0 ≤ Marker.H P r n G i := by
    unfold Marker.H
    split <;> positivity
  have aux := M.compare_uniform F a (D := Marker.D P r n G) d yi hr zero_lt_one
    (γ := fun _ => 1) (by simp) (by simp)
    (Marker.gauge_valid P r n F he hh) (Marker.tariff_valid hr hv) hp (by
      intro σ l z hz i
      rw [Marker.gauge_n, Nat.cast_ofNat]
      exact Marker.disk P r n F hG h0 hn σ z (b l) (fun j => e j l)
        (by simpa [y', Tariff.factor, Marker.tariff] using hz) i)
  refine aux.mono (Filter.Eventually.of_forall fun δ => ?_) (fun _ _ => le_rfl) ?_
  · dsimp
    congr 1
    funext i
    by_cases hi : i = r.root <;> simp [d, hi]
  · apply le_of_eq
    apply finsum_congr
    intro i
    by_cases hi : i = r.root <;>
      simp [Tariff.charge, Marker.tariff, hi, Marker.D, Marker.H, d,
        posPart_eq_self.mpr zn]
    exact add_comm ..

theorem Market.compare_marker
    (a : Apt N) {r : Receiver I Unit} {E : Finset Nat.Primes}
    (n : I → ℕ) (b : L → Bool) (e : I → L → Bool)
    {y : I → L → AlgClosure ℚ}
    (hy : ∀ i l, y i l = 2 ^ n i * (b l).toNat + (e i l).toNat)
    (hr : r.Valid) (hv : r.point.re = 0)
    (he : ⟨2, Nat.prime_two⟩ ∈ E)
    {G : ℝ} (hG : 0 ≤ G) :
    let Z := n r.root * log 2
    (∀ i, i ≠ r.root → r.h i + Z < r.h r.root) →
    2 * G ≤ Z / 2 →
    (∀ i, i ≠ r.root → n i * log 2 + 2 * G ≤ Z / 2) →
    M.Compare E
      (fun δ => B.sensor a y r 1 (fun i => if i = r.root then 0 else δ * G))
      (B.sensor a y r 1 0)
      (∑ᶠ i, if i = r.root then
        r.exposure i * (Z/2) + r.aperture i * (Z/4 + 100 * exp (-G))
      else r.aperture i * (G/2 + 100 * exp (-G))) := by
  simpa using M.compare_marker_prime a ⟨2, Nat.prime_two⟩ n b e
    (by simpa using hy) hr hv he hG

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
