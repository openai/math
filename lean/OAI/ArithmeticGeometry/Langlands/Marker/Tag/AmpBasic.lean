module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.Amp
public import OAI.NumberTheory.Langlands.EN.ThermoMetric
public import OAI.NumberTheory.Langlands.EN.Physical
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Geometry of tag amplitudes
-/

/-!
## Basic geometry
-/

open OAI.NumberTheory.Langlands

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open Lab EN

variable (G : Geo finiteKit) (R : Type) [Finite R]

section
variable [Nonempty R] (M : ℕ)

lemma denominator_nonneg : 0 ≤ denominator G R M :=
  Real.sqrt_nonneg _

lemma denominator_sq :
    denominator G R M ^ 2 = M * (2 * rate G (.ofFinite R)) := by
  rw [denominator, Real.sq_sqrt (mul_nonneg (by norm_num) (rate_nonneg ..))]
  have h := rate_parts G (Parts.fpi (fun _ : Fin M => .ofFinite R))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (congrArg (2 * ·) h).trans (mul_left_comm ..)

end

variable {R} [AddCommGroup R] {ι : Type} [Finite ι] (M : ℕ) {a b : ℝ}
variable (u v : Tag ι R)

lemma amp_zero : u.amp G M 0 = 0 := by
  rw [amp, zero_div, thermo_zero]

lemma amp_tensPi (ha : 0 ≤ a) :
    u.amp G M a =
      tensPi (.fpi (fun _ : Fin M => .ofFinite (ι → R)))
        (fun _ => u.temp G (a / denominator G R M)) :=
  thermo_pi G _ _ (div_nonneg ha (denominator_nonneg ..))

lemma dist_amp (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (u.amp G M a) (u.amp G M b) = |a - b| * dist (u.amp G M 1) 0 := by
  simp only [amp, div_eq_mul_inv, one_mul]
  exact dist_thermo_scale G _ _ ha hb (inv_nonneg.mpr (denominator_nonneg ..))

lemma dist_amp_zero (ha : 0 ≤ a) :
    dist (u.amp G M a) 0 = a * dist (u.amp G M 1) 0 := by
  simpa only [amp_zero, sub_zero, abs_of_nonneg ha] using u.dist_amp G M ha le_rfl

lemma interp_amp (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    interp (u.amp G M a) (u.amp G M b) r = u.amp G M ((1-r)*a + r*b) := by
  have h := denominator_nonneg G R M
  rw [amp, amp, amp, interp_thermo G _ _ (div_nonneg ha h) (div_nonneg hb h) hr hr',
    add_div, mul_div_assoc, mul_div_assoc r]

lemma dilate_amp [IsCone G] (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dilate r (u.amp G M a) = u.amp G M (r*a) := by
  rw [amp, amp, dilate_thermo G _ _ _ hr, mul_div_assoc]

lemma pairing_amp_temp (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (u.amp G M a) (v.amp G M b) =
      M * pairing (u.temp G (a / denominator G R M)) (v.temp G (b / denominator G R M)) := by
  rw [amp_tensPi _ _ _ ha, amp_tensPi _ _ _ hb, pairing_tensPi]
  simp

lemma lon_amp (ha : 0 ≤ a) :
    lon (u.amp G M a) = M * (a / denominator G R M *
      (rate G (.ofFinite ((ι → R) ⧸ u.T)) - rate G (.ofFinite u.S))) := by
  rw [amp_tensPi _ _ _ ha, lon_tensPi]
  simp [temp, lon_thermo]

variable {u v}

lemma pairing_amp (hu : u.Valid) (hv : v.Valid) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (u.amp G M a) (v.amp G M b) =
      a * b * pairing (u.amp G M 1) (v.amp G M 1) := by
  have h := denominator_nonneg G R M
  rw [pairing_amp_temp G M _ _ ha hb, pairing_amp_temp G M _ _ zero_le_one zero_le_one]
  unfold temp
  rw [pairing_thermo G hu hv (div_nonneg ha h) (div_nonneg hb h),
    pairing_thermo G hu hv (div_nonneg zero_le_one h) (div_nonneg zero_le_one h)]
  ring

lemma Cross.pairing_amp_nonneg (hc : u.Cross v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ pairing (u.amp G M a) (v.amp G M b) := by
  have h := denominator_nonneg G R M
  rw [pairing_amp_temp G M _ _ ha hb]
  exact mul_nonneg (Nat.cast_nonneg _) (pairing_thermo_nonneg G hc.1 hc.2
    (div_nonneg ha h) (div_nonneg hb h))

lemma Cross.amp_nonneg (hc : u.Cross v) :
    0 ≤ pairing (u.amp G M 1) (v.amp G M 1) :=
  hc.pairing_amp_nonneg G M zero_le_one zero_le_one

lemma Covers.pairing_amp_eq (hc : u.Covers v) (hu : u.Valid) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairing (u.amp G M a) (v.amp G M b) = pairing (v.amp G M a) (v.amp G M b) := by
  have h := denominator_nonneg G R M
  rw [pairing_amp_temp G M _ _ ha hb, pairing_amp_temp G M _ _ ha hb]
  exact congrArg _ (pairing_thermo_cover G hu hc.1 hc.2 (div_nonneg ha h) (div_nonneg hb h))

lemma Covers.amp_eq (hc : u.Covers v) (hu : u.Valid) :
    pairing (u.amp G M 1) (v.amp G M 1) = dist (v.amp G M 1) 0 ^ 2 := by
  rw [hc.pairing_amp_eq G M hu zero_le_one zero_le_one, pairing_self]

lemma dist_amp_sq (hu : u.Valid) :
    dist (u.amp G M 1) 0 ^ 2 =
      (M * (rate G (.ofFinite u.S) + rate G (.ofFinite ((ι → R) ⧸ u.T)))) /
        denominator G R M ^ 2 := by
  have h := div_nonneg zero_le_one (denominator_nonneg G R M)
  rw [← pairing_self, pairing_amp_temp G M _ _ zero_le_one zero_le_one, temp,
    pairing_thermo_same G hu h h]
  ring

end OAI.ArithmeticGeometry.Langlands.Marker.Tag

end

/-!
## Unit tags have unit speed; small tags have bounded squared speed
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open Lab EN

variable {G : Geo finiteKit} {w : ℝ} {M : ℕ}

lemma denominator_pos (R : Type) [Finite R] [Nontrivial R]
    (hg : HasRate G w) (hw : 0 < w) (hM : 0 < M) : 0 < denominator G R M := by
  have hc : 1 < Nat.card R := Finite.one_lt_card
  rw [← sq_lt_sq₀ le_rfl (denominator_nonneg ..), zero_pow (by decide), denominator_sq, hg]
  exact mul_pos (by positivity) (mul_pos (by norm_num)
    (mul_pos hw (Real.log_pos (by exact_mod_cast hc))))

private lemma rate_congr {A B : Type} [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (h : Nat.card A = Nat.card B) :
    rate G (.ofFinite A) = rate G (.ofFinite B) := by
  obtain ⟨e⟩ := Finite.card_eq.mp h
  exact rate_gate G ⟨e, trivial⟩

variable {R : Type} [AddCommGroup R] [Finite R] {ι : Type} [Finite ι] {u : Tag ι R}

lemma Unit.dist_amp (hu : u.Unit) (h : 0 < denominator G R M) :
    dist (u.amp G M 1) 0 ^ 2 = 1 := by
  have hi : Nat.card ((ι → R) ⧸ u.T) = Nat.card R := hu.index
  rw [dist_amp_sq G M hu.valid, rate_congr hu.card, rate_congr hi,
    ← two_mul, ← denominator_sq, div_self (by positivity)]

lemma Unit.lon_amp (G : Geo finiteKit) (M : ℕ) (hu : u.Unit) {a : ℝ} (ha : 0 ≤ a) :
    lon (u.amp G M a) = 0 := by
  have hi : Nat.card ((ι → R) ⧸ u.T) = Nat.card R := hu.index
  rw [Tag.lon_amp G M _ ha, rate_congr hu.card, rate_congr hi, sub_self, mul_zero, mul_zero]

lemma Small.dist_amp_le {d : ℕ} (hs : u.Small d) (hu : u.Valid) (hg : HasRate G w) :
    dist (u.amp G M 1) 0 ^ 2 ≤ d := by
  have aux {A : Type} [Finite A] [Nonempty A] (h : Nat.card A ≤ Nat.card R ^ d) :
      rate G (.ofFinite A) ≤ d * rate G (.ofFinite R) := by
    rw [hg, hg, mul_left_comm, ← Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (by exact_mod_cast h)) hg.nonneg
  have hi : Nat.card ((ι → R) ⧸ u.T) ≤ Nat.card R ^ d := hs.2
  rw [dist_amp_sq G M hu]
  rcases (sq_nonneg (denominator G R M)).eq_or_lt with h|h
  · rw [← h, div_zero]; exact Nat.cast_nonneg _
  rw [div_le_iff₀ h]
  refine (mul_le_mul_of_nonneg_left (add_le_add (aux hs.1) (aux hi)) (Nat.cast_nonneg _)).trans ?_
  rw [denominator_sq]
  exact le_of_eq (by ring)

end OAI.ArithmeticGeometry.Langlands.Marker.Tag

end
