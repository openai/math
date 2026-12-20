module

public import OAI.NumberTheory.BSD.C04.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

/-- Slack part. -/
def coneSlack (B : Box) (D S : ℝ) : ℝ :=
  ((B.band.lower * B.h / B.band.ell) + D) * (1 + Real.log (S / D))

variable {ι : Type*} [Fintype ι]

/-- Tested fee budget before the uniform-system constant. -/
def coneFee (B : Box) (a c : ι → ℝ) (D F : ℝ) : ℝ :=
  (∏ i, (1 + 2 * c i / (B.band.lower * a i))) *
  (F + coneSlack B D (∑ i, (B.band.lower * a i + c i)))

/-- Equal-width case. -/
def powerFee (B : Box) (n : ℕ) (a c D F : ℝ) : ℝ :=
  (1 + 2 * c / (B.band.lower * a)) ^ n *
  (F + coneSlack B D ((n:ℝ) * (B.band.lower * a + c)))

/-- One pair, no spectator test. -/
def singleFee (B : Box) (a c D : ℝ) : ℝ :=
  (1 + 2 * c / (B.band.lower * a)) *
  (c + coneSlack B D (B.band.lower * a + c))

theorem coneFee_const (B : Box) (a c D F : ℝ) :
    coneFee B (fun _ : ι => a) (fun _ : ι => c) D F =
      powerFee B (Fintype.card ι) a c D F := by
  simp [coneFee, powerFee, nsmul_eq_mul, mul_add]

theorem powerFee_one (B : Box) (a c D : ℝ) :
    powerFee B 1 a c D c = singleFee B a c D := by
  simp [powerFee, singleFee]

variable {B : Box} {D S F : ℝ}

theorem coneSlack_pos (B : Box) (hD : 0 < D) (hS : D ≤ S) :
    0 < coneSlack B D S := by
  have h : 0 ≤ Real.log (S / D) := Real.log_nonneg ((one_le_div hD).mpr hS)
  exact mul_pos (add_pos (div_pos (mul_pos B.band.lower_pos B.pos) B.band.ell_pos) hD)
    (add_pos_of_pos_of_nonneg zero_lt_one h)

theorem coneFee_pos {a c : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (hD : 0 < D)
    (hs : D ≤ ∑ i, (B.band.lower * a i + c i)) (hF : 0 ≤ F) :
    0 < coneFee B a c D F :=
  mul_pos (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg (by norm_num) (hc i))
      (mul_nonneg B.band.lower_pos.le (ha i))))
    (add_pos_of_nonneg_of_pos hF (coneSlack_pos B hD hs))

theorem powerFee_pos {a c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 < D)
    (hs : D ≤ (n:ℝ) * (B.band.lower * a + c)) (hF : 0 ≤ F) :
    0 < powerFee B n a c D F :=
  mul_pos (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg (by norm_num) hc)
      (mul_nonneg B.band.lower_pos.le ha))) _)
    (add_pos_of_nonneg_of_pos hF (coneSlack_pos B hD hs))

theorem singleFee_pos {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hD : 0 < D)
    (hs : D ≤ B.band.lower * a + c) :
    0 < singleFee B a c D := by
  rw [← powerFee_one]
  exact powerFee_pos ha hc hD (by simpa) hc

variable {B' : Box} {k : ℝ}

theorem coneSlack_scale (hk : k ≠ 0) (hb : B'.band = B.band) (hh : B'.h = k * B.h)
    (D S : ℝ) :
    coneSlack B' (k * D) (k * S) = k * coneSlack B D S := by
  rw [coneSlack, coneSlack, hb, hh, mul_div_mul_left _ _ hk]
  ring

theorem singleFee_scale (hk : k ≠ 0) (hb : B'.band = B.band) (hh : B'.h = k * B.h)
    (a c D : ℝ) :
    singleFee B' (k * a) (k * c) (k * D) = k * singleFee B a c D := by
  rw [singleFee, singleFee, hb, mul_left_comm _ k c, mul_left_comm _ k a,
    mul_div_mul_left _ _ hk, ← mul_add, coneSlack_scale hk hb hh]
  ring

end OAI.NumberTheory.BSD.C07
