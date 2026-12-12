module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Sector
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

/-- Inverse of the fixed split prime. -/
def ρ : ℝ := 1 / p.q

/-- Lower end of the clock interval. -/
def L : ℝ := 1 - ρ p

/-- Upper end of the clock interval. -/
def H : ℝ := 1 + 3 * ρ p

/-- Grid resolution and one-step slack. -/
def δ : ℝ := p.a / 100

/-- Convenient linear estimates for `linarith`. -/
lemma rates :
    0 < ρ p ∧ ρ p ≤ 1 / 1000 ∧
      0 < p.a ∧ p.a ≤ ρ p ∧ p.a ≤ p.b ∧
      L p = 1 - ρ p ∧ H p = 1 + 3 * ρ p ∧ δ p = p.a / 100 := by
  have hρ : 0 < ρ p ∧ ρ p ≤ 1 / 1000 := by
    scl -generic unfold [ρ] only [p.q_lower]
  refine ⟨hρ.1, hρ.2, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    scl -generic unfold [Params.a, Params.b, ρ, Params.k] only [p.lower]

lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by scl -generic only [p.q_lower]
  have hk : 0 < (p.k : ℝ) := by scl -generic unfold [Params.k] only [p.lower]
  unfold Params.a ρ
  field_simp
  ring

lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates p).1]

lemma M_large : 1000 ≤ p.M := by scl -generic only [p.q_lower, p.M_lower]

/-- Sector geometry for a packet (fields of `Pitch` relevant to the angular estimates). -/
structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw

namespace Frame

variable {p} (c : Frame p)

/-- Slope gap between sectors for the bit and for the anchor. -/
def gap : ℝ := c.Iy.lo - c.Ix.hi

lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg

/-- The other coordinate vector defining the clock `s / ℓ`. -/
def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)

/-- Normal representing the lag functional. -/
def normalLag (t : ℝ) : Plane := axis - t • c.normal

/-- Coordinate adapted to the slope gap. -/
def ell (P : Plane) : ℝ := ⟪c.normal, P⟫

/-- Linear functional comparing angular time to `t`. -/
def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P

lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]

lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he

lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf

lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring

lemma lag_inner (t : ℝ) (P : Plane) : ⟪c.normalLag t, P⟫ = c.lag t P := by
  rw [normalLag, inner_sub_left, real_inner_smul_left, axis_inner]
  rfl

lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..

lemma lag_add (t : ℝ) (P Q : Plane) : c.lag t (P + Q) = c.lag t P + c.lag t Q := by
  simp only [← lag_inner, inner_add_right]

lemma lag_sep (t t' : ℝ) (P : Plane) :
    c.lag t P = c.lag t' P + (t' - t) * c.ell P := by
  unfold lag
  ring

lemma abs_ell_le (P : Plane) : |c.ell P| ≤ p.M ^ 3 * ‖P‖ := by
  have ha : |c.Ix.hi| ≤ p.M :=
    abs_le.mpr ⟨c.triple.Mx.1.trans c.Ix.sep.le, c.triple.Mx.2⟩
  have hg : 1 / p.M ≤ c.gap := c.triple.mg
  have hx (i : Fin 2) : |P i| ≤ ‖P‖ := PiLp.norm_apply_le P i
  rw [c.ell_eq]
  scl -generic +abs only [M_large p, ha, hg, hx 0, hx 1]

lemma abs_lag_le {t : ℝ} (ht : |t| ≤ 2) (P : Plane) :
    |c.lag t P| ≤ p.M ^ 4 * ‖P‖ := by
  have hx : |P 0| ≤ ‖P‖ := PiLp.norm_apply_le P 0
  scl -generic +abs unfold [lag] only [ht, hx, c.abs_ell_le P, M_large p]

/-! ## Slope geometry -/

/-- Second-to-first coordinate ratio (`ell/s`) as a function of slope. -/
def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap

lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)

lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp

lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le

lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]

lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht

lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le

/-- Lower endpoint of times in the output sector. -/
def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹

/-- Upper endpoint of times in the output sector. -/
def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹

private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1

private lemma ratio_hi : c.ratio c.Iw.hi ≤ 1 - ρ p / 2 :=
  (c.ratio_output ⟨c.Iw.sep.le, le_rfl⟩).2

private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates p, c.ratio_lo]

private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)

lemma output_times :
    1 + ρ p / 2 ≤ c.openTime ∧ c.openTime < c.closeTime ∧
      c.closeTime ≤ 1 + 2.5 * ρ p := by
  rcases rates p with ⟨hr, hr', _⟩
  refine ⟨?_, (inv_lt_inv₀ c.pos_hi c.pos_lo).mpr (c.strictMono_ratio c.Iw.sep), ?_⟩
  · rw [openTime, ← one_div]
    apply (le_div_iff₀ c.pos_hi).mpr
    refine (mul_le_mul_of_nonneg_left c.ratio_hi (by positivity)).trans ?_
    nlinarith
  · rw [closeTime, ← one_div]
    apply (div_le_iff₀ c.pos_lo).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c.ratio_lo (by positivity))
    nlinarith

lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)

/-- In the bit sector the Euclidean size is controlled by the horizontal coordinate. -/
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
