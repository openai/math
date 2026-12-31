module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Fiber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Kit.Pad

/-!
# Normalized stage rates
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} {w : Widths} (K : Kit A w)

def Widths.mult (w : Widths) (n : ℕ) : ℝ :=
  ∏ i ∈ display n, (w.refWidth i)⁻¹

theorem Widths.mult_pos (w : Widths) (n : ℕ) : 0 < w.mult n :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (w.pos _)

namespace Kit

def rate (n : ℕ) (s d : Cost P) (ε r : ℝ) : ℝ :=
  w.mult n * A.rateFn (K.tilt n s) (K.pad n d ε) r

variable {I : Band} {n : ℕ} {r : ℝ}

theorem continuousOn_rate (hi : I.Pos) (n : ℕ) (s d : Cost P) (ε : ℝ) :
    ContinuousOn (K.rate n s d ε) I.range :=
  continuousOn_const.mul (A.continuousOn_rateFn hi _ _)

theorem continuous_integral_rate (hi : I.Pos) (n : ℕ) (s d : Cost P) :
    Continuous (fun ε => I.integral (K.rate n s d ε)) := by
  unfold rate
  simp only [Band.integral_const_mul]
  exact continuous_const.mul (A.continuous_integral_rateFn hi _ _ _)

def width (s d : Cost P) (ε r : ℝ) (i : Axis) : ℝ :=
  A.breadth w s d i r + ε * (K.weight i * w.refWidth i)

theorem width_def (s d : Cost P) (ε r : ℝ) (i : Axes n) :
    A.lw i (r • K.tilt n s + K.pad n d ε) = K.width s d ε r (ax n i) := by
  simp only [tilt, pad, map_add, map_smul, smul_eq_mul, lw_H, Chart.lw_restrict, lw_D]
  rw [← add_assoc]
  rfl

def factor (s d : Cost P) (ε r : ℝ) (i : Axis) : ℝ :=
  (w.refWidth i)⁻¹ * (max (K.width s d ε r i) 0 * r⁻¹)

theorem rate_display (s d : Cost P) (ε r : ℝ) :
    K.rate n s d ε r = (∏ i ∈ display n, K.factor s d ε r i) * r⁻¹ := by
  rw [rate, Widths.mult, Chart.rateFn, Chart.fiber, Chart.localVol]
  simp only [factor, width_def, Finset.prod_mul_distrib, Finset.prod_const, card_display]
  simp only [display, Finset.prod_map]
  rw [pow_succ, mul_inv, inv_pow]
  simp only [mul_assoc]

theorem rate_nonneg (s d : Cost P) (ε : ℝ) (hr : 0 < r) : 0 ≤ K.rate n s d ε r := by
  have hr' := (inv_pos.mpr hr).le
  rw [rate_display]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (inv_pos.mpr (w.pos _)).le
    (mul_nonneg (le_max_right ..) hr')) hr'

theorem factor_zero (s d : Cost P) (hr : 0 < r) (i : Axis) :
    K.factor s d 0 r i = A.factor w i (s + r⁻¹ • d) := by
  have h : K.width s d 0 r i * r⁻¹ = A.wide w i (s + r⁻¹ • d) := by
    rw [width, zero_mul, add_zero, Chart.breadth, add_mul, mul_comm r, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one, Chart.wide, Chart.wide, map_add, map_smul, smul_eq_mul,
      add_assoc, mul_comm _ r⁻¹]
  rw [factor, max_mul_of_nonneg _ _ (inv_pos.mpr hr).le, zero_mul, h, mul_comm, Chart.factor,
    div_eq_mul_inv]

theorem rate_zero {s d : Cost P} (hs : Supported n s) (hd : Supported n d) (hr : 0 < r) :
    K.rate n s d 0 r = A.density w s d r := by
  simp only [rate_display, factor_zero K _ _ hr, Chart.density,
    A.vol_display w (hs.add (hd.smul _))]

theorem integral_zero {s d : Cost P} (hs : Supported n s) (hd : Supported n d) (hi : I.Pos) :
    I.integral (K.rate n s d 0) = I.integral (A.density w s d) :=
  Band.integral_congr fun _ hr => K.rate_zero hs hd (hi.pos hr)

end Kit

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
