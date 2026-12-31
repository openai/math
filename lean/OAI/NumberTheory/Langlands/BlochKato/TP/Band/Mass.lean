module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Band integrals and masses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band

def integral (I : Band) (f : ℝ → ℝ) : ℝ := ∫ r in I.lo..I.hi, f r

variable {I J : Band} {f g : ℝ → ℝ}

private theorem uIcc_eq (I : Band) : Set.uIcc I.lo I.hi = I.range :=
  Set.uIcc_of_le I.lo_le_hi

theorem intervalIntegrable (hf : ContinuousOn f I.range) :
    IntervalIntegrable f MeasureTheory.volume I.lo I.hi :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_eq])

theorem integral_congr (h : ∀ r ∈ I.range, f r = g r) : I.integral f = I.integral g :=
  intervalIntegral.integral_congr (by rw [uIcc_eq]; exact fun r => h r)

theorem integral_mono (hf : ContinuousOn f I.range) (hg : ContinuousOn g I.range)
    (h : ∀ r ∈ I.range, f r ≤ g r) : I.integral f ≤ I.integral g :=
  intervalIntegral.integral_mono_on I.lo_le_hi (intervalIntegrable hf) (intervalIntegrable hg) h

theorem integral_nonneg (hf : ∀ r ∈ I.range, 0 ≤ f r) : 0 ≤ I.integral f :=
  intervalIntegral.integral_nonneg I.lo_le_hi hf

theorem integral_const (I : Band) (c : ℝ) : I.integral (fun _ => c) = (I.hi - I.lo) * c :=
  intervalIntegral.integral_const c

theorem integral_const_mul (I : Band) (c : ℝ) (f : ℝ → ℝ) :
    I.integral (fun r => c * f r) = c * I.integral f :=
  intervalIntegral.integral_const_mul c f

theorem integral_add (hf : ContinuousOn f I.range) (hg : ContinuousOn g I.range) :
    I.integral (fun r => f r + g r) = I.integral f + I.integral g :=
  intervalIntegral.integral_add (intervalIntegrable hf) (intervalIntegrable hg)

theorem integral_scale (I : Band) (f : ℝ → ℝ) (a : ℝ) (ha : 0 < a) :
    (I.scale a ha).integral f = a * I.integral (fun r => f (a * r)) :=
  (intervalIntegral.smul_integral_comp_mul_left f a).symm

theorem Split.integral {L H : Band} (h : I.Split L H) (hf : ContinuousOn f I.range) :
    I.integral f = L.integral f + H.integral f := by
  have hL := intervalIntegrable (hf.mono (range_mono h.left))
  have hH := intervalIntegrable (hf.mono (range_mono h.right))
  unfold Band.integral
  rw [← h.lo, ← h.hi]
  rw [h.mid] at hL ⊢
  exact (intervalIntegral.integral_add_adjacent_intervals hL hH).symm

/-- Spectral mass in radial dimension d, for positive intervals. -/
def mass (I : Band) (d : ℕ) : ℝ := I.integral fun r => (r ^ (d + 1))⁻¹

theorem Pos.pos (h : I.Pos) {r : ℝ} (hr : r ∈ I.range) : 0 < r := h.trans_le hr.1

theorem Pos.continuousOn_inv_pow (h : I.Pos) (d : ℕ) :
    ContinuousOn (fun r : ℝ => (r ^ d)⁻¹) I.range :=
  (continuousOn_id.pow d).inv₀ (fun _ hr => pow_ne_zero _ (h.pos hr).ne')

theorem mass_nonneg (h : I.Pos) (d : ℕ) : 0 ≤ I.mass d :=
  integral_nonneg (fun _ hr => inv_nonneg.mpr (pow_nonneg (h.pos hr).le _))

theorem mass_pos (h : I.Pos) (hlt : I.lo < I.hi) (d : ℕ) : 0 < I.mass d :=
  intervalIntegral.integral_pos hlt (h.continuousOn_inv_pow _)
    (fun _ hr => inv_nonneg.mpr (pow_nonneg (h.trans hr.1).le _))
    ⟨I.hi, I.hi_mem, inv_pos.mpr (pow_pos I.hi_pos _)⟩

theorem Split.mass {L H : Band} (hs : I.Split L H) (h : I.Pos) (d : ℕ) :
    I.mass d = L.mass d + H.mass d :=
  hs.integral (h.continuousOn_inv_pow _)

theorem mass_scale (I : Band) (d : ℕ) (a : ℝ) (ha : 0 < a) :
    (I.scale a ha).mass d = (a ^ d)⁻¹ * I.mass d := by
  rw [mass, mass, integral_scale, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr
  intro r _
  rw [mul_pow, mul_inv, ← mul_assoc]
  congr 1
  rw [pow_succ, mul_comm (a ^ d), mul_inv, mul_inv_cancel_left₀ ha.ne']

theorem mass_zero (h : I.Pos) : I.mass 0 = Real.log I.hi - Real.log I.lo :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by
      rw [uIcc_eq]
      intro r hr
      rw [Nat.zero_add, pow_one]
      exact Real.hasDerivAt_log (h.pos hr).ne')
    (intervalIntegrable (h.continuousOn_inv_pow _))

theorem mass_high_zero : high.mass 0 = Real.log 2 := by
  rw [mass_zero high_pos, high_hi, high_lo, Real.log_one, Real.log_inv, sub_neg_eq_add, zero_add]

end OAI.NumberTheory.Langlands.BlochKato.TP.Band
