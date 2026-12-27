module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Signal
import Mathlib.MeasureTheory.Group.Integral

/-!
# A single shifted pulse on the positive ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set MeasureTheory Fan Sonar BSD.Sonar
open Complex (I)

def chord (b h : ℝ) (J : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (t*z) * forth (pulse b h J) z

def wave (b h : ℝ) (J : ℝ → ℂ) (t Y x : ℝ) : ℂ :=
  Complex.exp (-I*Y*x) * pulse b h J (x-t)

variable {b h : ℝ} {J : ℝ → ℂ}

theorem wave_lap (t Y : ℝ) (z : ℂ) :
    lap (wave b h J t Y) z = chord b h J t (z-I*Y) := by
  rw [lap, chord, forth, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x : ℝ => Complex.exp (z*x) * wave b h J t Y x) t]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  rw [wave, add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
    Complex.ofReal_add]
  ring_nf

theorem wave_support (hh : 0 < h) (t Y : ℝ) :
    tsupport (wave b h J t Y) ⊆ Icc (t-h) (t+h) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  have hx' : |x-t| ≤ h := le_of_not_gt fun hy => hx (by rw [wave, pulse_zero hh hy, mul_zero])
  rw [abs_le] at hx'
  exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩


namespace Click

theorem diff_chord (hc : Click b J) (hh : 0 < h) (t : ℝ) :
    Differentiable ℂ (chord b h J t) :=
  Differentiable.mul (by fun_prop) (diff_forth hc.cont (pulse_cpt hh))

theorem chord_bound (hc : Click b J) (hh : 0 < h) (t : ℝ) (z : ℂ) :
    ‖chord b h J t z‖ ≤ exp (t*z.re + h*|z.re|) * (10^5 / b) := by
  rw [chord, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.bound hh z) (by positivity)

theorem chord_tail (hc : Click b J) (hb : 0 < b) (hh : 0 < h) (hbh : 128 ≤ b*h)
    (t : ℝ) (z : ℂ) (hz : b / 2 ≤ ‖z‖) :
    ‖chord b h J t z‖ ≤
      2 * h * exp (t*z.re + h*|z.re|) * (b / (16*‖z‖))^layers b h := by
  rw [chord, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, exp_add]
  grw [hc.tail hb hh hbh z hz]
  exact le_of_eq (by ring)

private theorem chord_decay (hc : Click b J) (hb : 0 < b) (hh : 0 < h) (hbh : 1000 ≤ b*h)
    (t : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, z.re = 1 → ‖chord b h J t z‖ * ‖z‖^6 ≤ C := by
  let A := 2*h*exp (t+h)
  let B := exp (t+h) * (10^5 / b)
  refine ⟨max (A*(b/16)^6) (B*(b/2)^6), fun z re => ?_⟩
  rcases le_total (b/2) ‖z‖ with hz | hz
  · apply le_max_of_le_left
    have zp : 0 < ‖z‖ := by linarith
    have htail := hc.chord_tail hb hh (by linarith) t z hz
    rw [re, abs_one, mul_one, mul_one, ← div_div] at htail
    have hp : (b/16 / ‖z‖)^layers b h ≤ (b/16 / ‖z‖)^6 := by
      refine pow_le_pow_of_le_one (by positivity) ((div_le_one zp).mpr (by linarith)) ?_
      exact_mod_cast (show (6 : ℝ) ≤ layers b h by linarith [le_layers b h])
    grw [htail, hp]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · apply le_max_of_le_right
    have hbound := hc.chord_bound hh t z
    rw [re, abs_one, mul_one, mul_one] at hbound
    unfold B
    gcongr

/-- Play the pulse on the radio. -/
theorem play {ι : Type} {q : ι → ℕ} {r : ι → ℕ → ℂ} {m : ℂ → ℝ}
    (hc : Click b J) (hb : 0 < b) (hh : 0 < h) (hbh : 1000 ≤ b*h)
    (t Y : ℝ) (ht : h < t) (hr : Radio q r m) :
    HasSum (fun z => m z * chord b h J t (z-I*Y))
      (∑ᶠ i, atom q r i * wave b h J t Y (time q i)) := by
  simp_rw [← wave_lap]
  apply hr.play
  · exact Continuous.mul (by fun_prop) (hc.cont.comp (by fun_prop))
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (wave_support hh t Y)
  · exact fun _ hx => (sub_pos.mpr ht).trans_le (wave_support hh t Y hx).1
  obtain ⟨C,hC⟩ := hc.chord_decay hb hh hbh t
  refine ⟨C * (2+|Y|)^6, fun y => ?_⟩
  let z := 1 + I*y - I*Y
  have zr : z.re = 1 := by simp [z]
  have zi : z.im = y-Y := by simp [z]
  have hz : 1 ≤ ‖z‖ := zr.symm.trans_le (Complex.re_le_norm z)
  have hy : 1 + |y| ≤ ‖z‖ * (2+|Y|) := by
    have : |y| ≤ ‖z‖ + |Y| := by
      nth_rw 1 [show y = z.im + Y by rw [zi, sub_add_cancel]]
      exact (abs_add_le ..).trans (add_le_add_left (Complex.abs_im_le_norm z) _)
    nlinarith [abs_nonneg Y]
  rw [wave_lap, le_div_iff₀ (by positivity)]
  grw [hy]
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC z zr) (by positivity)

end Click

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
