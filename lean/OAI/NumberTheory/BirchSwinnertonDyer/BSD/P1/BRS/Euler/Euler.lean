module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.High
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Second-order Euler summation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Euler

open Complex Filter Topology Set

open MeasureTheory

variable {w : ℂ} {x a : ℝ}

private def ramp (a x : ℝ) := max (x - a) 0

private def r (w : ℂ) (a x : ℝ) := (x : ℂ) ^ (-(w+1)-1) * ramp a x

private theorem step (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ (-(w+1)-1) * x = (x : ℂ) ^ (-(w+1)) := by
  simpa using (cpow_add (-(w+1)-1) 1 (ofReal_ne_zero.mpr hx.ne')).symm

private theorem atom (hw : 0 < w.re) (ha : 1 ≤ a) :
    IntegrableOn (r w a) (Ioi 1) ∧
      (∫ x in Ioi 1, r w a x) = (a : ℂ)^(-w) / (w * (w+1)) := by
  have h1 : (-(w+1)).re < -1 := by simp; linarith
  have h2 : (-(w+1)-1).re < -1 := by simp; linarith
  have pa := zero_lt_one.trans_le ha
  have e : r w a = (Ioi a).indicator (fun x : ℝ =>
      (x : ℂ)^(-(w+1)) - (x : ℂ)^(-(w+1)-1) * a) := by
    ext1 x
    rcases lt_or_ge a x with h|h
    · rw [indicator_of_mem (mem_Ioi.mpr h), r, ramp, max_eq_left (sub_nonneg.mpr h.le),
        ofReal_sub, mul_sub, step (pa.trans h)]
    · simp [r, ramp, sub_nonpos.mpr h, h.not_gt]
  have hi := integrableOn_Ioi_cpow_of_lt h1 pa
  have hj := (integrableOn_Ioi_cpow_of_lt h2 pa).integrable.mul_const (a : ℂ)
  rw [e, integrableOn_indicator_iff measurableSet_Ioi, setIntegral_indicator measurableSet_Ioi]
  rw [Ioi_inter_Ioi, Ioi_inter_Ioi, max_eq_left ha, max_eq_right ha]
  refine ⟨hi.integrable.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_mul_const, integral_Ioi_cpow_of_lt h1 pa,
    integral_Ioi_cpow_of_lt h2 pa, sub_add_cancel]
  have e := cpow_add (-(w+1)) 1 (ofReal_ne_zero.mpr pa.ne')
  rw [cpow_one] at e
  rw [show -w = -(w+1)+1 by ring, e, show -(w+1)+1 = -w by ring]
  have : w ≠ 0 := ne_of_apply_ne re hw.ne'
  have : w+1 ≠ 0 := ne_of_apply_ne re (by simp; linarith)
  field_simp
  ring

def h (x : ℝ) := (x - ⌊x⌋₊) * (1 - (x - ⌊x⌋₊)) / 2

def err (x : ℝ) : ℂ := h x

theorem power : Power err 1 0 := by
  refine ⟨zero_le_one, ?_, ?_⟩
  · apply Measurable.aestronglyMeasurable
    have hfl : Measurable fun x : ℝ => (⌊x⌋₊ : ℝ) :=
      (show Monotone _ from fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h)).measurable
    unfold err h; fun_prop
  intro x hx
  rw [err, norm_real, Real.norm_eq_abs, Real.rpow_zero, mul_one, h, abs_le]
  have := Nat.floor_le (by linarith : 0 ≤ x)
  have := Nat.lt_floor_add_one x
  constructor <;> nlinarith

private theorem sum_ramp (hx : 1 < x) :
    HasSum (fun n : ℕ => ramp (n+1) x) (x * ramp 1 x / 2 + h x) := by
  have s (m : ℕ) (hm : (m : ℝ) ≤ x) :
      ∑ n ∈ Finset.range m, ramp (n+1) x = m * x - m * ((m:ℝ)+1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ] at hm
      rw [Finset.sum_range_succ, ih (by linarith), ramp,
        max_eq_left (sub_nonneg.mpr hm), Nat.cast_succ]
      ring
  rw [ramp, max_eq_left (sub_nonneg.mpr hx.le), h]
  convert hasSum_sum_of_ne_finset_zero (s := Finset.range ⌊x⌋₊) _ using 1
  · rw [s _ (Nat.floor_le (by linarith))]
    ring
  · intro b hb
    have : (⌊x⌋₊ : ℝ) ≤ b := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hb))
    exact max_eq_right (sub_nonpos.mpr (by linarith [Nat.lt_floor_add_one x]))
  · infer_instance

theorem formula (hw : 1 < w.re) :
    (w-1) * riemannZeta w = (w+1)/2 + w * (w+1) * (w-1) * high err (w+1) := by
  let f := fun x : ℝ => r (w-1) 1 x / 2 + (x : ℂ) ^ (-(w+1)-1) * err x
  have hs (x : ℝ) (hx : 1 < x) :
      HasSum (fun n : ℕ => r w (n+1) x) (f x) ∧
      HasSum (fun n : ℕ => ‖r w (n+1) x‖) ‖f x‖ := by
    have e : f x = (x : ℂ) ^ (-(w+1)-1) * ofReal (x * ramp 1 x / 2 + h x) := by
      simp only [f, r, err, ofReal_add, ofReal_div, ofReal_mul, ofReal_ofNat, sub_add_cancel,
        show -w-1 = -(w+1) by ring, ← step (zero_lt_one.trans hx) w]
      ring
    rw [e]
    refine ⟨(hasSum_ofReal.mpr (sum_ramp hx)).mul_left _, ?_⟩
    have nn (n : ℕ) : 0 ≤ ramp (n+1) x := le_max_right ..
    simp only [r, norm_mul, norm_real, Real.norm_of_nonneg (nn _),
      Real.norm_of_nonneg ((sum_ramp hx).nonneg nn)]
    exact (sum_ramp hx).mul_left _
  have ha (n : ℕ) := atom (zero_lt_one.trans hw) (show (1:ℝ) ≤ n+1 by simp)
  have hb := atom (w := w-1) (by simpa) le_rfl
  have hi := hb.1.integrable.div_const 2
  have hj := power.integrable (w := w+1) (by simp; linarith)
  have hs' := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hs
  have hf : IntegrableOn f (Ioi 1) := hi.add hj.integrable
  have e := hasSum_integral_of_dominated_convergence (fun (n : ℕ) x => ‖r w (n+1) x‖)
    (fun n => (ha n).1.integrable.aestronglyMeasurable)
    (fun _ => .of_forall fun _ => le_rfl)
    (hs'.mono fun _ h => h.2.summable)
    (hf.integrable.norm.congr (hs'.mono fun _ h => h.2.tsum_eq.symm))
    (hs'.mono fun _ h => h.1)
  simp only [(ha _).2, cpow_neg, ofReal_add, ofReal_natCast, ofReal_one] at e
  have k := e.tsum_eq
  dsimp only [f] at k
  rw [tsum_div_const, integral_add hi hj, integral_div, hb.2, ofReal_one, one_cpow,
    sub_add_cancel] at k
  have h0 : w ≠ 0 := ne_of_apply_ne re (zero_lt_one.trans hw).ne'
  have hp : w+1 ≠ 0 := ne_of_apply_ne re (by simp; linarith)
  have hm : w-1 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne re hw.ne')
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  simp only [one_div]
  rw [(div_eq_iff (mul_ne_zero h0 hp)).mp k]
  unfold high
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Euler
