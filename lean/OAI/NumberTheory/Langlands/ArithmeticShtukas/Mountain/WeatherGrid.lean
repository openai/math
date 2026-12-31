module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.Display
import Mathlib.Analysis.Complex.Basic

/-!
# Universal grid calibration for a spinning slot
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory LatticeModifications.Sweep Detect.Signal

private lemma imag_sub (u b : ℝ) (hu : 1 ≤ u) (hb : 1 < b) :
    ‖(imag (u*b) : ℂ) - (imag u : ℂ)‖ = u * (b - 1) := by
  have hu0 : 0 < u := by positivity
  have hub : 0 < u*b := by positivity
  rw [show (imag (u*b) : ℂ) - (imag u : ℂ) =
      ((u * (b-1) : ℝ) : ℂ) * Complex.I by
    rw [imag, imag, dite_eq_left hub, dite_eq_left hu0]
    apply Complex.ext <;> simp
    ring]
  have hb0 : 0 < b-1 := by linarith
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  positivity

private lemma orbit_le (u : ℝ) (hu : 1 ≤ u) (d g : ℕ) :
    orbit d (imag u) (imag (u*(standardGrid d g).b)) ≤ 1/128 := by
  let b := (standardGrid d g).b
  have hb : 1 < b := (standardGrid d g).base
  have hu0 : 0 < u := by positivity
  have hub : 0 < u*b := by positivity
  change orbit d _ (imag (u*b)) ≤ _
  rw [orbit, imag_sub _ _ hu hb, imag_im hu0, imag_im hub,
    min_eq_left (le_mul_of_one_le_right hu0.le hb.le),
    mul_comm u, ← mul_assoc, mul_div_cancel_right₀ _ hu0.ne']
  have hb' : b - 1 = (1/128) / (|Price.brody d| + 1) :=
    add_sub_cancel_left ..
  rw [hb', ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [le_abs_self (Price.brody d)]

lemma standardGrid_ready {X : Dial} {d : ℕ}
    (h : X.Spins d) (g : ℕ) :
    (standardGrid d g).ready (heights X) := by
  intro u hu
  have c := (h _ _).mono (orbit_le u hu d g)
  have small : Real.exp (1/128) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine ⟨c.disp.sends, fun v => (c.mass v).trans ?_, fun v => (c.symm.mass v).trans ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right small (Price.mass_nonneg ..)

lemma ready_pull
    {C D : TriCat.{0}} {P : ℝ → Price C} {Q : ℝ → Price D}
    {G : Detect.Signal.Grid} (h : G.ready Q)
    {F : C ⥤ D} (d : ∀ u, 1 ≤ u → (P u).Display (Q u) F) :
    G.ready P := by
  intro u hu
  have a := h u hu
  have r := d u hu
  have s := d _ (one_le_mul_of_one_le_of_one_le hu G.base.le)
  constructor
  · constructor
    · intro v p hv
      exact s.ge_iff.mp (a.sends.ge (r.ge_iff.mpr hv))
    · intro v p hv
      exact s.low_iff.mp (a.sends.low (r.low_iff.mpr hv))
  · intro v
    simpa only [s.mass, r.mass] using a.mass_le (F.obj v)
  · intro v
    simpa only [s.mass, r.mass] using a.mass_ge (F.obj v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
