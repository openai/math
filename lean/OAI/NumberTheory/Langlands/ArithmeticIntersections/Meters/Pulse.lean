module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# The first-digit pulse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit Real Set MeasureTheory

variable {p : Nat.Primes} {x w h : ℝ}
local notation "P" => logP p
local notation "D" => ZMod (p : ℕ)
local notation "F" => fiber p (DA p D)

lemma pulse_eq {u : ℝ} (hu : u ∈ Ioc x (x + P)) :
    pulse p x w h u =
      if u ≤ x+w then (F).delta (h * exp (-u)) (F).std else (F).std := by
  simp only [pulse, (toIocMod_eq_self _).mpr hu]
  rfl

lemma pulse_cycle (p : Nat.Primes) (x w h : ℝ) (j : ℤ) :
    pulse p (x + j • logP p) w h = pulse p x w h := by
  funext u
  simp only [pulse, toIocMod_add_zsmul', add_right_comm x _ w,
    add_le_add_iff_right]

variable [PeriodAPI]

lemma pulse_periodic : FPeriodic (pulse p x w h) := by
  intro j u
  simp only [pulse, toIocMod_sub_zsmul]
  split
  · exact (fPeriodic_std (p := (p:ℕ)) («D» := (ZMod (p:ℕ)))).delta _ _ _
  · exact fPeriodic_std j u

private lemma pulse_slit (w0 : 0 ≤ w) (hw : w ≤ P) :
    IsShellOn (pulse p x w h) x (x + P) := by
  apply ShellFacts.concat (c := x+w)
  · apply (isShellOn_std.delta h).congr
    intro u hu
    rw [pulse_eq ⟨hu.1, hu.2.trans (add_le_add_right hw x)⟩, ite_eq_left hu.2]
    rfl
  · apply isShellOn_std.congr
    intro u hu
    rw [pulse_eq ⟨lt_of_le_of_lt (le_add_of_nonneg_right w0) hu.1,hu.2⟩, ite_eq_right hu.1.not_ge]
    rfl

lemma pulse_valid (w0 : 0 ≤ w) (hw : w ≤ P) :
    IsShell (pulse p x w h) :=
  (pulse_periodic.shell_iff x).mp (pulse_slit w0 hw)

lemma pulse_cost (w0 : 0 ≤ w) (hw : w ≤ P) :
    (physical p D).cost (pulse p x w h) = h * w := by
  let y := pulse p x w h
  have hs : IsShell y := pulse_valid w0 hw
  have hf : FPeriodic y := pulse_periodic
  calc
    _ = (shellOn p (DA p D) x (x+P)).cost y := by
      exact (congrArg₂ (· - ·)
        (PeriodFacts.gap fPeriodic_std hf isShellOn_std hs x)
        (PeriodFacts.gap hf fPeriodic_std hs isShellOn_std x)).symm
    _ = ∫ u in Ioc x (x+P), (Ioc x (x+w)).indicator (fun _ => h) u := by
      rw [cost_shellOn (show IsShellOn y _ _ from pulse_slit w0 hw)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hm : (F).mass = 1 := by
        change Digit.slope _ _ = 1
        rw [slope_DA, Nat.card_eq_fintype_card, ZMod.card]
        exact div_self (logP_pos p).ne'
      simp only [y, pulse_eq hu, Set.indicator, mem_Ioc, hu.1, true_and]
      split
      · rw [(F).cost_delta _ (F).valid_std, (F).cost_std, hm, zero_add, mul_one, exp_neg]
        field_simp
      · rw [(F).cost_std, mul_zero]
    _ = h * w := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
        (Ioc_subset_Ioc_right (by linarith)), setIntegral_const, Real.volume_real_Ioc_of_le
          (by linarith), smul_eq_mul]
      ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
