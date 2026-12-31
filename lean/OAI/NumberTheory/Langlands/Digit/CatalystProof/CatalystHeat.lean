module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cost and heat of the catalyst
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.CatalystProof

open ArithmeticGeometry.Langlands

open Real Set Function

variable (p : ℕ) [Fact p.Prime]

open MeasureTheory

lemma single_packet {X : Type} [Lattice X] (g : Geometry X) [g.Laws]
    {h : ℝ} (hh : 0 ≤ h) {x : X} (w : g.Window 0 h x) (m : ℝ)
    (e : ∀ t, 0 ≤ t → t ≤ h → g.gap (g.delta t g.std) x = (h-t) * m) :
    g.cost x = h * m ∧ g.dSq g.std x = h^2 * m := by
  have zero : g.gap x g.std = 0 := by simpa only [g.delta_zero] using w.lo
  constructor
  · have := e 0 le_rfl hh
    rw [g.delta_zero, sub_zero] at this
    rw [Geometry.cost, zero, sub_zero, this]
  · rw [(g.window_std.mono le_rfl hh).dSq_eq w, sub_zero]
    trans 2 * ∫ t in 0..h, (h-t) * m
    · apply congrArg (2 * ·)
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hh] at ht
      have z : g.gap (g.delta t x) g.std = 0 :=
        le_antisymm ((g.antitone_gap_delta w.valid g.valid_std ht.1).trans_eq
          (by dsimp only; rw [g.delta_zero, zero])) (g.gap_nonneg (g.valid_delta _ w.valid) g.valid_std)
      rw [z, add_zero, e t ht.1 ht.2]
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
          intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring

variable {p} {D : Type} [AddCommGroup D] [Finite D] [PPower p D] [ReadFacts p D]
variable {a b h : ℝ}

lemma band_shell (_w : Band p a b h) (d : D →+ DepthRing p (b*h)) (x y : ℝ) :
    IsShellOn (catalystBand a b h d) x y := by
  let g := (Ioc (-log b) (-log a)).indicator (fun u => h * exp (-u))
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioc
  refine (shell_readLat d hg x y).congr fun u _ => ?_
  change readLat d (g u) = _
  by_cases hu : u ∈ Ioc (-log b) (-log a)
  · rw [catalystBand, piecewise_eq_of_mem _ _ _ hu]
    rw [show g u = h * exp (-u) from indicator_of_mem hu _]
  · rw [catalystBand, piecewise_eq_of_notMem _ _ _ hu]
    rw [show g u = 0 from indicator_of_notMem hu _, readLat_nonpos d le_rfl]

omit [Finite D] [PPower p D] in
lemma band_bounds (w : Band p a b h) (d : D →+ DepthRing p (b*h)) (x y : ℝ) :
    BetweenOn 0 h (catalystBand a b h d) x y := by
  intro u _
  rw [catalystBand, zero_mul, piecewise]
  have hh := mul_nonneg w.nonneg (exp_pos (-u)).le
  split
  · exact between_readLat d hh
  · exact between_std le_rfl hh

variable [PeriodAPI] {d : D →+ DepthRing p (b*h)}

lemma heat (w : Band p a b h) (hd : ∃ x, IsUnit (d x)) :
    (physical p D).cost (catalyst a b h d) = h * log (b/a) ∧
    (physical p D).dSq (physical p D).std (catalyst a b h d) = h^2 * log (b/a) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb := w.pos.trans w.lt
  let B := Ioc (-log b) (-log a)
  let J := Ioc (-log b) (-log b + logP p)
  have sub : B ⊆ J := by
    have f := log_le_log hb w.fits
    rw [log_mul hp.ne' w.pos.ne'] at f
    exact Ioc_subset_Ioc le_rfl (by unfold logP; linarith only [f])
  have valid : IsShell (catalyst a b h d) := (band_shell w d _ _).periodize
  refine single_packet (physical p D) w.nonneg
    (((band_bounds w d _ _).periodize ..).window valid) _ fun t ht hth => ?_
  have shift_per : FPeriodic (delta t (physical p D).std) := fPeriodic_std.delta _
  refine (PeriodFacts.gap shift_per (fPeriodic_periodize (-log b) _) (isShellOn_std.delta t)
    valid (-log b)).symm.trans ?_
  unfold gapOn
  trans ∫ u in J, B.indicator (fun _ => h-t) u
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [periodize_eq hu, catalystBand]
    change exp u * boxGap p (shift (t * exp (-u)) (std p _)) _ = _
    have t0 := mul_nonneg ht (exp_pos (-u)).le
    by_cases hui : u ∈ Ioc (-log b) (-log a)
    · have s0 := mul_nonneg w.nonneg (exp_pos (-u)).le
      have s1 : h * exp (-u) ≤ b*h :=
        (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr (neg_le.mp hui.1.le)).trans_eq (exp_log hb)) w.nonneg)
      rw [piecewise_eq_of_mem _ _ _ hui, indicator_of_mem (show u ∈ B from hui)]
      rw [gap_readLat hd s0 s1 t0, ← sub_mul, max_eq_left (mul_nonneg
        (sub_nonneg.mpr hth) (exp_pos _).le), exp_neg]
      field_simp
    · rw [piecewise_eq_of_notMem _ _ _ hui, indicator_of_notMem (show u ∉ B from hui)]
      exact mul_eq_zero_of_right _ ((fiber p _).gap_of_le ((isLat_std ..).shift _)
        (isLat_std ..) (shift_le t0))
  · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub,
      setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr
        (neg_le_neg (log_le_log w.pos w.lt.le))),
      log_div hb.ne' w.pos.ne', smul_eq_mul]
    ring

theorem catalystFacts : CatalystFacts p D where
  catalystBand_shell := band_shell
  catalystBand_bounds := band_bounds
  cost_catalyst w _ hd := (heat w hd).1
  dSq_catalyst w _ hd := (heat w hd).2

end OAI.NumberTheory.Langlands.Digit.CatalystProof
