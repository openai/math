module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Shell integrals and catalyst positioning

Side results for matching P1 Specifications §H1.4 and §H1.5.
Log-frequency coordinate. Rate one.
-/

public section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open Set Real MeasureTheory

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

/-- The gap integral, even on general fundamental domains. -/
lemma integral_gap_fundamental [PeriodAPI] {U V : DShell p D}
    (pu : FPeriodic U) (pv : FPeriodic V) (hu : IsShell U) (hv : IsShell V)
    {S : Set ℝ} (hS : IsAddFundamentalDomain (AddSubgroup.zmultiples (logP p)) S volume) :
    IntegrableOn (fun u => exp u * boxGap p (U u) (V u)) S ∧
      ∫ u in S, exp u * boxGap p (U u) (V u) = (physical p D).gap U V := by
  have lat {W : DShell p D} (pw : FPeriodic W) (hw : IsShell W) (x : ℝ) : IsLat (W x) :=
    (PeriodFacts.shell pw (a := -logP p) (by rw [neg_add_cancel]; exact hw) (x - 1) x).isLat
      ⟨sub_lt_self _ zero_lt_one, le_rfl⟩
  -- As in PeriodProof.EverySlit, the integrand is periodic.
  have per : Function.Periodic (fun u => exp u * boxGap p (U u) (V u)) (logP p) := by
    intro x
    dsimp only
    have e := PeriodFacts.gap_frobRaw 1 (lat pu hu (x + logP p)) (lat pv hv (x + logP p))
    rw [← pu, ← pv, one_smul, add_sub_cancel_right, zpow_one] at e
    rw [e, exp_add, exp_logP, mul_assoc]
  have fund := isAddFundamentalDomain_Ioc (logP_pos p) (-logP p) volume
  rw [neg_add_cancel] at fund
  exact ⟨(hS.integrableOn_iff fund per.map_vadd_zmultiples).mpr
    (ShellFacts.integrable_gap hu hv), hS.setIntegral_eq fund per.map_vadd_zmultiples⟩

variable {a b h : ℝ}

lemma Band.contained (w : Band p a b h) :
    Ioc (-log b) (-log a) ⊆ Ioc (-log b) (-log b + logP p) := by
  apply Ioc_subset_Ioc le_rfl
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb := Real.log_le_log (w.pos.trans w.lt) w.fits
  rw [Real.log_mul hp.ne' w.pos.ne'] at hb
  unfold logP
  linarith only [hb]

/-- Catalyst rule on any shell containing the band. -/
lemma catalyst_eq_band [CatalystAPI] (w : Band p a b h)
    (d : D →+ DepthRing p (b * h)) {t u : ℝ}
    (sub : Ioc (-log b) (-log a) ⊆ Ioc t (t + logP p)) (hu : u ∈ Ioc t (t + logP p)) :
    catalyst a b h d u = catalystBand a b h d u := by
  by_cases hband : u ∈ Ioc (-log b) (-log a)
  · exact catalyst_eq d (w.contained hband)
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ioc (logP_pos p) u (-log b)).exists
  have out : u + j • logP p ∉ Ioc (-log b) (-log a) := by
    intro h'
    have e : j = 0 :=
      (existsUnique_add_zsmul_mem_Ioc (logP_pos p) u t).unique (sub h') (by simpa using hu)
    rw [e, zero_smul, add_zero] at h'
    exact hband h'
  rw [catalyst, periodize, unfoldFrom_eq j hj]
  unfold catalystBand
  rw [piecewise_eq_of_notMem _ _ _ out, piecewise_eq_of_notMem _ _ _ hband,
    PeriodFacts.frobRaw_std]

end OAI.NumberTheory.Langlands.Digit
