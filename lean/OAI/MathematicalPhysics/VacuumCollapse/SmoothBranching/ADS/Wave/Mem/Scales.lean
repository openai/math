module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Sublogarithmic scales for the membranes

In station estimates we use a large logarithm (see `K.logSize`).
Membrane geometry will itself also contain large ratios (`slip⁻¹`, `halo`),
but their powers are harmless compared with powers of the large log.
See ADS hmem (here we take width ratio limits at sublogarithmic rates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- Large factor, width scale of the extra outer species. -/
def halo : K := K.logSize.log.log

/-- Ratio scale for the narrow to broad widths in a main pair. -/
def slip : K := halo.log⁻¹

/-- Helper: large even after taking the log. -/
theorem log_large {x : K} (hx : ∀ r, K.real r < x) (r : ℝ) : K.real r < x.log := by
  have hp : 0 < x := by simpa using hx 0
  rw [← K.exp_lt_iff (.real _) hp, K.exp_real]
  exact hx _

/-- Comparison by powers, for use with the above helper. -/
theorem log_small {x : K} (hx : ∀ r, K.real r < x) (n : ℕ) : x.log^n < x := by
  have hp : 0 < x := by simpa using hx 0
  have hl : 0 < x.log := by simpa using log_large hx 0
  let c := (n+1).factorial
  have hc : 0 < (c : K) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcl : (c : K) < x.log := by simpa using log_large hx (c : ℝ)
  have rep := Reads.rep x.log
  calc x.log^n
    _ < x.log^(n+1) / c := by
      rw [pow_succ]
      exact (lt_div_iff₀ hc).mpr (mul_lt_mul_of_pos_left hcl (pow_pos hl n))
    _ ≤ x.log.exp := ((rep.pow _).div (.natCast _) hc.ne').le (rep.exp (.log x))
      ((rep.ev_pos hl).mono fun h => Real.pow_div_factorial_le_exp _ h.le _)
    _ = x := K.exp_log hp

theorem halo_large (r : ℝ) : K.real r < halo := log_large (log_large K.real_lt_logSize) r

theorem halo_pos : 0 < halo := by simpa using halo_large 0

theorem halo_small (n : ℕ) : halo^n < K.logSize.log :=
  log_small (log_large K.real_lt_logSize) n

theorem slip_large (r : ℝ) : K.real r < slip⁻¹ := by
  simpa only [slip, inv_inv] using log_large halo_large r

theorem slip_pos : 0 < slip := by simpa using slip_large 0

theorem slip_small (n : ℕ) : slip⁻¹^n < halo := by
  simpa only [slip, inv_inv] using log_small halo_large n

theorem halo_price : ExactPrice 0 halo :=
  have h : (1 : K) < halo := by simpa using halo_large 1
  ⟨.log _, ExactPrice.one.low.of_abs_le
    (abs_one.le.trans (h.le.trans (le_abs_self _)))⟩

theorem slip_price : ExactPrice 0 slip := by
  have h : (1 : K) < halo.log := by simpa using log_large halo_large 1
  have hx : ExactPrice 0 halo.log := ⟨.log _, ExactPrice.one.low.of_abs_le
    (abs_one.le.trans (h.le.trans (le_abs_self _)))⟩
  simpa only [neg_zero, slip] using hx.inv

/-- Primary cell nominal width. -/
def plume [Request] [Design] : K := mon (1 - a₀)

theorem plume_pos [Request] [Design] : 0 < plume := mon_pos _

theorem plume_price [Request] [Design] : ExactPrice (1-a₀) plume := .mon _

end

variable [Request] [Design] [Block]

/-- A restriction on the label length for membrane estimates. -/
class Limit where
  cap : K
  large (x : ℝ) : K.real x < cap

/-- The label length is taken short enough. -/
class Tied [Loom] [Limit] : Prop where
  lt : Loom.L < Limit.cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
