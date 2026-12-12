module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal scales of a pulse

`Params q` matches "Parameters" (t:params). To keep circuit statements
small it contains just the powering exponent `k` (also the last stage)
and a single large parameter `B` in terms of which all geometric scales
are expressed; both depend on the digit position. The prime `q` is
fixed in asymptotics and not assumed prime here.

Geometry and exact pulse identities use just this finite setup.
When we build pulses for a whole family of digits we choose these
parameters and also use that `B` is sufficiently large.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Parameters and basic numerical hypotheses common to low and high pulses. -/
structure Params (q : ℕ) where
  /-- Target degree: the multiplicity at low positions and `q` at high positions. -/
  k : ℕ
  /-- Large parameter controlling walls, mesh size, errors. -/
  B : ℝ
  q_ge : 2 ≤ q
  k_ge : 2 ≤ k
  k_pow : ∃ a : ℕ, k = q ^ a
  k_le : (k : ℝ) ≤ B
  q_bound : 100 * (q : ℝ) ≤ B
  B_ge : 10 ^ 4 ≤ B

namespace Params

variable {q : ℕ} (p : Params q)

theorem B_pos : 0 < p.B := lt_of_lt_of_le (by positivity) p.B_ge

theorem k_pos : 0 < p.k := lt_of_lt_of_le (by decide) p.k_ge

theorem q_le : (q : ℝ) ≤ p.B := by
  linarith [p.q_bound, show 0 ≤ (q : ℝ) by positivity]

/-- Tolerance in horizontal fraction test. -/
def chi : ℝ := (p.B ^ 12)⁻¹

/-- Mirror slope cutoff T₀. -/
def T : ℝ := p.B ^ 120

/-- Slope cutoff for regular bins. -/
def U : ℝ := p.B ^ 130

/-- Slope gap. -/
def g : ℝ := (p.B ^ 200)⁻¹

/-- Upper bound on slope mesh. -/
def wf : ℝ := (p.B ^ 250)⁻¹

/-- Support bound outside sector W₀. -/
def W : ℝ := p.B ^ 5000

/-- Collar width and curvature. -/
def eta : ℝ := (p.B ^ 2)⁻¹

/-- Probe scale. -/
def c : ℝ := (p.B ^ 60)⁻¹

/-- Relative increase in probe scale. -/
def sigma : ℝ := (p.B ^ 45)⁻¹

/-- Depth precision in units of probe scale. -/
def zeta : ℝ := (p.B ^ 40)⁻¹

/-- Tangent window width. -/
def w0 : ℝ := (p.B ^ 15)⁻¹

/-- Tilt coefficient. -/
def kappa : ℝ := p.sigma / p.T

theorem chi_pos : 0 < p.chi := inv_pos.mpr (pow_pos p.B_pos _)

theorem T_pos : 0 < p.T := pow_pos p.B_pos _

theorem U_pos : 0 < p.U := pow_pos p.B_pos _

theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

theorem wf_pos : 0 < p.wf := inv_pos.mpr (pow_pos p.B_pos _)

theorem W_pos : 0 < p.W := pow_pos p.B_pos _

theorem eta_pos : 0 < p.eta := inv_pos.mpr (pow_pos p.B_pos _)

theorem c_pos : 0 < p.c := inv_pos.mpr (pow_pos p.B_pos _)

theorem sigma_pos : 0 < p.sigma := inv_pos.mpr (pow_pos p.B_pos _)

theorem zeta_pos : 0 < p.zeta := inv_pos.mpr (pow_pos p.B_pos _)

theorem w0_pos : 0 < p.w0 := inv_pos.mpr (pow_pos p.B_pos _)

theorem kappa_pos : 0 < p.kappa := div_pos p.sigma_pos p.T_pos

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
