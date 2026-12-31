module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Smooth cutoffs at power scales

Especially rescaled bumps in finite-dimensional spaces:
symbol bounds, support and core.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology
open scoped ContDiff

variable {E F G ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Scale} {d : ℝ}

section
variable [Axes E ι]

theorem Scale.sym_cutoff (K : Scale) {f : E → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (x : ℋ E) :
    K.Sym 0 0 f x := /-impl-/ by
  simp only [Sym, Real.rpow_zero]
  exact K.g.sym_of_compactSupport hc hf x

/-- A compactly supported smooth function of a vector with a jet bound
(no need for value bound). Useful to handle rescaled cutoffs. -/
theorem Gauge.Drift.kcutoff [FiniteDimensional ℝ F] {f : ℋ (E → F)} {x : ℋ E}
    (hf : K.Wander d 0 f x) {g : F → G}
    (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    K.Sym d 0 (fun y => g (f y)) x := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (hf.kmono neg_zero.ge).kthen (K.sym_cutoff hc hg _)

end

namespace Scale.Bump
open scoped Dominance

variable [FiniteDimensional ℝ E] (B : ContDiffBump (0 : E)) {a x : ℋ E}

variable (K) in
theorem sym [Axes E ι] (d : ℝ) (a x : ℋ E) :
    K.Sym d 0 (fun y => B (K.val ^ d • (y - a))) x := /-impl-/
  ((((Gauge.Drift.kid x).sub (.const a)).ksmul (K.pow_mag d).bd).kmono (add_neg_cancel d).le).kcutoff
    B.hasCompactSupport B.contDiff

theorem one (h : K.Fine d (x - a)) :
    Ev (B (K.val ^ d • (x - a)) = 1) := /-impl-/ by
  apply Ev.mono _ B.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right]
  dominance only [h, B.rIn_pos]

theorem zero (h : ¬ K.Bd (-d) (x - a)) :
    Ev (∀ᶠ y in 𝓝 x, B (K.val ^ d • (y - a)) = 0) := /-impl-/ by
  have e : Ev (K.val ^ d • (x - a) ∉ tsupport B) := by
    rw [B.tsupport_eq]
    simp only [Metric.mem_closedBall, dist_zero_right]
    dominance only [h]
  evt [e]
  have hc : Continuous (fun y => K.val ^ d • (y - a)) := by fun_prop
  exact hc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp e)

end Scale.Bump

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
