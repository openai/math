module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Station assumptions and the pin theorem

This module gives single-period station hypotheses for Ii3.2 (backward convergence)
and Ik1 (existence of a smooth graph through *all* the generator states at a late seam).
Together with window convergence and growth bounds on the actual metric they imply a
theorem about families of rays, with no mention of the global definition of the horizon.

* `PinStation`: trapping and linear conditions on the limiting model;
* `PinActual`: metric estimates on the annulus;
* `PinRays`: hypotheses on a family of rays in the actual annulus;
* `PinAPI`: convergence and smooth parametrization at deep seams.

The window `[-P,0]` given for the station need not be extended periodically. The
trapping test concerns bi-infinite discrete orbits obtained by concatenation, with
the spatial position and unparametrized null direction unchanged across each
junction. In the intended application this is exactly trapping on the full cylinder,
by periodicity up to a constant scale.

The linear condition is an adapted-coordinate version of the splitting of
the null direction return at a pin
algebra justification and correspondence with Ic2, Xa1.3 etc.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

noncomputable section

open Filter Slope Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

def pinTime (P : ℝ) (n : ℕ) : ℝ := -(n * P)

/-- Extend the backwards null step map to all slopes, in linear coordinates centered
at the station pin. `defect` is a free vector (one extra column in the derivative). -/
def pinMap (P : ℝ) (g : V 4 → Mat 4 4) (z : Z)
    (e : Z ≃L[ℝ] QPX) (defect : QPX) (x : QPX) : QPX :=
  e (flow g 0 (z + e.symm x) (-P) - z) - b g 0 (z + e.symm x) • defect

/-- Tangent pin geometry of a limiting model. -/
structure PinStation (K : Set (V 3)) (P : ℝ) (g₀ : V 4 → Mat 4 4) (z : Z) : Prop where
  compact : IsCompact K
  period : 0 < P
  metric : ∀ u ∈ uIcc 0 (-P), ∀ x ∈ K, Coord.IsMetricAt 2 g₀ (tx u x)
  temporal : ∀ u ∈ uIcc 0 (-P), ∀ x ∈ K, Sliced (g₀ (tx u x))
  stays : Stays g₀ 0 z (-P) (interior K)
  fixed : flow g₀ 0 z (-P) = z
  null : b g₀ 0 z = 0
  trap : ∀ f : ℤ → Z, (∀ i, Stays g₀ 0 (f i) (-P) K ∧
    b g₀ 0 (f i) = 0 ∧ flow g₀ 0 (f i) (-P) = f (i + 1)) → f 0 = z
  adapted : ∃ e d, ∃ m : ℕ, 0 < m ∧ PinLinear ((fderiv ℝ (pinMap P g₀ z e d) 0) ^ m) ∧
    ∀ w : Z, bil (g₀ (pos 0 z)) (vec z) (tx 0 w.1) = (e w).2.2

def pinWindow (P : ℝ) (g : V 4 → Mat 4 4) (L : ℕ → ℝ) (n : ℕ) :=
  Coord.window g (pinTime P n) (L n)

/-- Annulus estimates on deep periods of the actual spacetime.
`L` gives length scales (a normalization constant on each window). -/
structure PinActual (K : Set (V 3)) (P : ℝ) (g₀ g : V 4 → Mat 4 4)
    (L : ℕ → ℝ) : Prop where
  scale : ∀ᶠ n in atTop, 0 < L n
  tends : ∀ u ∈ uIcc 0 (-P), ∀ x ∈ K,
    Coord.TendsMetricAt 2 atTop (pinWindow P g L) g₀ (tx u x)
  slow : ∀ u ∈ uIcc 0 (-P), ∀ x ∈ K,
    SlowCAt atTop (fun n : ℕ => (n : ℝ)) (pinWindow P g L) (tx u x)

/-- States at deep seams of a family of rays followed together through
the annulus on the entire past tail, achronal there (we test only pairs of
points at adjacent seams). -/
structure PinRays (K : Set (V 3)) (P : ℝ) (g : V 4 → Mat 4 4)
    (S : ℕ → Set Z) : Prop where
  progress : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ w ∈ S n,
    Stays g (pinTime P n) w (pinTime P m) K ∧
    flow g (pinTime P n) w (pinTime P m) ∈ S m
  null : ∀ᶠ n in atTop, ∀ w ∈ S n, b g (pinTime P n) w = 0
  achronal : ∀ᶠ n in atTop, ∀ w ∈ S n, ∀ v ∈ S (n + 1),
    ¬ (Lor.ofSlice g).Chron {p : V 4 | p 0 < 0 ∧ sp p ∈ interior K}
      (pos (pinTime P (n + 1)) v) (pos (pinTime P n) w)

/-- Smooth parametrization of a set of slopes using continuous labels.
Smoothness is required on an open set around the relevant labels only. -/
def HasPinGraph (S : Set Z) : Prop :=
  ∃ (π : Z → V 2) (σ : V 2 → Z), Continuous π ∧ ∀ w ∈ S,
    σ (π w) = w ∧ (∀ᶠ x in 𝓝 (π w), ContDiffAt ℝ ∞ σ x)

class PinAPI : Prop where
  pinTheorem {K : Set (V 3)} {P : ℝ} {g₀ g : V 4 → Mat 4 4} {z : Z}
    {L : ℕ → ℝ} {S : ℕ → Set Z} :
    PinStation K P g₀ z → PinActual K P g₀ g L → PinRays K P g S →
      (∀ U ∈ 𝓝 z, ∀ᶠ n in atTop, S n ⊆ U) ∧
      (∀ᶠ n in atTop, HasPinGraph (S n))

theorem tendsto_pinTime {P : ℝ} (hP : 0 < P) : Tendsto (pinTime P) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP)

theorem pinTime_succ (P : ℝ) (n : ℕ) :
    pinTime P (n + 1) = pinTime P n + -P := by
  rw [pinTime, pinTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
