module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open FP Filter Metric

/-- Pole locations and corresponding residues (noisy). -/
abbrev Obs := List (Gauss × ℚ)

def view (obs : Obs) : List (ℂ × ℝ) :=
  obs.map fun p => (embed p.1, p.2)

/-- Extend on right, a region free of true poles. Thus omissions
of true poles with |z| > H - 1 are harmless. -/
def patch (H : ℕ) : Set ℂ :=
  {z | ‖z‖ < (H:ℝ) - 1 ∨ 1/2 < z.re}

def tolerance (H : ℕ) : ℝ :=
  Real.exp (-0.99 * H * Real.log H)

def Received (T : Target) (H k : ℕ) (obs : Obs) : Prop :=
  Fits T.m (patch H) k (tolerance H) (view obs)

def slots (H : ℕ) := H / 100000

/-- Explicit linear term for definiteness; no claim on starting H. -/
def error (H : ℕ) : ℝ :=
  Real.exp (-(4/(3*Real.sqrt 3)) * H * Real.log H + 20 * H)

/-- One polynomial-time rule (H unary). Endpoint.

* `traces` returns a list, index n (zero-based) for the trace at
  prime power n. Even works under sparse corruption.
* `rank` returns rank.
* `central` is an evaluator for the normalized holomorphic logarithm,
  uniformly accurate on a fixed disk, given a point there to O(H²)
  bits precision. Use at zero to estimate log volume.
-/
def Result : Prop :=
  ∃ (traces : ℕ × Obs → List ℤ)
    (rank : ℕ × Obs → ℤ)
    (central : (ℕ × Obs) × Gauss → Gauss),
    F traces ∧ F rank ∧ F central ∧
    ∀ T : Target, ∃ (r : ℝ) (g : ℂ → ℂ),
      0 < r ∧ AnalyticOnNhd ℂ g (closedBall 0 r) ∧
      g 0 = Real.log T.X.B ∧
      (∀ z ∈ closedBall 0 r,
        (g z).re = T.v z - T.A.rank * Real.log ‖z‖) ∧
      ∀ᶠ H : ℕ in atTop, ∀ o : Obs,
        (Received T H (slots H) o →
          ∀ p j : ℕ, p.Prime → 1 ≤ j → 10000 * p^j ≤ H^2 →
            (traces (H, o))[p^j]? = some (T.t p j)) ∧
        (Received T H 0 o →
          rank (H, o) = T.A.rank ∧
          ∀ z ∈ closedBall 0 r, ∀ q : Gauss,
            ‖embed q - z‖ ≤ 1 / 2^(H^2) →
              ‖embed (central ((H, o), q)) - g z‖ ≤ error H)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
