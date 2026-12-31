module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.History
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.MotionLocks

/-!
# Global interior estimates: epoch test

Physical velocity in Paper V §13. Static chart, aligned axes. We use
spatial jets of the difference itself as a bootstrap test; this
lets us exploit such estimates even before an improvement via
recovery from curl. This includes **global** differences. Each
history's comparison velocity is the actual velocity, not the velocity of
any model assembled from reports.

* `Test` compares at **equal elapsed times** (since the start of
  each respective epoch).
* `Pair` prices unequal times, as at matching knots; includes
  differences of increments, paying proportionally for the
  mismatch of clocks.
* `Spec` licenses those estimates, and, once we have also obtained the
  recovery bounds on speed (`Recovered`), strictly improves the test.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI

open Set StableCascade.PhysicalRecovery Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] {i : ℕ}

abbrev β (i : ℕ) := (high 951.3 i)⁻¹

/-- A family of caps, from 1 to the giant radius, the latter at
`a=3*maxAge`. -/
def cap (i a : ℕ) := Real.sqrt (ratio i) ^ a

/-- Allow an increasing budget for larger caps. This gives strict
contraction on epoch seams (go to smaller cap at previous epoch). -/
abbrev growth := cash 1130

def budget (i a : ℕ) := high 951.4 i * growth i ^ a

variable [Calendar]

def Test (p : GeoBudget) (h : History i) (e : ℕ)
    (g : History i) (f : ℕ) (σ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (min (h.span e) (g.span f)), ∀ a ≤ 3 * maxAge, ∀ x : R3,
    let r := min (cap i a) (p.hill x)
    JetBoundAt (m + 6) 1 (β i * r) (h.U e t - g.U f t) x (σ * budget i a / r)

structure Pair (p : GeoBudget) (h : History i) (e : ℕ)
    (g : History i) (f : ℕ) (σ : ℝ) : Prop where
  jet {t u} (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
      (hgap : |t - u| ≤ σ * high 951.1 i) (x) :
    JetBoundAt (m + 6) 1 (p.core x) (h.U e t - g.U f u) x (σ * high 951.6 i / p.core x)
  inc {t u t' u'} (ht : t ∈ Icc 0 (h.span e)) (hu : u ∈ Icc 0 (g.span f))
      (hgap : |t - u| ≤ σ * high 951.1 i)
      (ht' : t' ∈ Icc t (h.span e)) (hu' : u' ∈ Icc u (g.span f))
      (herr : |(t' - t) - (u' - u)| ≤ σ * high 951.1 i * (t' - t))
      (x) :
    JetBoundAt (m + 4) 1 (p.core x) ((h.U e t' - h.U e t) - (g.U f u' - g.U f u)) x
      (σ * high 951.6 i * (t' - t) / p.core x ^ 3)

def Recovered (h : History i) (e : ℕ) (g : History i) (f : ℕ) (σ : ℝ) : Prop :=
  ∀ j ≤ K i, ∀ x, d x ≤ big 1106 i →
    ‖h.U e (h.time e j) x - g.U f (g.time f j) x‖ ≤ σ * high 951.2 i / d x

variable [Almanac] [Markers] [Cinema]

structure Spec (i : ℕ) : Prop where
  start {p} {h g : History i} (hh : h.Good p) (hg : g.Good p) (e f) :
    Test p h e g f 1
  pair {p} {h g : History i} {e f} {σ : ℝ}
      (hh : h.Good p) (hg : g.Good p) (pos : 0 < σ)
      (test : Test p h e g f σ) : Pair p h e g f σ
  improve {p} {h g : History i} {e f} {σ : ℝ}
      (hh : h.Good p) (hg : g.Good p)
      (floor : 1 / (2 : ℝ) ^ min e f ≤ σ)
      (le : σ ≤ 1)
      (prev : Test p h e g f σ)
      (seam : Locks (h.out e) (g.out f) (σ / high 951.05 i))
      (span : |h.span e - g.span f| ≤ σ / high 951.05 i)
      (test : Test p h (e+1) g (f+1) σ)
      (clock : ∀ j ≤ K i, |h.time (e+1) j - g.time (f+1) j| ≤ σ / high 951.05 i)
      (recovered : Recovered h (e+1) g (f+1) σ) :
    Test p h (e+1) g (f+1) (σ / 2)

/-- Global probe estimates available. -/
class Applies : Prop where
  good : Ev i, Spec i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI
