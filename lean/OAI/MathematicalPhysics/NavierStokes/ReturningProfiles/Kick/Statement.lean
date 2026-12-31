module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event

/-!
# Late kicks: statement and evolution conventions (Corollary 7.9)

Throughout, use physical space, time and velocity. Time zero on the
disturbed segment is when the kicks are allowed to start; the remaining
lifespan before disturbances is `d > 0`.

We use the mild-in-Sobolev convention for "piecewise strong", giving a
single formula on the entire segment (plus the explicit jump condition).
Unforced, jump-free strong evolution (`Strong`) suffices before and after.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set _root_.MeasureTheory
open scoped ENNReal Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

scoped instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev X := Sobolev 3 R3

/-- During `[0,d/2]`, a finite list of jumps and a force. Add simultaneous
jumps. Force only used in that interval; take any continuous extension. -/
structure Plan (d : ℝ) where
  n : ℕ
  event : Fin n → Icc (0 : ℝ) (d / 2)
  jump : Fin n → X
  solenoidal : ∀ i, Solenoidal (jump i)
  force : ℝ → X
  continuous : Continuous force

/-- L³ plus rescaled L⁴ (sum-space norm), no solenoidal constraint on
the summands. In particular at most the minimum of the two sizes. -/
def price (d : ℝ) (v : X) : ℝ :=
  sInf {c | ∃ f : Leb 3 R3, ∃ g : Leb 4 R3,
    (v : R3 → R3) =ᵐ[volume] (fun x => f x + g x) ∧ c = ‖f‖ + d ^ (1 / 8 : ℝ) * ‖g‖}

namespace Plan
variable {d : ℝ} (P : Plan d)

def charge (rate : X → ℝ) : ℝ :=
  (∑ i, rate (P.jump i)) + ∫ t in (0 : ℝ)..d / 2, rate (P.force t)

/-- Sum-space version. -/
def cost : ℝ := P.charge (price d)

/-- Minimum-of-norms version, with scale `√d`. -/
def budget : ℝ :=
  P.charge fun v => min ‖v.toLp 3‖ ((Real.sqrt d) ^ (1 / 4 : ℝ) * ‖v.toLp 4‖)

def stepped (t : ℝ) : X :=
  ∑ i, if (P.event i).val ≤ t then P.jump i else 0

def injection (t : ℝ) : X :=
  (∑ i, if (P.event i).val ≤ t then HartleySpace.heat (t - (P.event i).val) (P.jump i) else 0) +
    ∫ s in (0 : ℝ)..min t (d / 2), HartleySpace.heat (max (t - s) 0) (HartleySpace.leray (P.force s))

/-- Disturbed piecewise strong solution from `g` through `T` (both endpoints
included; at a jump we report outgoing state). Viscosity one. -/
structure Solves (g : X) (T : ℝ) (u : ℝ → X) : Prop where
  cont : ContinuousOn (u - P.stepped) (Icc 0 T)
  eqn : ∀ t ∈ Icc 0 T, u t = HartleySpace.heat t g + P.injection t -
    ∫ s in (0 : ℝ)..t, HartleySpace.stokes (t - s) (HartleySpace.outer (u s) (u s))

end Plan

open scoped FastSpace

/-- Corollary 7.9. Take `I = k.budget` by `Plan.cost_le_budget`, or even
`I = k.cost`. Take `K = {f}` for the pointwise version. The disturbed
singularity time is `start + d/2 + b.1`. -/
def Stability : Prop :=
  ∀ P : ProfileClass, P.Stable → ∃ ε > 0, ∃ C > 0,
    ∀ K : Set H, IsCompact K → K ⊆ P.basin → ∃ δ > 0,
    ∀ f ∈ K, ∀ a, Tracks (incl f) a →
    ∀ start d : ℝ, a.1 = start + d → 0 < d → d ≤ δ →
    0 ≤ start ∧ (start : EReal) < SobolevSolution.lifespan 1 1 f.val ∧
    ∀ (k : Plan d) (I : ℝ), k.cost ≤ I → I < ε →
      ∃ u, k.Solves (SobolevSolution.solution 1 1 f.val start) (d / 2) u ∧
        (∀ t ∈ Icc (0 : ℝ) (d / 2), Solenoidal (u t)) ∧
        ∃ g : H, g.val = u (d / 2) ∧
        ∃ b ∈ P.settings, Tracks (incl g) b ∧
          SobolevSolution.lifespan 1 1 g.val = b.1 ∧
          (∀ x, SingularSite b.1 x (fun t => SobolevSolution.solution 1 1 g.val t) ↔ x = b.2.1) ∧
          |start + d / 2 + b.1 - a.1| / d + ‖b.2.1 - a.2.1‖ / Real.sqrt d +
            poseDist b.2.2 a.2.2 ≤ C * I

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick
