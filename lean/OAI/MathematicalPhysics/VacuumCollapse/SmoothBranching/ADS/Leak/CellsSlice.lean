module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsAxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph

/-!
# Seam cutter on waves

This operator cuts through a working seam, for use both in working-gradient
bounds and in recovery. We cut in **full** frequency: on the cone this
distinction vs. temporal frequency does not affect any arguments using
power gaps.

For the energy estimate we will also use phase commutation, via
this definition; for the nonlinear comparison the temporal cutting
properties are important.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years RM Ultra Micro Front Action

variable [Request] [Design]

section

variable [Moment] [Tempo] [Horizon]

/-- Low pass on waves, built from local cutters. -/
def combBase (u : Slide) : COp WaveIx WaveIx :=
  ∑ i, film i ⊚ (1 - hicut (seam u (mark i))) ⊚ film i

/-- A reflection-symmetric version. -/
def comb (u : Slide) : COp WaveIx WaveIx :=
  (1 / 2 : ℂ) • (combBase u +
    reflectWave .wall ⊚ combBase u ⊚ reflectWave .wall)

/-- Multiplier for wave energy. -/
def tremor (Q : COp WaveIx WaveIx) : COp WaveIx WaveIx :=
  Complex.I • (senseOp ⊚ clockMul W ⊚ Q ⊚ clockMul W)

end

variable [Scene] [Pace]

class CombAPI [Kit] : Prop where
  /-- Locality and boundedness. -/
  deep [Span] [GoodSpan] (u : Slide) : Deep (comb u)
  steady [Span] [GoodSpan] (u : Slide) : Steady faint 1 (comb u)

  adj [Span] [GoodSpan] (u : Slide) : Ev ((comb u)† = comb u)
  sense [Span] [GoodSpan] (u : Slide) : Ev (senseOp ⊚ comb u = comb u ⊚ senseOp)
  wall [Span] [GoodSpan] (u : Slide) :
    Ev (reflectWave .wall ⊚ comb u = comb u ⊚ reflectWave .wall)

  bar [Span] [GoodSpan] (u : Slide) : Ev (cbarMat (comb u) = comb u)
  cone [Span] [GoodSpan] (u : Slide) :
    Ev (∀ w, ∀ x, Fits 1 x → InCone w x → InCone (w + 0.0001) (comb u x))
  tt [Span] [GoodSpan] (u : Slide) :
    Ev (projectTT ⊚ comb u = comb u ⊚ projectTT)

  /-- Smoothing in a halo. -/
  smooths [Span] [GoodSpan] (u : Slide) {i : HPane} {x : Hy WaveField}
      (hx : OBall coarse 1 x 1) (ha : Around x i) :
    FullBw (seam u (mark i)) (seam u (mark i)) (comb u x)
  kills [Span] [GoodSpan] {u : Slide} {p : Hy ℝ} {i : HPane} {x : Hy WaveField}
      (hb : FullBw p p x) (hp : p ≺[faint] seam u (mark i)) (ha : Around x i) :
    Moot (comb u x - x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
