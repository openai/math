module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsMemo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFloor

/-!
# Plateau estimates for leakage

Compare ADS, Y Leak: the variational multiplier work and the
through/above-seam bounds. The contracts here concern the pair on
a reversal trajectory. `Memo` measures success of leakage recovery
on a sliced field.

* `Wager`: a fixed floor has been reached in the leakage score.
  `Report`: consequences for local representatives and seams.
* In particular, when testing below the seam we may use sliced
  fields in the nonlinear part of the gradient; purely elliptic
  tests above the seam also have a small response in the weak norm.
* `Tilt`: from a current memo, we may read the nonlinear multiplier
  work using the sliced pair, instead of the original one.

There are powers to spare; it's convenient to report these bounds
with a common gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Years Action Front Ultra RM Micro

variable [Request] [Design]

/-- Gain rate used in plateau estimates. -/
def credit [Moment] : ℝ := N ^ (-kap / 2)

variable [Scene] [Pace]
variable [Dial] [Fleet] [Kit] [RawKit] [Stage] [Null.Tie] [Meter]
  [Vessel] [Bench] [Cargo] [Tow]

section

variable [Voyage] [Shot] [Span]

/-- The fixed floor of the bootstrap argument. -/
structure Wager (f : Hy ℝ) : Prop where
  pos : Ev (0 < f)
  poly : f ≐[coarse] 1
  low : f ≲[faint] m ^ ((Years.D : ℝ) ^ 30)
  score_le : score pairX ≲[faint] f

/-- A representative in the boot bandwidth. Both the sliced and
original fields are close in a few conormal derivatives; the error is
small enough that even its square with some losses is below floor.
We package a budget `g` to use for either error. -/
structure Preview (f : Hy ℝ) (i : HPane) (u : Slide) (g : Hy ℝ)
    (z : Hy RunField) : Prop where
  around : Around z i
  aligned : Ev (Aligned 0.04 z)
  bw : Bw (bootL (mark i)) (bootP (mark i)) z
  cap : DNorm z ≲[faint] brim (mark i)
  original : MotifOver 6 faint g (Wide i pairX - z)
  sliced : MotifOver 6 faint g (Wide i (slice u pairX) - z)
  pos : Ev (0 < g)
  poly : g ≐[coarse] 1
  small : g ≲[faint] P (mark i) ^ (-100000 : ℝ)
  close : W (mark i) * g ≲[faint] N ^ (-eps)
  square : W (mark i) * g ^ 2 ≲[faint] f * P (mark i) ^ (-100000 : ℝ)

/-- Field sliced at the seam, and its tests. -/
structure Report (f : Hy ℝ) (u : Slide) : Prop where
  aligned : Ev (Aligned 0.02 (slice u pairX))
  motif : Motif 8 (slice u pairX)
  cap (i : HPane) :
    DNorm (Wide i (slice u pairX)) ≲[faint] brim (mark i)
  dim (i : HPane) :
    Dim (seam u (mark i)) (Wide i (slice u pairX))

  loud (i : HPane) :
    Loud (seam u (mark i)) (Wide i (pairX - slice u pairX))
  tail (i : HPane) :
    W (mark i) * weakSize (Wide i (pairX - slice u pairX)) ≲[faint] f
  preview {i : HPane} (hi : Significant i) :
    ∃ (g : Hy ℝ) (z : Hy RunField), Preview f i u g z

  /-- Comparison through any slightly lower seam. -/
  below {i : HPane} {v : Slide} {t : Hy RunField}
      (hv : v < u) (hp : Prepared i v t) (hb : DNorm t ≲[faint] 1) :
    W (mark i) * ‖gForce rawF pairX t - gForce rawF (slice u pairX) t‖ ≲[faint] credit * f

  /-- Perturbative tail in the elliptic test. -/
  above {i : HPane} {t : Hy EllField} (hm : Motif 8 t)
      (hn : Near t i) (hl : Loud (seam u (mark i)) t)
      (hb : OBall faint (temp 0.5) t 1) :
    W (mark i) * ‖gForce rawF pairX (ellPart† t)‖ ≲[faint] credit * f

/-- Bill during iteration (still above the floor). -/
structure Tab (f r : Hy ℝ) : Prop where
  pos : Ev (0 < r)
  poly : r ≐[coarse] 1
  floor : f ≲[faint] r
  memo : Memo pairX r

/-- The multiplier work can be read from below the seam.
Tools to read that work as tests are included here. -/
structure Tilt (r : Hy ℝ) (u a : Slide)
    (Q : Hy (COp WaveIx WaveIx)) : Prop where
  /-- Apply to use the original equation. -/
  motif : Motif 8 (rock Q pairX)
  still :
    Ev ((cbra (ellPart (rock Q pairX)) (ellFlip (ellPart pairX))).re = 0)
  wave :
    Ev (cbar (wavePart (rock Q pairX)) = tremor Q (wavePart pairX))
  wave_sliced :
    Ev (cbar (wavePart (rock Q (slice u pairX))) =
      tremor Q (wavePart (slice u pairX)))

  /-- Test properties for sliced work. -/
  ready (i : HPane) (a' : Slide) (hs : a' < a) :
    ProbeReady i a' u (pane i (rock Q (slice u pairX)))
  cost {i : HPane} (hi : Significant i) :
    DNorm (pane i (rock Q (slice u pairX))) ≲[faint] W (mark i) * r
  gone {i : HPane} (hi : ¬ Significant i) :
    Moot (pane i (rock Q (slice u pairX)))

  /-- Plateau comparison. -/
  variation :
    ‖gForce rawF pairX (rock Q pairX) -
      gForce rawF (slice u pairX) (rock Q (slice u pairX))‖ ≲[faint] credit * r ^ 2

end

class TailAPI : Prop where
  report [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
      {f : Hy ℝ} (hf : Wager f) (u : Slide) :
    Report f u
  tilt [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
      {f r : Hy ℝ} (hf : Wager f) (ht : Tab f r) (u : Slide)
      {a : Slide} {Q : Hy (COp WaveIx WaveIx)} (hq : WaveOK none a Q) :
    Tilt r u a Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
