module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsAxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit

/-!
# The transported high-pass: contracts

The estimates of the ADS energy argument (Y setup) are made with a
monotone wave high-pass. See `CommAPI` below. These are operator
specifications; in particular the filter does not depend on an
individual solution or right hand side. We allow:

* Medium isotropic scales.
* High isotropic scales.
* The pair of scales for leakage (the angular threshold far lower than
  the ordinary one).

Each is a sliding family: for any one choice of slide we can still
move both thresholds up or down by powers. Any two slides are separated
by powers.

We give a little more than a monotonicity estimate; for instance,
the *low* pass (one minus the high pass) produces fields of specified
bandwidth. Compare `Fine` and `FullBw`.

The positive commutator is for the signed operator (`opHeart`) and not
yet weighted in time. Its estimate here is purely an error bound on
the bad part; the positive energy gain comes in when one also includes
the time weight.

One feature of the proof is to generate the filter using a resolvent,
to avoid needing any kind of second-microlocal symbol calculus in which
to construct the filter or commute it with errors at high accuracy.
The symbolic transport here only needs *ordinary* calculus and a
dissipative metric on a space of generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Years Action Front RM Micro

/-- Sign-diagonal part of `opPi`, signed. -/
def opHeart [KitPt] : COp WaveIx WaveIx :=
  (0.5 : ℝ) • (senseOp ⊚ opPi + opPi ⊚ senseOp)

/-- The derivative on operators, in backward time. -/
def thrust [KitPt] (Q : COp WaveIx WaveIx) : COp WaveIx WaveIx :=
  (-Complex.I) • (opHeart ⊚ Q - Q ⊚ opHeart)

variable [Request] [Design] [Scene] [Pace] [Kit]

section

variable [Span]

/-- Wave high-pass: basic specifications. -/
structure WaveOK (s : SeasonSlot) (a : Slide)
    (Q : Hy (COp WaveIx WaveIx)) : Prop where
  adj : Ev (Q† = Q)
  ob (k : ℕ) : OMB faint (full k) (full k) Q 1
  deep : Deep Q
  comm_S : Ev (senseOp ⊚ Q = Q ⊚ senseOp)
  Xbound {x : Hy Wave} (hx : Full x) :
    X opPath (Q x) ≲[faint] X opPath x
  smooths {i : HPane} {x : Hy Wave}
    (hx : Full x) (hb : OBall coarse 1 x 1) (ha : Around x i) :
    Fine s a i (x - Q x)
  kills {i : HPane} {x : Hy Wave} {a' : Slide}
    (h : a' < a) (hx : Fine s a' i x) (ha : Around x i) :
    Moot (Q x)

/-- Energy and commutator specifications. -/
structure WaveComm [Press] (s : SeasonSlot)
    (Q : Hy (COp WaveIx WaveIx)) : Prop where
  qpos {x : Hy Wave} (hx : Ev (Fits 1 x)) :
    Ev (wnorm 1 (Q x) ^ 2 ≤ (pair x (Q x)).re)
  comm_hinge : OMB faint 1 1 (clockMul hinge ⊚ Q - Q ⊚ clockMul hinge) toll
  bound {x y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x (thrust Q y)‖ ≲[faint]
      wnorm 1 x * wnorm 1 y + toll * X opPath x * X opPath y
  positive {x : Hy Wave} (hx : Full x) :
    max 0 (pair x (thrust Q x)).re ≲[faint]
      toll * X opPath x ^ 2 + wnorm 1 (clockMul shield x) ^ 2
  /-- In the medium case the application can instead exploit separation:
  the phase operates on much higher frequencies. -/
  phase (hs : s ≠ some .medium) {v : Hy Veil} (hb : Veil.Basic (@v))
    (hp : Veil.Placed (@v)) (hr : Veil.Scalar (@v))
    {x y : Hy Wave} (hx : Full x) (hy : Full y) :
    ‖pair x ((let V := coneBump 0.45 0.6 ⊚ v.op ⊚ coneBump 0.45 0.6
              V ⊚ Q - Q ⊚ V) y)‖ ≲[faint] toll * X opPath x * X opPath y

end

variable [Press]

/-- There are transported wave high-pass filters. -/
class CommAPI : Prop where
  wave [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    ∃ Q : Hy (COp WaveIx WaveIx), WaveOK s a Q ∧ WaveComm s Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
