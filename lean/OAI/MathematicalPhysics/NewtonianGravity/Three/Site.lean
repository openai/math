module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final NC Filter

/-- Isolated part of a terminal. -/
structure TerminalSite (D : Dim) where
  plant : Plant D.d
  /-- Installation depth at each size index. -/
  depth : ℕ → ℕ
  /-- Terminal legs, exit (true) sending and entrance (false) receiving. -/
  leg : Side → SyncBranch D.d
  /-- Designated positions in wide bands of seats. -/
  band : Side → Rn D.d
  /-- Radius of a usable patch at each access. -/
  rad : Access D.d → ℝ

namespace TerminalSite

variable {D : Dim} (t : TerminalSite D) (a : Access D.d) (n : ℕ)

/-- Depth scale. -/
def τ : ℝ := t.plant.τ (t.depth n)

/-- Installed spin. -/
abbrev j := t.plant.p.1

/-- Column including leg and continuation. -/
def trip : Trip D.d :=
  (t.plant.reach a.recv (t.leg a.out) (t.depth n)).concat a.recv
    (Trip.oriented a.recv (t.plant.seat a.recv 0) (Anchor.base _ a.chart.cut) [a.atom])

/-- Arrow for this column (W to hyperbolic chart). Includes all gauge shifts. -/
def wing : Arr D.d := (t.trip a n).map a.recv

/-- Input in W, given `(params, (u,X))` where u is level-wide and X is root-narrow. -/
def start (x : Loc D.d) : Loc D.d :=
  (x.1, (t.leg a.out).word.act (x.2.1, t.τ n • x.2.2))

/-- Labels and Λ (turn from level longitude to ray), via the actual isolated column.
Argument: `(params, (u,X))` as for `start`. -/
def read (x : Loc D.d) : HyperLabel D.d × ℝ :=
  let A := t.wing a n
  let z := t.start a n x
  (a.chart.label (A.eval z), A.yaw (epochPrim D.d) z + a.chart.yaw (A.eval z))

/-- Corresponding limiting plaque reading (labels only). -/
def plaque (x : Loc D.d) : HyperLabel D.d :=
  a.limit t.plant (x.1, 0, x.2.2)

/-- Centering of the patch. -/
def center : Loc D.d := (t.plant.p, t.band a.out, a.X)

def patch : Set (Loc D.d) :=
  Metric.closedBall (t.center a) (t.rad a)

/-- Continued readings are available and estimated on a fixed ball in `(params, (u,X))`.
The finite and limiting labels agree up to a depth-power error through two derivatives.
Λ may be large, but its exponent is taken extremely small compared with A. -/
structure PatchSpec (k : Knobs) : Prop where
  pos : 0 < t.rad a
  axis : a.Regular t.plant → ∃ i, a.Axis t.plant i
  continued : ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
    x.1 ∈ t.plant.patch ∧
      (x.2.1, t.τ n • x.2.2) ∈ t.plant.band (t.leg a.out) (t.depth n) ∧
      (t.trip a n).Hit a.recv (t.start a n x) ((t.wing a n).eval (t.start a n x)) ∧
      (t.wing a n).eval (t.start a n x) ∈ a.chart.source
  plaque : ∃ C : ℝ, ∀ x ∈ t.patch a, CBound 2 (t.plaque a) x C
  close : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
    CBound 2 (fun y => (t.read a n y).1 - t.plaque a y) x (C * t.τ n)
  turn : ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
    CBound 2 (fun y => (t.read a n y).2) x (scaleL n ^ (0.0001 * k.A))
  read {ι : Type} {C : Ctx ι} {n : ι → ℕ} {x : ι → Loc D.d} :
    Runs .nc C n → C.Poly n → RunsR .nc C x → Tendsto n C.l atTop →
    (∀ᶠ i in C.l, x i ∈ t.patch a) →
    RunsR .nc C (fun i => t.read a (n i) (x i))

/-- Specifications of a terminal site (in addition to general properties of the
installation). The terminal leg is for a pure translation of position, so uses
the same longitude gauge: that of the work chart at the level. -/
structure Spec (S : Setup D) (k : Knobs) : Prop where
  mass : t.plant.p.2 = S.w.1
  depth : ∃ C : ℝ, ∀ᶠ n in atTop, t.τ n ∈
    Set.Icc (scaleL n ^ (-k.b)) (C * scaleL n ^ (-k.b))
  leg (out) : t.leg out ∈ t.plant.legs (!out)
  band (out) : (t.band out, 0) ∈ (t.leg out).dom
  translation (out) : ∃ v, ∀ z : PC D.d,
    (t.leg out).word.act z = (z.1 + v, z.2) ∧ (t.leg out).word.K z = 0
  access : ∀ a : Access D.d, a.Valid t.plant → t.PatchSpec a k

end TerminalSite
end OAI.MathematicalPhysics.NewtonianGravity.Three
