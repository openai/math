module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors

/-!
# The low kernel for the soft force

Compare ADS Xray (effective action and soft radiation). The kernel is
to be tested on the rays of the density model, and returns a component
of the force in the pair system in weak form. Only a low range of
exchange scales is used here.

We also give per-event kernels, as used in critical estimates. An event
is a dyad and tile, including a possible reflection:

* `current`: tests an input state via its connection
* `response`: the correction field for a unit ray source
* `probe`: current applied after dyadic projection, plus coupling
  to the correction via the raw Hessian.

They include the weight and smoothed sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years Action
open scoped Matrix

structure Event where
  k : ℝ
  tile : Tile
  flip : Bool

/-- Data determining the kernel. We'll also compare with an
empty-background version. -/
structure RayBG where
  solder : ESU → Mat 4 4
  hessian : COp Ix.State Ix.State

def RayBG.actual [StagePt] [KitPt] : RayBG :=
  ⟨bothSolder pump, opK⟩

def RayBG.metric (b : RayBG) (y : ESU) : Mat 4 4 :=
  solderMetric (b.solder y)

def RayBG.dir (b : RayBG) (y : ESU) (a : S2) : V 4 :=
  rootRay (b.metric y) .pos a.val

def RayBG.cov (b : RayBG) (y : ESU) (a : S2) : V 4 :=
  rootCov (b.metric y) .pos a.val

namespace Event

def turn (e : Event) (y : ESU) : ESU :=
  if e.flip then ESU.mirror y else y

def turnAngle (e : Event) (y : ESU) (a : S2) : S2 :=
  if e.flip then sph.toSph (Reflection.rot y.2 *ᵥ a.val) else a

def turnRaw (e : Event) (x : RawField) : RawField :=
  if e.flip then reflectState .wall x else x

def center (e : Event) : ESU := e.turn e.tile.center

def weight [Horizon] (e : Event) (y : ESU) : ℝ :=
  e.tile.weight (e.turn y)

variable [Request] [Design] [Moment]
variable [Horizon] [RawKit] [TieSym]

def current (e : Event) (b : RayBG) (y : ESU) (a : S2) (v : RawField) : ℂ :=
  (e.weight y * smoothSign e.k y) •
    (jLow (b.solder y) (b.dir y a) ⬝ᵥ toFn (projectConn v) y)

def response (e : Event) (b : RayBG) (y : ESU) (a : S2) : RawField :=
  let x := e.turn y
  (e.weight y * smoothSign e.k x) •
    e.turnRaw (rayTie e.tile e.k (b.solder x) x (b.cov x (e.turnAngle y a)))

def probe (e : Event) (b : RayBG) (y : ESU) (a : S2) (v : RawField) : ℂ :=
  e.current b y a (cut e.k v) + cbra (e.response b y a) (b.hessian v)

attribute [irreducible] current response

end Event

def testMirror (x : RunField) : RunField :=
  (2 : ℂ)⁻¹ • (x + reflectRun .wall x)

variable [Request] [Design]

def lowRadius [Moment] : ℝ := N ^ (zed / 500)

variable [Scene] [Mosaic] [UIdx]

/-- All events. -/
def events : Finset Event := by
  classical
  exact dyads.biUnion fun k => ((tiles k) ×ˢ Finset.univ).image fun sf => ⟨k, sf.1, sf.2⟩

variable [TieSym] [RawKit] [Horizon]

def lowProbe (b : RayBG) (y : ESU) (a : S2) (v : RawField) : ℂ :=
  ∑ e ∈ events with e.k ≤ lowRadius, e.probe b y a v

/-- Low kernel in pair variables. -/
def lowKern [KitPt] [StagePt] (x : RunField) (y : ESU) (a : S2) : ℂ :=
  lowProbe .actual y a (injectPair (testMirror x))

attribute [irreducible] lowProbe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
