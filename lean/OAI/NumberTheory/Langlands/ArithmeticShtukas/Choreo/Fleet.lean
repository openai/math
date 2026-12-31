module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Roll.Bag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Player

/-!
# The deterministic Era ground order
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

set_option autoImplicit false
open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Mountain Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]
variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

abbrev Tune.player (g : Tune l a) (X : g.pair.fx → ℚ) (Y : g.pair.fy → ℚ) :=
  g.thermo X Y S.clock.totalDim

namespace Episode

variable (e : Episode l a V) (u : Hut s o l)

abbrev Streets := ∀ i, ((u.years e.width) i).bench.S.Routes

abbrev crew (r : e.Streets u) :
    Crew B.N.op ((B.script S o.sys).theme (StageIdx J)) :=
  ⟨u.years e.width, u.buttons e.width, r⟩

variable {u} (D : Daylight S) {x : Tape u.plate v} (sx : x.Slot H) (g : Tune l a)

abbrev order (r : e.Streets u) :
    RowBids (Worth.Mask S) (e.crew u r) (diagonal V) (e.headliner u) :=
  fun i => Roll.bids (fun j => e.book D sx g j i) g.w

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
