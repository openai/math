module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Motor.Run
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Earnings

/-!
# Paying all Era travelers at the final stop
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

open Iris Clearance Latitude
variable [TravelKit]
variable {D : Daylight S} {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H} {d : Dealer S}
  {e : Episode l a V} {g : Tune l a}
  {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}

namespace Episode

abbrev list (e : Episode l a V) (u : Hut s o l) (g : Tune l a) (m) :
    Roll S (u.years e.width) (stage V) m :=
  fun j => e.low u g j m

omit [TravelKit] in
lemma list_anchor (whole : ∀ j, 0 < j → e.Whole u g j)
    {deck m} (a : e.Open u.rush g deck m) :
    (g.player X Y).Anchor (u.years e.width) (stage V) (u.buttons e.width) m (e.list u g m) :=
  ⟨(Whole.low (whole 1 (by decide)) a).ready,
    fun j pos => (Whole.low (whole j pos) a).active⟩

omit [TravelKit] in
lemma Reunion.fees (air : e.OnAir D g) {j} (re : e.Reunion D sx g j)
    (whole : e.Whole u g j) :
    Fees (diagonal V) g.pair.face (g.strait j).Wide
      (e.list u g (e.headliner u) j) (e.book D sx g j) := by
  refine ⟨_, (fun i q => Almanac.budget ((g.dial j).price (e.T i) q)),
    (whole.low re.canon).good, ?_, ?_⟩
  · exact (re.royalty air).mono fun _ h => h.good
  · intro q qs _ h z
    refine (air.sky.tendsto_price j ?_).mul_const _
    intro a _
    exact Rat.continuous_coe_real.continuousAt.tendsto.comp (tendsto_pi_nhds.mp h.tendsto a)

end Episode

open Episode

lemma Applause.downhill (app : Applause D u sx d)
    (air : e.OnAir D g) (red : g.Red V e.T e.t X Y)
    (whole : ∀ j, 0 < j → e.Whole u g j)
    (r : e.Streets u)
    (fx : (u.years e.width).Choir (diagonal V) (u.buttons e.width)
      (fun _ => S.clock.totalDim) g.pair.fx (e.headliner u))
    (fy : (u.years e.width).Choir (diagonal V) (u.buttons e.width)
      (fun _ => S.clock.totalDim) g.pair.fy (e.headliner u)) :
    (g.player X Y).Passage S (.scan (e.crew u r) (diagonal V) (e.headliner u))
      ((e.list u g (e.headliner u)).bids g.w) (e.order D sx g r) := by
  have canon := (app.encore air (show (0:ℚ)<1 from by decide)).canon
  exact (app.motor air red).scan (n := e.headliner u) (e.crew u r) (diagonal V)
    (fun i j => e.book D sx g j i)
    (list_anchor whole canon)
    (fun τ s => (app.charter air red r).mono fun _ h => h τ s)
    air.ci Function.bijective_id fx fy
    (fun j t => Whole.sings (whole j t) (app.encore air t))
    (fun j t => (app.encore air t).fees air (whole j t))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
