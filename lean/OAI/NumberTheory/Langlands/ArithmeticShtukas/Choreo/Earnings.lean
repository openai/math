module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Anchor

/-!
# Year station issuance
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

namespace Applause

variable (app : Applause D u sx d) (air : e.OnAir D g) (red : g.Red V e.T e.t X Y)
include app air

lemma ready :
    ∀ᶠ i in V.f,
      Ready frame (u.buttons (fun _ => e.W i)) (fun _ => S.clock.totalDim) g.pair (e.bill u i) :=
  ((app.encore air (show (0:ℚ)<1 from by decide)).royalty air).mono fun _ h => h.ready

include red

lemma motor : (g.player X Y).Motor S g.w := by
  obtain ⟨i,b,p,_⟩ := (app.earned air red).exists
  exact ⟨p.weathered.ready,
    fun k => air.sky.order.domain.pos.trans (air.sky.speed_lower k)⟩

open Episode

lemma charter (r : e.Streets u) :
    ∀ᶠ i in V.f, ∀ τ : Mountain.Task (Worth.Mask S), τ.Priced S →
      (g.player X Y).Charter ((e.crew u r).p.pull ((diagonal V).piece i))
        (fun _ => S.clock.totalDim) (e.order D sx g r i τ) τ := by
  filter_upwards [app.earned air red] with i hi
  obtain ⟨b,p,_⟩ := hi
  rw [b.order sx]
  exact p.charter

lemma afloat (r : e.Streets u) :
    ∀ᶠ i in V.f,
      (g.player X Y).Afloat S ((e.crew u r).pull ((diagonal V).piece i))
        frame (e.bill u i) (e.order D sx g r i) (g.card.meter g.D) := by
  filter_upwards [app.earned air red] with i hi
  obtain ⟨b,p,q⟩ := hi
  rw [b.order sx]
  exact fun τ u => ⟨(p.charter τ u).alpine, (q (b.streets sx r)).right τ u⟩

end Applause

omit [TravelKit] [Serre.Available] [GenericKit] [VelocityKit] in
lemma Episode.OnAir.meter {p : Nat.Primes} {l : S.Scope p}
    {e : Episode l a V} {g : Tune l a} (air : e.OnAir D g) :
    (g.card.meter g.D).OK :=
  letI := air.sky.panels
  air.sky.order.meter (Finset.sum_pos (fun k _ => air.sky.dim k) Finset.univ_nonempty)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
