module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Responds

/-!
# Ground year authorization for Era travel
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
open Cache
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

/-- Post-encore standing at terminal years. -/
structure Applause (D : Daylight S) (u : Hut s o l) {x : Tape u.plate v} (sx : x.Slot H)
    (d : Iris.Dealer S) : Prop where
  encore : Encore D u sx
  earned {a : S.QuakeShape} {J : Type} {V : UFrame J} {e : Episode l a V} {g X Y} :
    e.OnAir D g → g.Red V e.T e.t X Y →
      ∀ᶠ i in V.f, ∃ b : e.Ground D g i,
        (b.persona sx).Standing g.D (g.player X Y) ∧
          ∀ r, (b.persona sx).Responds d g.D (g.player X Y) r

omit [VelocityKit] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI] in
lemma Episode.Ground.order {e : Episode l a V} {g : Tune l a} {D : Daylight S}
    {u : Hut s o l} {x : Tape u.plate v} (sx : x.Slot H) {i : J} (b : e.Ground D g i)
    (r : e.Streets u) :
    e.order D sx g r i = (b.persona sx).grant := by
  funext τ
  exact congrArg (fun f => Grant.mk f (τ.rate S 0 g.w)) (b.book sx τ.a)

abbrev Episode.Ground.streets {e : Episode l a V} {g : Tune l a} {D : Daylight S}
    {u : Hut s o l} {x : Tape u.plate v} (sx : x.Slot H) {i : J} (b : e.Ground D g i)
    (r : e.Streets u) : (sx.booth b.wide).Streets :=
  ((e.crew u r).pull ((diagonal V).piece i)).streets

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
