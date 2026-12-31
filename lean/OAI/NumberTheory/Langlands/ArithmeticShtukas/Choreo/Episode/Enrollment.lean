module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Era
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Anchor

/-!
# Requesting appointment from Episode geometry and KH motions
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

variable {R₀ : Theme I} {U : UFrame I} {c : Crew B.N.op R₀}
  {e : Episode l a V} {u : Hut s o l} {g : Tune l a} {D : Daylight S}
  {b : U.Branch (stage V)} {σ : Shift c.years b (u.years e.width)}
  {β : TempoBand U} {A : R₀.Patch}

namespace Episode

/-- Client hypothesis for travel between the entry station and Era years.

`p` is the entry pack; it will need `p.Ok` with shape `e.f` to purchase
travel. Supplies Era geometry, anchoring KH at the station, and KH motion
for the entrance leg into an arbitrary Episode-open stage station on
the rolled deck (when issued Air). Independent of aperture masks, team
street choices at the Era stage, and ray choices. -/
structure Enrollment (e : Episode l a V) (D : Daylight S) (u : Hut s o l) (g : Tune l a)
    (c : Crew B.N.op R₀) (σ : Shift c.years b (u.years e.width))
    (β : TempoBand U) (A : R₀.Patch)
    (p : Pack R₀ U) (z : Roll S c.years U p.m) : Prop where
  onAir : e.OnAir D g
  era : e.Era u c σ β A g
  whole (j) : 0 < j → e.Whole u g j
  ready : Ready U c.p (fun _ => S.clock.totalDim) g.pair p.m
  active (j) : 0 < j → Tide.Active (g.strait j) p.m (z j)
  enter (j) : 0 < j → ∀ n,
    e.Open u.rush g (p.deck.play b.playback) n →
    σ.Air c.p (u.buttons e.width) (fun _ => S.clock.totalDim) g.pair.face p.m n 1 →
    ∀ r, e.Low u g j n r →
      (∀ᶠ i in U.f, ∀ h, ((σ.calendar.scope p.m n).foot i h).lens.Closed) ∧
      ∀ plug : (σ.calendar.harbor g.pair.face p.m n).Plugged,
        Tide.Cross plug (g.strait j).Wide (z j) r

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
