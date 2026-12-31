module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Player
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Weathered

/-!
# Playing in the sun

Weather eligibility on static grounds; even one aperture's reunion
suffices for the poses, not yet the whole payroll pack.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]

variable {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}

/-- Ground sample station prizes. At low thresholds. -/
abbrev Episode.Ground.Bounty {u : Hut s o l} {x : Tape u.plate v} {D : Daylight S}
    {e : Episode l a V} {g : Tune l a} {i : J}
    (b : e.Ground D g i) (sx : x.Slot H) (j : ℚ) :=
  let m := e.bill u i
  let t := m.station frame
  let r := b.sheet sx j
  let y := u.years fun _ => e.W i
  let earns F := Recipe.Bountiful (t g.pair.face) (y.viewer m) r (g.strait j).Wide (t F)
  earns g.pair.fx ∧ earns g.pair.fy

structure StagePass (D : Daylight S) (u : Hut s o l) {x : Tape u.plate v}
    (sx : x.Slot H) : Prop where
  encore : Encore D u sx
  bounty {a : S.QuakeShape} {J : Type} {V : UFrame J} {e : Episode l a V} {g j} :
    e.OnAir D g → 0 < j → ∀ (i : J) (b : e.Ground D g i), b.Bounty sx j

variable {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H} {D : Daylight S}
  {e : Episode l a V} {g : Tune l a} {j : ℚ}
  {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}

theorem Episode.Reunion.weather (p : e.Reunion D sx g j)
    (w : e.OnAir D g) (red : g.Red V e.T e.t X Y) :
    ∀ᶠ i in V.f, ∃ b : e.Ground D g i,
      (b.persona sx).Weathered g.D (g.thermo X Y S.clock.totalDim) := by
  filter_upwards [w.ground, w.sky.sunny_red_next red] with i b h
  exact ⟨b, w.valid.ci, (p.paid i b).playing, rfl, rfl, rfl, w.sky.order, h, red.rational⟩

theorem Encore.weather (p : Encore D u sx)
    (w : e.OnAir D g) (red : g.Red V e.T e.t X Y) :
    ∀ᶠ i in V.f, ∃ b : e.Ground D g i,
      (b.persona sx).Weathered g.D (g.thermo X Y S.clock.totalDim) :=
  (p w one_pos).weather w red

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
