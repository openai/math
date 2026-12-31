module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Airplay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.OnAir.Soundcheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Dividend
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Annual

/-!
# Headlining an actual installation

We use:
* a warm rig;
* actual high activation on all dials (`Reign`);
* actual era shows on static grounds at high;
* intrinsic anchor and shining there.

This yields stage passes for the rig. No additional weather
eligibility on static grounds is required to issue passes:
aperture positivity and geometry are enough at every one.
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

open Oasis

variable {e : Episode l a V} {D : Daylight S} {g : Tune l a}
  {j : ℚ}

section Static
variable {u : Hut s o l} {x : Tape u.plate v} {sx : x.Slot H}

namespace Episode.Ground
variable {i : J} (b : e.Ground D g i)

/-- High sticker endorsement and primitive mintage. -/
structure Lighting (sx : x.Slot H) (j : ℚ) : Prop where
  shines : b.Shines sx j
  anchor : Quest.Anchor (b.persona sx).cab
  shows : e.Singing u i g j (ink (e.artist u i g) (b.sheet sx j))

variable {b}

lemma Lighting.bloom (pos : 0 < j) (p : b.Lighting sx j) :
    Quest.Bloom (g.strait j) (e.bill u i) (b.sheet sx j) (S.clock.totalDim + 1) := by
  have pose : ∀ q, (g.strait j).Wide q → (b.persona sx).site.F.White q →
      Quest.BoothWide (b.persona sx).site (g.dial j).lo j q :=
    fun q w _ =>
      let h := ((Tune.strait_wide_iff b.pair j q).mp w).2
      ⟨h.1.le, h.2.le⟩
  have mint := p.anchor p.shines (b.outlook.opens pos).clear pos pose
  exact ⟨b.live p.shines pos, mint false, mint true⟩

end Episode.Ground
end Static

variable {N : Rig s o l} {x : Tape N.hut.plate v} {sx : x.Slot H} {k : Gears}

namespace Episode

lemma Ground.Lighting.pays (warm : N.hut.plate.Warm ⟨S.clock.totalDim, k⟩)
    (h : Reign D N (g.dial j))
    (pos : 0 < j) {i} {b : e.Ground D g i} (p : b.Lighting sx j) :
    b.Paid sx j := by
  have run : Running frame (fun _ => e.W i) := .of_forall fun _ => b.wide
  exact ⟨b.playing warm sx, p.shines,
    ((h.gate.opens (b.licensed warm pos)).festival run).ready,
    b.good p.shines pos, b.live p.shines pos, p.shows⟩

end Episode

variable [Theme.GrowLaw] [Coast] [Solver] [Quest.StoryKit] [Quest.KitFlow] [Bonanza]

namespace Episode

lemma headline (movie : Movie s)
    (warm : N.hut.plate.Warm ⟨S.clock.totalDim, k⟩)
    (w : e.OnAir D g) (pos : 0 < j)
    (h : Reign D N (g.dial j))
    (lit : ∀ i (b : e.Ground D g i), b.Lighting sx j) :
    e.Reunion D sx g j := by
  have paid : ∀ i (b : e.Ground D g i), b.Paid sx j :=
    fun i b => (lit i b).pays warm h pos
  have roy : ∀ᶠ i in V.f, e.Royalty N.hut i g j (e.book D sx g j i) := by
    filter_upwards [w.ground] with i b
    rw [b.book]
    exact (paid i b).pay
  have bloom : ∀ᶠ i in V.f,
      Quest.Bloom (g.strait j) (e.bill N.hut i) (e.book D sx g j i) (S.clock.totalDim + 1) := by
    filter_upwards [w.ground] with i b
    rw [b.book]
    exact (lit i b).bloom pos
  exact reunion w pos warm (w.rehearsal pos h warm movie) paid
    (w.dialogue movie roy) (prompt w pos roy bloom)

end Episode

/-- Passes everywhere and at all apertures. -/
theorem marquee (movie : Movie s)
    (warm : N.hut.plate.Warm ⟨S.clock.totalDim, k⟩)
    (reign : ∀ {a} (g : Dial l a), Reign D N g)
    (lit : ∀ {a J} {V : UFrame J} {e : Episode l a V} {g j}, 0 < j →
      ∀ i (b : e.Ground D g i), b.Lighting sx j) :
    StagePass D N.hut sx where
  encore := fun w pos => Episode.headline movie warm w pos (reign _) (lit pos)
  bounty w pos i b :=
    have m := lit pos i b
    Quest.KitFlow.bounty (m.pays warm (reign _) pos).pay.ready (w.sky.sound pos) (m.bloom pos)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
