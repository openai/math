module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold

/-!
# Daily conditions in the AdS iteration

A `Stage` has a copy of the incoming checkpoint seed, at a zoom
appropriate to the current scale. Some residual conditions pass at
checkpoint precision.

Here we introduce a `Day`: a stage to which we add some fields. These
new fields are used as the fixed background for a whole stage of
activations, in particular for high-frequency analysis. They include:

* wall and metric fields with **exact** equations on a wall collar;
* **exact** pencils, to give the characteristic geometry;
* catalysts for waves to activate at the current and next stage.

`Day.Sound` collects some useful hypotheses on the data. Further
conditions are acquired via `DayEstablished`, allowing us to work
with suitably late and geometrically good stages.

We also collect a few claims useful in the passage from stage to day.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Stage

variable [Zoom] (s : Stage)

abbrev booth : Booth K := s.seed.toBooth

/-- Working aperture parameter. -/
def ret : K := s.e + s.slide/4

/-- Some low bounds with margins useful at daybreak. -/
structure Likely : Prop where
  tiny : s.booth.Tiny
  slack : s.booth.slack ≤ (1/10)^1000
  poised : Poised s.booth s.seed.g (-1/8) (s.booth.slack ^ 8)
  fair : Fair s.booth s.seed.pen (-1/8) (s.booth.slack ^ 8)

/-- Low control for the optics. -/
def Hues : Prop :=
  Prism s.booth s.seed.a (-1/8) (s.booth.slack ^ 6)

/-- Some conditions on the compact metric. -/
structure Cloth (g : KV 4 → Sq 4 K) : Prop where
  symm (x : KV 4) : (g x).IsSymm
  stored : Stored 0 (σG/100) s.booth.spacePer g
  near (x : KV 4) : Price (1.8 * s.k) (g x - s.seed.g x)

/-- Claim that we can get the working pencils, given the compact
metric and the checkpoint pencil at weak-checkpoint score. -/
def Repair : Prop :=
  ∀ ⦃g⦄, s.Cloth g →
    ScoreP s.booth s.seed.g s.seed.pen s.e
      (Price (Check.penPrice false 1 s.k)) (Price (Check.penPrice false 1 s.k)) →
    ∃ f : Fleet K, Ground s.booth g f s.ret ∧ f.base.Near s.seed.pen (0.27 * s.k / HG)

end Stage

/-! ## Days -/

structure Day [Zoom] extends Stage where
  g : KV 4 → Sq 4 K
  y : KV 4 → Paint K
  fleet : Fleet K
  now : Catalyst K
  soon : Catalyst K
  /-- Next stage's height. -/
  height : ℕ

namespace Day

variable [Zoom]

/-- A collar much wider than Yard. -/
def hall : Set (KV 4) :=
  {x | |z x| ≤ mon (σG/200)}

variable (d : Day)

abbrev pencil : Pencil K := d.fleet.base

/-- A unit cost for small losses. -/
def tickCost : ℝ := d.k / 1000000000000

structure Sound : Prop where
  good : d.toStage.Good
  ground : Ground d.booth d.g d.fleet d.ret
  hues : d.toStage.Hues
  g_near (x : KV 4) : Price (1.8 * d.k) (d.g x - d.seed.g x)
  stored : Stored 0 (σG/100) d.booth.spacePer d.y
  skew (x : KV 4) : Drum.skew (d.y x) = d.y x
  wave : ∀ x ∈ hall, d.seed.drum.wave d.seed.ink d.y x = 0
  fabric : ∀ x ∈ hall, d.g x = d.seed.drum.fabric d.y x
  cauchy : ∀ x, z x = 0 → d.seed.drum.CauchyAt d.seed.charge d.seed.pot d.y x
  vac : ∀ x ∈ hall, WAction.B omega d.g x = 0
  ein : ∀ x ∈ d.booth.Ice d.ret, Price d.k (WAction.B omega d.g x)
  opt : ∀ x ∈ d.booth.Reel d.ret, Price d.k (d.booth.kl d.g d.seed.a d.seed.hi x)
  now : d.now.Good 1
  sharp : d.now.Sharp d.booth.slack
  soon : d.soon.Good HG
  le_height : d.k ≤ d.height
  height_le : d.height ≤ d.k + 1

variable {d}

theorem Sound.cloth (h : d.Sound) : d.toStage.Cloth d.g :=
  ⟨h.ground.symm, h.ground.stored, h.g_near⟩

theorem Sound.fleet (h : d.Sound) : Fleet.OK d.booth d.g d.fleet d.ret (σG/2) :=
  h.ground.fleet

end Day

/-! ## Established claims -/

abbrev DayClaim : Type := ∀ [Zoom], Day → Prop

/-- Push a claim on days to one on stages. -/
def withDay (P : DayClaim) : StageClaim :=
  fun s => ∀ d : Day, d.toStage = s → d.Sound → P d

variable [Zoom]

def DayEstablished (m : Model) (P : DayClaim) : Prop :=
  Established m (withDay P)

namespace DayEstablished

variable {m : Model} {P Q : DayClaim}

theorem toStage (h : DayEstablished m P) : Established m (withDay P) := h

theorem of_all (h : ∀ [Zoom] (d : Day), d.Sound → P d) : DayEstablished m P :=
  Established.of_all fun _ _ d _ hd => h d hd

theorem of_stage {R : StageClaim} (h : Established m R) :
    DayEstablished m (fun d => R d.toStage) :=
  h.mp (by rintro _ s _ h d rfl _; exact h)

theorem height (n : ℕ) : DayEstablished m (fun d => n ≤ d.k) :=
  of_stage (.height n)

theorem high (c : ℝ) : DayEstablished m (fun d => c ≤ d.k) :=
  of_stage (.high c)

theorem mp (h : DayEstablished m P) (next : ∀ [Zoom] (d : Day), d.Sound → P d → Q d) :
    DayEstablished m Q :=
  h.toStage.mp fun _ _ hp d e hd => next d hd (hp d e hd)

theorem and (h : DayEstablished m P) (h' : DayEstablished m Q) :
    DayEstablished m (fun d => P d ∧ Q d) :=
  (h.toStage.and h'.toStage).mp fun _ _ hp d e hd => ⟨hp.1 d e hd, hp.2 d e hd⟩

theorem assumeAlso (h : DayEstablished m P)
    (h' : DayEstablished m (fun d => P d → Q d)) : DayEstablished m Q :=
  (h.and h').mp fun _ _ hg => hg.2 hg.1

end DayEstablished

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
