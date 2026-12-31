module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packet.Recut
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Short
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TheyMeet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Recorder
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize

/-!
# Printing the short-stage seed

Handoff, Paper II A14. We play the resolution-upgraded packets.

* Retime the old packets and upgrade them to the new resolution.
* Assemble the seed record for the short-stage solver, with rigidity.
* Match to the long flight at the level of physical fields.
* Hence get the layer and vacuum laws directly!
* Jet estimates in the far region (for the new seed) from the budgets
  of the long flight, using phase geometry at handoff.

## Long flight packets at upgraded resolution

Handoff to the short stage, Paper II A14. We retime from the Pre tile,
i.e. extend the old solution (agreeing for times in `Keep` and slightly
longer; no equations required outside). Coordinates and units unchanged,
fields still packets. The main point is that strip-coordinate regularity
upgrades to the cap needed in Pre.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Memory Set Filter Topology Packet
open scoped FastPack CylinderEvolution.FastFlight

variable [Scale]

/-!
## Time and cutoffs

We also prepare a temporal cutoff supported where retiming is not yet
active; this will allow us to build inputs for the focusing solver relying
only on estimates inside `Seam`.
-/

section

def Seam (t : 𝓡) : Prop := t < 1.005 * CylinderEvolution.stop

def brake : Brake ‖Dawn‖ := ⟨CylinderEvolution.stop,
    CylinderEvolution.stop_neg, CylinderEvolution.norm_stop⟩

abbrev retime := brake.clock

variable {t : 𝓡}

theorem Seam.eventually (h : Seam t) : ∀ᶠ s in 𝓝 t, Seam s :=
  isOpen_Iio.mem_nhds h

theorem screen_zero (h : ¬ Seam t) : ∀ᶠ u in 𝓝 t, quietBrake.fade u = 0 := by
  have ht : quietBrake.atRest < t :=
    lt_of_lt_of_le (show -(109 * Dawn / 200) < 1.005 * CylinderEvolution.stop by
      rw [CylinderEvolution.stop]; linarith only [dawn_pos]) (le_of_not_gt h)
  exact (lt_mem_nhds ht).mono fun _ k => quietBrake.fade_zero k.le

theorem seam_keep (h : Keep t) : Seam t :=
  by_contra fun nh => one_ne_zero (h.quiet.symm.trans (screen_zero nh).self_of_nhds)

theorem Seam.retime (h : Seam t) : retime t = t := brake.live h.le

theorem norm_retime (ht : t ∈ FocusingFixedPoint.win.tile.dom) : ‖retime t‖ = ‖Dawn‖ :=
  brake.norm_clock (FocusingFixedPoint.norm_time_le ht)

theorem Seam.norm (h : Seam t) (ht : t ∈ FocusingFixedPoint.win.tile.dom) : ‖t‖ = ‖Dawn‖ :=
  h.retime ▸ norm_retime ht

variable [Params] [FarApart]

theorem retime_mem (ht : t ∈ FocusingFixedPoint.win.tile.dom) :
    retime t ∈ CylinderEvolution.win.tile.dom :=
  CylinderEvolution.win.sub
    ⟨(CylinderEvolution.start_lt_overlap.trans CylinderEvolution.overlap_lt_covered).le.trans (by
    rw [← neg_le_neg_iff]
    apply le_of_lt (col_lt (neg_nonneg.mpr CylinderEvolution.covered_neg.le) _)
    rw [norm_neg, norm_neg, norm_retime ht, CylinderEvolution.norm_covered]
    exact CylinderEvolution.duration_large), brake.le t⟩

theorem Seam.mem (h : Seam t) (ht : t ∈ FocusingFixedPoint.win.tile.dom) :
    t ∈ CylinderEvolution.win.tile.dom :=
  h.retime ▸ retime_mem ht

theorem maps_retime : FocusingFixedPoint.win.tile.Maps CylinderEvolution.win.tile retime :=
  .of_cjetMap (fun _ => retime_mem) (brake.reg.mono (subset_univ _))
    (fun _ ht => brake.map (FocusingFixedPoint.norm_time_le ht) (by tfast))

end

/-! ## Retiming in the relevant tiles -/

abbrev slab := FocusingFixedPoint.win.slab

def retZ (x : TZ) : TZ := (retime x.1, x.2)
def retY (x : TZY) : TZY := (retZ x.1, x.2)
def retQ (x : TZYQ) : TZYQ := (retY x.1, x.2)

theorem Seam.retZ {x} (h : Seam x.1) : retZ x = x :=
  Prod.ext h.retime rfl

theorem Seam.retY {x} (h : Seam x.1.1) : retY x = x :=
  Prod.ext h.retZ rfl

theorem Seam.retQ {x} (h : Seam x.1.1.1) : retQ x = x :=
  Prod.ext h.retY rfl

section
variable [Params] [FarApart]

abbrev longThickQ := CylinderEvolution.win.slab.ySlab.prod slab.qBand.tile

theorem maps_retZ : slab.Maps CylinderEvolution.win.slab retZ :=
  maps_retime.comp_fst.prodMk .snd

theorem maps_retSky : slab.sky.Maps CylinderEvolution.win.slab.sky retY :=
  maps_retZ.comp_fst.prodMk .snd

theorem maps_retQ : slab.qSlab.Maps longThickQ retQ :=
  (maps_retZ.comp_fst.prodMk .snd).comp_fst.prodMk .snd

-- Definitional, packaged to avoid kernel comparison of the two cap radii.
omit [Params] [FarApart] in
theorem change_q {a b : Tile TZ} [CellCap a] [CellCap b] :
    (a.ySlab.prod b.qBand.tile).dom = a.qSlab.dom := rfl

theorem mapsTo_retQ : MapsTo retQ slab.qSlab.dom CylinderEvolution.win.slab.qSlab.dom := by
  rw [← change_q (a := CylinderEvolution.win.slab) (b := slab)]
  exact maps_retQ.mapsTo

end

/-! ## Reading the long packets on the new tiles -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] [EmissionCurve]
  (a : Tile X) {b : Tile X} (τ : X → X)

/-- Upgrade certificate for a packet, allowing us to recut and play it. -/
structure Up (f : Packet b) : Prop where
  adapts : Adapts a τ f
  real : star (recut a τ f) = recut a τ f
  periodic : (recut a τ f).ZPeriodic EmissionCurve.per

theorem up {f : Packet b} (hr : star f = f) (hp : f.ZPeriodic EmissionCurve.per)
    (hm : MapsTo τ a.dom b.dom)
    (hper : ∀ x, τ (x + EmissionCurve.per • Frame.ez) = τ x + EmissionCurve.per • Frame.ez)
    (fits : ∀ i, a.Fits (fun x => f i (τ x))) : Up a τ f :=
  let h := Adapts.of_fits fits
  ⟨h, h.real hr, h.periodic hm hper hp⟩

end

variable [Params] [FarApart]

abbrev Sky := Packet slab.sky
abbrev takeZ : CylinderEvolution.Base → FocusingFixedPoint.Sea := recut slab retZ
abbrev takeSky : CylinderEvolution.Sky → Sky := recut slab.sky retY
abbrev takeQ (f : CylinderEvolution.Fleet) :
    FocusingFixedPoint.Bulk := fun b i => recut slab.qSlab retQ (f b i)

/-!
## The `q` cap upgrade

For a layer field we don't have the automatic upgrade as on the base
and sky: the new cap in the strip coordinate is larger. Fortunately,
we also have phase-memory estimates for the relevant fields. On this
time interval these suffice, even after paying for oscillation.
-/

section

variable [EmissionCurve]

abbrev UpZ (f : CylinderEvolution.Base) := Up slab retZ f
abbrev UpSky (f : CylinderEvolution.Sky) := Up slab.sky retY f
abbrev UpQ (f : CylinderEvolution.Fleet) := ∀ b i, Up slab.qSlab retQ (f b i)

variable [EmissionCurve.Props]

theorem up_plain {f m} (h : CylinderEvolution.Plain f m) : UpZ f :=
  up _ _ h.real h.periodic maps_retZ.mapsTo
    (by intro x; ext <;> simp [retZ, Frame.ez_base])
    (fun i => (f i).fits.comp maps_retZ)

theorem up_high {f m} (h : CylinderEvolution.High f m) : UpSky f :=
  up _ _ h.real h.periodic maps_retSky.mapsTo
    (by intro x; ext <;> simp [retY, retZ, Frame.ez_base, Frame.ez_prod])
    (fun i => (f i).fits.comp maps_retSky)

theorem seam_cap {t} (ht : ‖t‖ = ‖Dawn‖) :
    ‖ns (-0.002)‖ * ‖P‖ * CylinderEvolution.chart.S t ≤ ‖K‖⁻¹ := by
  rw [Chart.S, ht]
  change _ * max _ ‖emissionTimescale‖ ≤ _
  tfast

variable [Layout] [LayoutBounds] [Differential]

theorem up_aboard {f m} (h : CylinderEvolution.Aboard CylinderEvolution.whole f m)
    (M : ℝ) (hm : ∀ s, m s ≤ M) :
    UpQ f := by
  intro b i
  refine up _ _ (h.reality b i) (h.periodic b i) mapsTo_retQ
    (by intro x; ext <;> simp [retQ, retY, retZ, Frame.ez_base, Frame.ez_prod]) ?_
  intro j
  refine ⟨(f b i j).reg.comp maps_retQ.reg mapsTo_retQ, M, fun x hx => ?_⟩
  let s : CylinderEvolution.Site := ⟨b, i, (retQ x).1.1, x.1.2, x.2⟩
  have hs := mapsTo_retQ hx
  have hp := h.pays (s := s) ⟨hs.1.1, hs⟩
  have ht : ‖s.pos.1‖ = ‖Dawn‖ := norm_retime hx.1.1.1
  have hj := (hp.sees j).cjet_cap hs.2 (norm_nonneg _) (seam_cap ht)
  refine JetBound.comp ?_ (maps_retQ.cjetMap hx)
  exact hj.mono ((mul_le_of_le_one_right hp.nonneg
    ((CylinderEvolution.chart.key s.atlas s.coord).weight.le j)).trans (hm _))

theorem free_up {l : CylinderEvolution.Launch} (h : l.Good) : UpQ l.free := by
  apply up_aboard h.basis.budget (Real.exp 1e50)
  intro s
  unfold CylinderEvolution.patches
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

end

/-! ## The upgraded story -/

open FiberEquations

abbrev Tale := Story FocusingFixedPoint.Sea FocusingFixedPoint.Bulk
abbrev Weather := Side → Air Sky

namespace FastHandoff

fast_pair 𝓡 Tale

fast_instances Weather [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 Weather _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end FastHandoff

open scoped FastHandoff

variable [Capacity] [CylinderEvolution.Route]

def rawStory (n : Note) : Tale :=
  (CylinderEvolution.orbit n).story.via takeZ takeQ

def rawAir (n : Note) : Weather :=
  fun s => ((CylinderEvolution.orbit n).air s).via takeSky

variable [EmissionCurve]

omit [CylinderEvolution.Route] in
theorem rig_takeQ {f} (hf : RigOn f noteSet) (h : ∀ n ∈ noteSet, UpQ (f n)) :
    RigOn (fun n => takeQ (f n)) noteSet :=
  .pi fun b => .pi fun i =>
    Adapts.rigOn mapsTo_retQ ((hf.apply b).apply i) fun _ hn => (h _ hn b i).adapts

variable [EmissionCurve.Props] [Layout] [LayoutBounds] [CylinderEvolution.Route.Law]

theorem cargoSky {n} (hn : n ∈ noteSet) (s) : Airwise UpSky ((CylinderEvolution.orbit n).air s) :=
  let h := (CylinderEvolution.orbit_good _ hn).air.size s
  ⟨up_high h.φ, up_high h.r, up_high h.z, up_high h.ang⟩

theorem rig_rawAir : RigOn rawAir noteSet := by
  have one {f} (hf : RigOn f noteSet) (h : ∀ n ∈ noteSet, UpSky (f n)) :
      RigOn (fun n => takeSky (f n)) noteSet :=
    Adapts.rigOn maps_retSky.mapsTo hf fun _ hn => (h _ hn).adapts
  refine .pi fun s => ?_
  have h := CylinderEvolution.rig_orbit.snd.fst.apply s
  exact .prodMk (one h.fst (fun _ hn => (cargoSky hn s).φ))
    (.prodMk (one h.snd.fst (fun _ hn => (cargoSky hn s).r))
      (.prodMk (one h.snd.snd.fst (fun _ hn => (cargoSky hn s).z))
        (one h.snd.snd.snd (fun _ hn => (cargoSky hn s).ang))))

variable [Differential] [PagesTheory]

theorem cargo {n} (hn : n ∈ noteSet) : Storywise UpZ UpQ (CylinderEvolution.orbit n).story :=
  (CylinderEvolution.Balance.light (CylinderEvolution.launch_good _ hn)
    (CylinderEvolution.orbit_good _ hn)).imp
    (fun h => up_plain (h.earn 0 (by simp)))
    (fun h => up_aboard (h.earn 0 (by simp)) _ (fun _ => le_rfl))

/-- Across the parameter family the resolution-upgraded fields still
preserve analytic discs: this is checked pointwise. -/
theorem rig_rawStory : RigOn rawStory noteSet := by
  intro _ hf hg
  refine Story.disc_iff.mpr ⟨fun j => ?_, fun j => ?_⟩
  · simp only [rawStory, Story.cell_via]
    have h : RigOn (fun n => (CylinderEvolution.orbit n).story.cell j) noteSet :=
      fun _ pf pg => (Story.disc_iff.mp (CylinderEvolution.rig_orbit.fst pf pg)).1 j
    exact rig_takeQ h (fun _ hn => (cargo hn).cell j) hf hg
  · simp only [rawStory, Story.base_via]
    have h : RigOn (fun n => (CylinderEvolution.orbit n).story.base j) noteSet :=
      fun _ pf pg => (Story.disc_iff.mp (CylinderEvolution.rig_orbit.fst pf pg)).2 j
    exact Adapts.rigOn maps_retZ.mapsTo h (fun _ hn => ((cargo hn).base j).adapts) hf hg

end HarmonicTransfer.CylinderCoordinates

end

/-! ## Compatibility certificate -/

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer.Seed
open Analysis.AsymptoticField FiberEquations Segment

variable [Scale] [Capacity] [Seed] [Params] [FarApart] [CylinderEvolution.Route]

class Seam : Prop where
  area : SameArea pre.keep pre.skin CylinderEvolution.stage
  seam : ∀ n ∈ noteSet, SameStory pre.keep (seed n).story (CylinderEvolution.scroll n).story
  matchAir : ∀ n ∈ noteSet, ∀ i,
    SameAir pre.keep ((seed n).air i) ((CylinderEvolution.scroll n).air i)

export Seam (area seam matchAir)

end HarmonicTransfer.ThroughLayer.Seed

end

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer.SeedPress
open Analysis.AsymptoticField FiberEquations CylinderEvolution Segment CylinderCoordinates
open scoped FastPack FastFlight FastEnds FastHandoff

variable [Scale]

abbrev deck : Deck pre.flimsy FocusingFixedPoint.win.slab where
  base := .fst ..
  θ := .snd ..
  ψ := 0
  dom _ h := h.1
  cap _ h := (pre.flimsy_le h).1
  θ_cap _ h := FocusingFixedPoint.win.slab.hear.θ_cap _ (pre.flimsy_le h)
  ψ_cap v _ := by simp

abbrev rolls : Deck pre.flimsy.qSlab FocusingFixedPoint.win.slab.qSlab :=
  (deck.prod yBand.tile).prod pre.flimsy.qBand.tile

abbrev plate : Deck pre.skin.sky FocusingFixedPoint.win.slab.sky :=
    FocusingFixedPoint.win.slab.hearSky

open ContinuousLinearMap in
def press : FocusingFixedPoint.Bulk →L[𝓒] pre.Bulk :=
  pi fun b => (pi fun i => rolls.play.comp (proj i)).comp (proj b)

variable [Capacity] [Params] [FarApart] [CylinderEvolution.Route]

def pair (n : Note) : SeedPair :=
  ((rawStory n).via deck.play press, fun s => (rawAir n s).via plate.play)

abbrev chosen : Seed := ⟨pair⟩

end HarmonicTransfer.ThroughLayer.SeedPress

end

noncomputable section

namespace HarmonicTransfer.ThroughLayer.SeedPress
open Analysis.AsymptoticField FiberEquations CylinderEvolution Segment CylinderCoordinates
open scoped FastPack FastFlight FastEnds FastHandoff

variable [Scale] [Params] [FarApart]

/-! ## Comparison area -/

abbrev there (x : Face) : Face := (retZ x.1, x.2)

theorem go {x} (hx : x ∈ pre.skin.dom) : there x ∈ stage.dom :=
  ⟨maps_retZ.mapsTo hx.1, trivial⟩

omit [Params] [FarApart] in
theorem fixed {x} (hx : x ∈ pre.keep) : there x = x :=
  Prod.ext (seam_keep hx.2).retZ rfl

theorem area : SameArea pre.keep pre.skin stage where
  isOpen := pre.skin.isOpen.inter (Keep.openSet.preimage continuous_fst.fst)
  left _ hx := hx.1
  right _ hx := fixed hx ▸ go hx.1

open Recorder
open scoped ChamberSolution.FastScroll

theorem area' : SameArea pre.keep stage pre.flimsy :=
  ⟨area.isOpen, area.right, area.left⟩

section
variable [Capacity] [CylinderEvolution.Route]

theorem pair_story (n : Note) :
    (pair n).story = (orbit n).story.via (deck.play <| takeZ ·) (press <| takeQ ·) :=
  rfl

theorem scrollStory (n : Note) :
    (scroll n).story = (orbit n).story.via Recorder.ground Recorder.lane :=
  rfl

end

variable [EmissionCurve] [EmissionCurve.Props]

theorem wallSame {b : Tile Face} [EmissionCurve.Fits b] (h : SameArea pre.keep stage b) :
    SameWall pre.keep wallP (EmissionCurve.surface b) :=
  EmissionCurve.same_surface h.left h.right

/-!
## Upgraded fields play regularly; replay them on the long scroll

Base and layer fields replay through retiming on **all** of Pre (this
will give the small-height bounds for the seed); for the vacuum we only
need replay on the seam.
-/

omit [EmissionCurve.Props] in
private theorem skyOld {f} (h : UpSky f) :
    SameSky pre.keep (plate.play (takeSky f)) (CylinderEvolution.win.slab.hearSky.play f) := by
  intro x hx y hy
  refine plate.play_eq_play CylinderEvolution.win.slab.hearSky (x := (x, y)) (x' := (x, y))
    ⟨hx.1, hy⟩ ⟨area.right hx, hy⟩ rfl rfl ?_
  intro j
  exact (h.adapts.coeff j (x := (x.1, y)) ⟨hx.1.1, hy⟩).trans
    (congrArg _ ((seam_keep hx.2).retY (x := (x.1, y))))

omit [EmissionCurve.Props] in
private theorem toneSky {f} (h : UpSky f) :
    Tone (Face.ea, 0) (plate.play (takeSky f)) :=
  ⟨plate.play_real h.real, plate.play_zPeriodic rfl rfl rfl h.periodic,
    plate.play_trig rfl rfl rfl _⟩

section
variable [Capacity] [CylinderEvolution.Route] [Layout] [LayoutBounds] [Route.Law]

theorem forecast {n} (hn : n ∈ noteSet) (s) :
    SameAir pre.keep ((pair n).air s) ((scroll n).air s) :=
  let h := cargoSky hn s
  ⟨skyOld h.φ, skyOld h.r, skyOld h.z, skyOld h.ang⟩

theorem tune {n} (hn : n ∈ noteSet) : pre.Tuned (pair n).air :=
  fun s =>
    let h := cargoSky hn s
    ⟨toneSky h.φ, toneSky h.r, toneSky h.z, toneSky h.ang⟩

variable [Memory.Differential] [PagesTheory]

theorem rig : RigOn pair noteSet :=
  fun _ hf hg => Disc.prodMk
    (Story.disc_via (deck.play.restrictScalars 𝓡) (press.restrictScalars 𝓡) (rig_rawStory hf hg))
    (Disc.pi fun s => Air.disc_via (plate.play.restrictScalars 𝓡) ((rig_rawAir hf hg).apply s))

theorem tone {n} (hn : n ∈ noteSet) : pre.Toned (pair n).story := by
  rw [pair_story]
  refine .of_all (fun j b i => ?_) (fun j => ?_)
  · have h := (cargo hn).cell j b i
    rw [Story.cell_via]
    exact ⟨rolls.play_real h.real, rolls.play_zPeriodic rfl rfl rfl h.periodic,
      rolls.play_trig rfl rfl rfl _⟩
  · have h := (cargo hn).base j
    rw [Story.base_via]
    exact ⟨deck.play_real h.real, deck.play_zPeriodic rfl rfl rfl h.periodic,
      deck.play_trig rfl rfl rfl _⟩

theorem replayCell {n} (hn : n ∈ noteSet) (j b i) {x} (hx : x ∈ pre.skin.dom)
    {y} (hy : y ∈ yBand.dom) {q} (hq : q ∈ qBand.dom) :
    (pair n).story.cell j b i ((x, y), q) = (scroll n).story.cell j b i ((there x, y), q) := by
  have l : ((x, y), q) ∈ pre.flimsy.qSlab.dom := ⟨⟨hx, hy⟩, hq⟩
  rw [pair_story, scrollStory, Story.cell_via, Story.cell_via]
  have r : ((there x, y), q) ∈ stage.qSlab.dom := ⟨⟨go hx, hy⟩, hq⟩
  -- Factor through the concrete values to speed up definitional equality.
  exact rolls.play_eq_play CylinderEvolution.win.slab.hearQ l r
    (Eq.trans (b := x.2) rfl rfl) (Eq.trans (b := 0) rfl rfl) fun _ =>
    ((cargo hn).cell j b i).adapts.coeff _ (rolls.dom l)

theorem replayBase {n} (hn : n ∈ noteSet) (j) {x} (hx : x ∈ pre.skin.dom) :
    (pair n).story.base j x = (scroll n).story.base j (there x) := by
  rw [pair_story, scrollStory, Story.base_via, Story.base_via]
  exact deck.play_eq_play CylinderEvolution.win.slab.hear hx (go hx) rfl rfl fun _ =>
    ((cargo hn).base j).adapts.coeff _ (deck.dom hx)

theorem news {n} (hn : n ∈ noteSet) :
    SameStory pre.keep (pair n).story (scroll n).story :=
  .of_all (fun j _ hx b i _ hy _ hq => by rw [replayCell hn _ b i hx.1 hy hq, fixed hx])
    (fun j _ hx => by rw [replayBase hn _ hx.1, fixed hx])

attribute [local instance] chosen

public theorem seam : Seed.Seam :=
  ⟨area, fun _ => news, fun _ => forecast⟩

/-!
## The handoff satisfies the equations

Rather than check equations for upgraded packets, we inherit the laws
for played fields from the existing flight scroll on the area of coincidence.
-/

section

variable {n : Note} (hn : n ∈ noteSet)
include hn

omit [Memory.Differential] in
theorem vacuum : pre.Clear pre.keep (pair n).air :=
  fun s => area.symm.vacuum (wallSame area.symm) (forecast hn s).symm
    ((Recorder.vacuum ((orbit_good _ hn).solution.vacuum s)).mono area.right)

theorem dry : pre.Dry pre.keep (pair n).story :=
  have z {f g} (hf : SameLayer pre.keep f (lane g)) (hg : g = 0) :
      pre.page.Layer pre.keep f 0 := by
    rw [hg, map_zero] at hf
    exact fun x hx b i y hy q hq => hf x hx b i y hy q hq
  let h := (orbit_good _ hn).solution
  ⟨z (news hn).film.w h.dry, z (news hn).thread.wq h.dryThread⟩

variable [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [Route.Weight]

theorem sound : (scroll n).Sound n.stress :=
  (orbit_good n hn).sound (launch_good n hn) (weight_eq hn)

theorem low : pre.Low (pair n).story where
  bulk := by
    refine lt_of_le_of_lt ?_ ((sound hn).height.trans (by trop []))
    refine pi_norm_mono fun b => pi_norm_mono fun i => TrigonometricField.norm_le ?_
    rintro ⟨⟨x, y⟩, q⟩ ⟨⟨hx, hy⟩, hq⟩
    exact (congrArg norm (replayCell hn .h b i hx hy hq)).trans_le
      (TrigonometricField.norm_apply_le _ _)
  rim s :=
    lt_of_le_of_lt (TrigonometricField.norm_le fun _ hx =>
      (congrArg norm (replayBase hn (.h s) hx)).trans_le
        (TrigonometricField.norm_apply_le _ _)) ((sound hn).rim s)

theorem laws : pre.Plays pre.keep (cord n.stress) (pair n).story := by
  have wt : SameLayer pre.keep (scroll n).coeff (pre.weight (cord n.stress)) := by
    intro x hx b i y hy q hq
    rw [(sound hn).coefficient b i (s := ((x, y), q)) ⟨⟨area.right hx, hy⟩, hq⟩,
      pre.weight_apply _ _ _ (x := ((x, y), q)) ⟨⟨hx.1, hy⟩, hq⟩, cord_apply _ _ _ hq]
    rfl
  exact area'.laws (wallSame area') (news hn).symm wt ((sound hn).laws.mono area.right)

theorem touch (s) : pre.Touch pre.keep (pair n).story (pair n).air s :=
  area'.traces (wallSame area') ((news hn).symm.rim s)
    ((forecast hn s).symm.trans (weaken_same_air area.left _)) ((sound hn).rim s) ((low hn).rim s)
      (((sound hn).traces s).mono area.right)

end

end

/-!
## Matching layer quantities to those on the long-flight packet stage

To state this we compare after play; then estimates on those packets
will give jet estimates on the corresponding quantities of the seed.
-/

def Track (f : Fleet) (g : pre.Bulk) := SameLayer pre.keep g (lane f)

namespace Track

section
omit [EmissionCurve] [EmissionCurve.Props]
variable {f f'} {g g'}

theorem sub (h : Track f g) (h' : Track f' g') : Track (f - f') (g - g') := by
  unfold Track
  rw [map_sub]
  exact fun x hx b i y hy q hq => congrArg₂ (· - ·) (h x hx b i y hy q hq) (h' x hx b i y hy q hq)

theorem one : Track 1 1 := by
  have l : lane 1 = 1 := funext fun _ => funext fun _ => CylinderEvolution.win.slab.hearQ.play_one
  unfold Track
  rw [l]
  exact fun _ _ _ _ _ _ _ _ => rfl

theorem mul (h : Track f g) (h' : Track f' g') : Track (f * f') (g * g') := by
  have l : lane (f * f') = lane f * lane f' :=
    funext fun b => funext fun i => CylinderEvolution.win.slab.hearQ.play_mul (f b i) (f' b i)
  unfold Track
  rw [l]
  exact fun x hx b i y hy q hq => congrArg₂ (· * ·) (h x hx b i y hy q hq) (h' x hx b i y hy q hq)

end

omit [EmissionCurve] [EmissionCurve.Props] in
theorem cruise [Layout] [LayoutBounds] [PagesTheory] [Memory.Differential] :
    Track CylinderEvolution.cruise pre.cruise :=
  fun x hx b i y hy q hq =>
    (pre.cruise_apply b i (x := ((x, y), q)) ⟨⟨hx.1, hy⟩, hq⟩).trans
      (Steering.cruise_site b i (x := ((x, y), q)) ⟨⟨area.right hx, hy⟩, hq⟩).symm

theorem radius [PagesTheory] : Track (CylinderEvolution.page.lift wall.R)
    (pre.page.lift pre.weakSurface.R) := by
  intro x hx b i y hy q hq
  refine (pre.page.lev_lift _ b i hx.1 hy hq).trans ?_
  refine ((wallSame area').R _ hx).symm.trans ?_
  refine Eq.trans ?_ (lane_read _ _ (area.right hx) b i y hy q hq)
  rw [CylinderEvolution.page.lev_lift (x := pull.map x) _ _ _ (area.right hx).1 hy hq]
  exact (wallRel.R _ (area.right hx)).symm

end Track

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem pos {z : 𝓒} {r : 𝓡} (hr : 0 < r) (h : ‖r • z - 1‖ < 1) :
    0 < cre z := by
  have l := cre_unit_pos h
  rw [map_smul, smul_eq_mul] at l
  exact pos_of_mul_pos_right l hr.le

/-!
## Estimates for the short-stage seed

In the far region the phase-memory condition implies plain box estimates
(as the local memory-ray phase is itself far). Passing these through play
and across the resolution upgrade gives us the required local jets.
-/

open Memory

variable {x : Face}

section
omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

theorem time (hx : x ∈ pre.keep) : ‖x.1.1‖ = ‖Dawn‖ :=
  hx.2.norm_eq (s := pre) hx.1.1.1

theorem angle {v} (hv : v ∈ seamDirs x) : ‖v.2‖ ≤ 1 :=
  hv.2.2.trans (by trop [])

private theorem z : ‖(0 : 𝓡)‖ ≤ 1 := by simp

end

theorem direction (hx : x ∈ pre.keep) {v} (hv : v ∈ seamDirs x) :
    v.1 ∈ chart.dir x.1 := by
  rw [mem_dir (area.right hx).1, Prod.norm_def, stretch, time hx]
  exact max_le hv.1 hv.2.1

theorem base {f a} {g : pre.Ground} (sync : Same pre.keep g (ground f))
    (h : Plain f a) (hx : x ∈ pre.keep) :
    JetBound (seamDirs x) g x (a x.1) := by
  have w := area.right hx
  have p := h.pays w.1
  refine (listening.playJet (f := f) (fun _ v => direction hx v) (fun _ => angle)
    (fun _ _ => z) w (p.cjet_any (chart.dir_zero _))).congr ?_
  filter_upwards [area.isOpen.mem_nhds hx] with v hv using sync _ hv

theorem sky {f a} {g : TrigonometricField pre.skin.sky} (sync : SameSky pre.keep g (high f))
    (h : High f a) (M) (hm : ∀ x ∈ pre.keep, a x.1 ≤ M) :
    pre.OnSky pre.keep seamDirs g M := by
  intro x hx y hy
  have w := area.right hx
  have p := h.pays (x := (x.1, y)) ⟨w.1, hy⟩
  refine JetBound.mono ?_ (hm x hx)
  refine (CylinderEvolution.win.slab.hearSky.playJet (f := f) (D' := skyDir x.1)
    (fun d v => ⟨direction hx (v := d.1) v.1, v.2⟩) (fun d v => angle (v := d.1) v.1)
    (fun _ _ => z) ⟨w, hy⟩
    (p.cjet_any ⟨chart.dir_zero _, Column.heightTile.zero_mem_cap⟩)).congr ?_
  filter_upwards [(area.isOpen.prod Column.heightTile.isOpen).mem_nhds
      (x := (x, y)) ⟨hx, hy⟩] with v hv using sync _ hv.1 _ hv.2

abbrev region := pre.keep ∩ pre.zone Far

structure Remote (s : Site) : Prop where
  valid : s.Valid
  far : Far s.pos.2
  time : ‖s.pos.1‖ = ‖Dawn‖

namespace Remote
variable {s : Site} (r : Remote s)
include r

theorem afar : ‖P‖ * chart.S s.pos.1 < ‖chart.bar s.pos.2‖ := by
  rw [chart_S r.valid.1.1, r.time]
  exact lt_of_lt_of_le (by trop []) (show scalePowerNorm 0.097 ≤ _ from r.far)

theorem away [Layout] [LayoutBounds] : ¬ Localized s :=
  fun h => (show ‖L0‖ ^ 2 < scalePowerNorm 0.097 by trop []).not_ge
    ((show scalePowerNorm 0.097 ≤ _ from r.far).trans
      ((chart.afar s.atlas (x := s.coord) r.valid.2.2 r.afar).trans h.2))

end Remote

/-- Transfer far estimates to the seed. -/
theorem onLane [Layout] [LayoutBounds] [Differential] {f g} (sync : Track f g) {m : TZ → ℝ}
    (h : ∀ s : Site, Remote s →
      Packet.Pays (chart.key s.atlas s.coord) (f s.b s.i) (m s.pos)) :
    pre.OnLane region seamDirs g (fun x => m x.1) := by
  intro x hx b i y hy q hq
  have w := area.right hx.1
  let s : Site := ⟨b, i, x.1, y, q⟩
  have r : Remote s := ⟨⟨w.1, ⟨w.1, hy⟩, hq⟩, hx.2.2, time hx.1⟩
  have p := (h s r).afar r.afar
  refine JetBound.congr (CylinderEvolution.win.slab.hearQ.playJet
    (f := f b i) (D' := chart.dirQ s.coord)
    (x := ((x, y), q))
    ?_ (fun d v => angle (v := d.1.1) v.1.1) (fun _ _ => z) ⟨⟨w, hy⟩, hq⟩
    (p.cjet_any (chart.dirQ_zero _))) ?_
  · intro d v
    have qcap : ‖ns (-0.002)‖ ≤ ‖B‖⁻¹ := by trop []
    exact ⟨⟨direction hx.1 (v := d.1.1) v.1.1, v.1.2⟩, le_trans v.2 qcap⟩
  · filter_upwards [((area.isOpen.prod yBand.tile.isOpen).prod qBand.tile.isOpen).mem_nhds
      (x := ((x, y), q)) ⟨⟨hx.1, hy⟩, hq⟩] with v hv
    exact sync _ hv.1.1 b i _ hv.1.2 _ hv.2

private theorem decayLane [Layout] [LayoutBounds] [Differential] {f g} {a b} (sync : Track f g)
    (h : Aboard whole f (fun s => decay a s.pos))
    (hab : ‖Dawn‖ ^ (-a) ≤ b) :
    pre.OnLane region seamDirs g (fun _ => b) :=
  onLane sync (m := fun _ => b) (fun _ r => (h.pays r.valid).mono (by rwa [decay, r.time]))

/-!
## Putting the estimates together
-/

variable [Capacity] [CylinderEvolution.Route] [Layout] [LayoutBounds] [Route.Law]
variable [Memory.Differential] [PagesTheory]

abbrev testK (n) := pre.page.lift pre.weakSurface.R * (pair n).story.thread.k - 1

theorem track_k {n} (hn : n ∈ noteSet) :
    Track (CylinderEvolution.page.lift wall.R * (orbit n).story.thread.k - 1) (testK n) :=
  (Track.radius.mul (news hn).thread.k).sub Track.one

theorem k {n} (hn : n ∈ noteSet) (b i) {x} (hx : x ∈ pre.keep)
    {y} (hy : y ∈ yBand.dom) {q} (hq : q ∈ qBand.dom) :
    0 < cre ((pair n).story.thread.k b i ((x, y), q)) := by
  have e : (pre.page.lift pre.weakSurface.R) b i ((x, y), q) = (EmissionCurve.r (Frame.z x) : 𝓒) :=
    (pre.page.lev_lift _ b i hx.1 hy hq).trans ((EmissionCurve.stamp_R pre.flimsy).apply hx.1)
  refine pos (EmissionCurve.r_pos (Frame.z x)) ?_
  rw [Algebra.smul_def, ← e]
  change ‖testK n b i ((x, y), q)‖ < 1
  rw [track_k hn x hx b i y hy q hq]
  let s : Site := ⟨b, i, x.1, y, q⟩
  have w := area.right hx
  have h : s.Valid := ⟨w.1, ⟨w.1, hy⟩, hq⟩
  refine (CylinderEvolution.win.slab.hearQ.norm_play_apply_le (x := ((x, y), q)) ⟨⟨w, hy⟩, hq⟩
    ((orbit_good n hn).film.k.pays h).norm).trans_lt ?_
  trop [lower_x h.1]

variable {n} (hn : n ∈ noteSet)
include hn

theorem mass :
    pre.OnLane region seamDirs (pair n).story.film.m (fun _ => scalePowerNorm (-100)) := by
  refine onLane (f := (orbit n).story.film.m) (news hn).film.m (m := fun _ => _) (fun s r => ?_)
  have u := (orbit_good n hn).film.m.pays r.valid
  have l := (launch_good n hn).basis.budget.pays r.valid
  have v := u.add l
  rw [Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at v
  refine v.mono ?_
  rw [strayMass, patches, patches, ite_eq_right r.away, ite_eq_right r.away]
  exact max_le (by trop []) (Real.exp_nonneg _)

theorem near : pre.StartSmall region seamDirs (pair n).story := by
  have a := news hn
  have h := (orbit_good n hn).film
  refine ⟨decayLane (Track.sub a.film.u Track.cruise) h.u (by trop []), ?_, mass hn,
    decayLane a.thread.wx h.wx (by trop []),
    decayLane (Track.sub a.thread.wa Track.one) h.wa (by trop []),
    decayLane (track_k hn) h.k (by trop []), fun s => ?_⟩
  · refine onLane (m := fun x => cost (-1.6) / CylinderEvolution.rad x) (f := (orbit n).story.film.v)
      a.film.v (fun s r => (h.v.pays r.valid).mono ?_)
    rw [decay, r.time]
    trop [show 1 ≤ CylinderEvolution.rad s.pos from EmissionCurve.one_le_r _]
  · have sync : Same pre.keep ((pair n).story.rim s).h
        (ground ((orbit n).story.rim s).h) := by
      cases s
      · exact a.inner.h
      · exact a.outer.h
    exact fun x hx => (base sync (h.height s) hx.1).mono (by rw [decay, time hx.1]; trop [])

omit [Differential] [PagesTheory] in
theorem small : pre.AirSmall pre.keep seamDirs (pair n).air (cost (-1.86)) :=
  fun s =>
    let a := forecast hn s
    let h := (orbit_good n hn).air.size s
    have p : ∀ x ∈ pre.keep, potential x.1 ≤ cost (-1.86) := by
      intro x hx
      rw [potential, decay, time hx]
      trop []
    have v : ∀ x ∈ pre.keep, decay 1.87 x.1 ≤ cost (-1.86) := by
      intro x hx
      rw [decay, time hx]
      trop []
    ⟨sky a.φ h.φ _ p, sky a.r h.r _ v, sky a.z h.z _ v, sky a.ang h.ang _ v⟩

attribute [local instance] chosen

omit hn in
public theorem law [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [Route.Weight] : Seed.Law := by
  refine ⟨?_, rig, fun _ h b i _ hx ht => k h b i ⟨hx.1.1, ht⟩ hx.1.2 hx.2⟩
  intro n hn
  exact ⟨cord_valid ((show n.OK from hn).call.request.stress),
    tone hn, tune hn, low hn, dry hn, laws hn, vacuum hn, touch hn, near hn, small hn⟩

end HarmonicTransfer.ThroughLayer.SeedPress

end

end OAI.MathematicalPhysics.NavierStokes
