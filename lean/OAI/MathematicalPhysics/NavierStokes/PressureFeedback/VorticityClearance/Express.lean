module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PathStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Replay a purchase through the leg service

Short claims with a sealed launch (Paper III RX; comparison mechanism
throughout `RX.e5`). We have a single stage badge:

* match test at all these depths;
* disk studio, with a core still contained in the active region;
* sharper cap studio with only active lanes.

An issued pass can thus replay each gate on **both** studios. Note
the badge is used after phases are taken; we don't need its wave
features.

Here:

* `Booth` step, doesn't require the pass itself.
* `Express` step for passes.
* `Arcade.Replay` step, using short piece hop results.

-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback
open BufferedCylinder (Day Hall Signal)
open scoped FastCol

open WindingPlacement LaunchLabels LayerMatching Filter
open HarmonicTransfer (FarApart)

local notation "soil" => Address.disk ∩ active

section
variable [Scale] [p : Params]

wvariable Booth

theorem front_soil : front ⊆ soil :=
  inter_subset_inter_left _ Booth.disk

omit [BufferedCylinder.Hall] [Encore] [Booth] in
theorem Seal.support {π} (h : Seal π) : Holds sparkCore π := h.curl

theorem Seal.holds {π} (h : Seal π) : Holds front π :=
  h.support.mono Booth.spark.sub

theorem Seal.valid {π} (h : Seal π) : Holds workspace π :=
  h.holds.mono inter_subset_left

end

namespace Arcade
open PortEnvironment

section
variable [Scale] [p : Params] [BufferedCylinder.Day] [Act] [Address]
variable [ReferenceMotion.Plate]

/-- Stage badge through both studios. -/
def card : SupplementaryPaths.Badge where
  d := Real.exp rNeck
  H := waxX
  g := p.B 299
  p := p.B 490
  S := soil
  K := waxCore

theorem depth [FarApart] : waxZ ≤ card.d ^ 2 := by tfast

theorem depth_i [BufferedCylinder.Hall] [Encore] [WindingPlacement.Interlude] [Depth₂]
    {i : ℕ} (hi : i ≤ t2.m) : card.d ≤ R₂ i :=
  Depth₂.endR.ge.trans (Depth₂.gear.anti hi)

theorem price [FarApart] (ins : MovingDomain.Inset soil waxCore) : Studio.Price card where
  g := rfl
  lower := by tfast
  upper := by tfast
  pays := by unfold Studio.Pays; tfast
  inset := ins

theorem base [Material.Farm] [FarApart] {π} (h : Seal π) : card.Base π :=
  ⟨h.reg, h.inside, fun x => (h.jet x).mono_set (fun _ v =>
    ⟨v.1, v.2.trans (inv_anti₀ (by tfast) depth)⟩)⟩

end

theorem booth :
    WStep (ReferenceMotion.Plate.OnScreen FarApart AddressOK Studio.Issued Depth₂ YardLaws ArcOK)
      (: Booth) := by
  filter_upwards
  intros
  have ins := WindingPlacement.inset_core Shelf.inset
  have wax := ins.right (inter_subset_inter_right _ lantern_core)
  exact {
    wax := wax
    spark := (WindingPlacement.inset_core (YardLaws.margin (by norm_num) (by norm_num))).right
      (inter_subset_inter_right _ lantern_core)
    disk := Shelf.yard8.trans Shelf.sub
    front_open := (YardLaws.region _).inter (cars_active ▸ cars_open _)
    pattern := fun h _ hi =>
      ((Studio.Issued.focus.costs (price wax)).pattern (base h)).mono (depth_i hi)
  }

end Arcade

/-!
## Stitching the express track

Through the neck. A valid pass assembles immediately on active
lanes, giving through every launch the same replay candidate
and hence supporting the full deployment.

Three parts:

* Local-time Euler helpers.
* Restricted patches (before rear handoff).
* Invoke short-path purchase comparison; pay stamps and plot
  preservation.
-/

section
open Repinning WindingPlacement Filter

/-! ### Pieces without reference to a launch -/

section
variable [Scale]

structure Forward (U : Set 𝓡) (Ω K : Set AsymptoticVector3)
    (Y : SupplementaryPaths.Motion) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  euler : MovingDomain.Euler (U ×ˢ Ω) (U ×ˢ K) Y (recv H Y) 0
  size : ∀ q ∈ U ×ˢ Ω, ‖Y q‖ ≤ 1

namespace Forward

variable {U V W : Set 𝓡} {Ω K : Set AsymptoticVector3} {Y Z : SupplementaryPaths.Motion}
  {H J : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {τ : 𝓡}
    {g : AsymptoticVector3 → AsymptoticVector3} {π : AsymptoticVector3 → 𝓡}

theorem of_run (h : LaunchedMotion U Ω K τ g π Y H 0) : Forward U Ω K Y H :=
  ⟨h.euler, h.size⟩

theorem glue (o : OpenRep Ω) (t : OpenRep U)
    {ι : Type} [Finite ι] (w : ι → Set 𝓡) (c : U ⊆ ⋃ i, w i)
    (g : ∀ i, Forward (w i) Ω K Y H) :
    Forward U Ω K Y H where
  euler := euler_glue o t w c (fun i => (g i).euler)
  size q p := by
    obtain ⟨i, h⟩ := mem_iUnion.mp (c p.1)
    exact (g i).size q ⟨h, p.2⟩

theorem two (o : OpenRep Ω) (t : OpenRep U)
    (c : U ⊆ V ∪ W) (v : Forward V Ω K Y H) (w : Forward W Ω K Y H) :
    Forward U Ω K Y H := by
  apply glue o t (fun b : Bool => if b then W else V)
  · intro _ hu
    exact mem_iUnion.mpr (Or.elim (c hu) (fun a => ⟨false, a⟩) (fun a => ⟨true, a⟩))
  · exact Bool.rec v w

theorem patch (h : Forward U Ω K Y H)
    (o : OpenRep Ω) (t : OpenRep V) (s : V ⊆ U)
    (y : EqOn Z Y (V ×ˢ Ω)) (j : EqOn J H V) :
    Forward V Ω K Z J where
  euler := euler_on h.euler o s t y
    (fun _ p => by rw [recv, recv, y p, j p.1]) (fun _ _ => rfl)
  size q p := (y p).symm ▸ h.size q ⟨s p.1, p.2⟩

theorem start (h : Forward V Ω K Z J) (t : OpenRep V)
    (r : LaunchedMotion U Ω K τ g π Y H 0) (s : U ⊆ V) (y : EqOn Z Y (U ×ˢ Ω)) :
    LaunchedMotion V Ω K τ g π Z J 0 :=
  r.relaunch t (s r.start) (fun _ p => y ⟨p.1.1, p.2⟩) h.euler h.size

end Forward
end

/-! ### Through the neck -/

section
variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]

def lap (i j : ℕ) := passage.patch i j ∩ Sloop.half

theorem pair_in_piece {i} (hi : i < t2.m) : (LaunchDepth.Track.pairBand t2) i ⊆ Sloop.piece i :=
  (Sloop.piece_pair hi).symm.subset

theorem Lap.op (i j) : OpenRep (lap i j) :=
  (passage.open_patch _ _).inter (openRep_thicken_Iic (Real.exp_pos _) _)

section
wvariable Itinerary

namespace Lap

variable {i j : ℕ}

theorem self (hi : i ≤ t2.m) : lap i i = Sloop.piece i := by
  rw [lap, Roll.self, ← Itinerary.piece_eq hi]

theorem sub (ij : i ≤ j) (hj : j ≤ t2.m) : lap i j ⊆ fore i :=
  inter_subset_inter_left _ (Itinerary.route_ok.patch_screen ij hj)

theorem row (hj : j ≤ t2.m) : lap i j ⊆ Sloop.piece j :=
  (inter_subset_inter_left _ Roll.patch_piece).trans (Itinerary.piece_eq hj).symm.subset

theorem cover (hi : i ≤ t2.m) : fore i ⊆ ⋃ j : Icc i t2.m, lap i j := by
  intro t ht
  obtain ⟨j, ij, jm, h⟩ := Itinerary.route_ok.cover hi ht.1
  exact mem_iUnion.mpr ⟨⟨j, ij, jm⟩, h, ht.2⟩

theorem own (hi : i ≤ t2.m) : Sloop.piece i ⊆ fore i :=
  (self hi).symm.subset.trans (sub le_rfl hi)

end Lap

theorem Spans.lap {x} (h : Spans x) {i j} (ij : i ≤ j) (hj : j ≤ t2.m) :
    EqOn (x.shorter t2 i) (breeze j) (lap i j) :=
  ((h.wake.patch Itinerary.route_ok ij hj).mono inter_subset_left).trans
    ((h.row hj).mono (Lap.row hj))

wvariable HarmonicTransfer.FarApart Material.Farm LaunchLabels.Address

theorem fore_batch {i} (hi : i ≤ t2.m) {Y : SupplementaryPaths.Motion}
    {Z : ℕ → SupplementaryPaths.Motion} {A : ℝ}
    (eq : ∀ {j}, i ≤ j → j ≤ t2.m → EqOn Y (Z j) (lap i j ×ˢ front))
    (cold : ∀ {j}, j ≤ t2.m → Batched (Sloop.piece j ×ˢ workspace) (Z j) A) :
    Batched (fore i ×ˢ front) Y A where
  stable {t s x} h d := by
    obtain ⟨⟨j, ij, hj⟩, w⟩ := mem_iUnion.mp (Lap.cover hi h.1)
    have z := (cold hj).stable ⟨Lap.row hj w, h.2.1⟩ d
    have u := Lap.own hj z.1
    exact ⟨Lap.sub ij hj ⟨Roll.patch_local w.1 u.1.1 (d.trans_lt (by tfast)), u.2⟩, h.2⟩
  jet {t x} h := by
    obtain ⟨⟨j, ij, hj⟩, w⟩ := mem_iUnion.mp (Lap.cover hi h.1)
    exact ((cold hj).jet ⟨Lap.row hj w, h.2.1⟩).congr
      (mem_of_superset ((Lap.op i j).isOpen.mem_nhds w) fun _ hs => eq ij hj ⟨hs, h.2⟩)

end

/-! ### Matching -/

wvariable Sloop.Almanac VorticityPreparation.LaunchDepth.Cabinet
  ReferenceMotion.Plate Material.Farm LaunchLabels.Address

namespace Pass.Valid

variable {r : Pass} (v : r.Valid) {i j : ℕ}
include v

theorem hop {U} (hi : i ≤ t2.m) (o : OpenRep U)
    (s : U ⊆ Sloop.piece i) (st : t2.start i ∈ U) (e : U ⊆ (LaunchDepth.Track.early t2)) :
    Hop t2 i U workspace sparkCore gate₂ r.π (r.row i) :=
  (v.row hi).run.restrictTime s o st (fun _ _ => rfl)
    (fun _ ht => congrArg VJet.ceval (Sloop.Almanac.cmd_short i (e ht)).symm)
    (fun _ _ => rfl)

/-- Working on front preserves emission: all spin is inside. -/
theorem trim [Booth] (hi : i ≤ t2.m) :
    LaunchedMotion (Sloop.piece i) front sparkCore (t2.start i) (gate₂ i) r.π (r.row i) (breeze i) 0 ∧
    EqOn (aura front (r.row i)) (aura workspace (r.row i)) (Sloop.piece i) :=
  (v.row hi).run.trim (Sloop.Almanac.ord hi)
    inter_subset_left Booth.front_open Booth.spark v.seal.support

wvariable Itinerary

theorem short (hi : i ≤ t2.m) :
    Hop t2 i (LaunchDepth.Track.shortBand t2 i) workspace sparkCore gate₂ r.π (r.row i) :=
  let r := Itinerary.route_ok.route
  v.hop hi (LaunchDepth.Track.open_shortBand t2 i)
    (Sloop.Almanac.short hi) (Itinerary.route_ok.start_short hi)
    (fun _ ht => r.to_mono hi le_rfl ((r.short hi).subset ht).2)

theorem pair (hi : i < t2.m) :
    Hop t2 i (LaunchDepth.Track.pairBand t2 i) workspace sparkCore gate₂ r.π (r.row i) :=
  let r := Itinerary.route_ok.route
  v.hop hi.le (LaunchDepth.Track.open_pairBand t2 i) (pair_in_piece hi)
    ((r.pair_union hi).symm.subset (.inl (Itinerary.route_ok.start_short hi.le)))
    (fun _ ht => r.to_mono hi le_rfl ((r.pair hi).subset ht).2)

wvariable Warranty Booth

theorem compare (i) : passage.MatchFrom front r.row i := by
  intro j _ hj t ht x hx
  have a := v.seal.valid
  exact ((v.pair hj).neighbor (v.short hj) Warranty.two hj (Booth.pattern v.seal hj)
    a a ht).2 _ (front_soil hx) hx.1 hx.1

theorem patch (ij : i ≤ j) (hj : j ≤ t2.m) :
    EqOn (r.fast i) (r.row j) (passage.patch i j ×ˢ front) :=
  Itinerary.route_ok.join_patch (v.compare i) ij hj

theorem lap_eq (ij : i ≤ j) (hj : j ≤ t2.m) :
    EqOn (r.fast i) (r.row j) (lap i j ×ˢ front) :=
  (v.patch ij hj).mono (prod_mono inter_subset_left .rfl)

theorem run {x} (h : Spans x) (hi : i ≤ t2.m) :
    LaunchedMotion (fore i) front sparkCore (t2.start i) (gate₂ i) r.π (r.fast i)
      (x.shorter t2 i) 0 := by
  have o := Booth.front_open
  have t := Itinerary.open_first i
  refine Forward.start ?_ t (v.trim hi).1 (Lap.own hi)
    ((Lap.self hi).symm ▸ v.lap_eq le_rfl hi)
  refine Forward.glue o t _ (Lap.cover hi) ?_
  rintro ⟨j, ij, hj⟩
  exact (Forward.of_run (v.trim hj).1).patch o (Lap.op i j) (Lap.row hj)
    (v.lap_eq ij hj) (h.lap ij hj)

theorem curls (ij : i ≤ j) (hj : j ≤ t2.m) :
    EqOn (MovingDomain.curlY (r.fast i) (MovingDomain.dot (r.fast i)))
      (MovingDomain.curlY (r.row j) (MovingDomain.dot (r.row j))) (lap i j ×ˢ front) := by
  intro q hq
  have e := (v.lap_eq ij hj).eventuallyEq_of_mem
    (((Lap.op _ _).prod Booth.front_open).isOpen.mem_nhds hq)
  exact MovingDomain.curlY_congr e (MovingDomain.eventually_dot e)

end Pass.Valid

wvariable Warranty Itinerary Booth

theorem Pass.Plot.fast {r} (v : Pass.Plot r) {i} (hi : i ≤ t2.m) :
    Trail (fore i ×ˢ front) (fun z => (r z).fast i) where
  y q h := by
    obtain ⟨⟨j, ij, hj⟩, w⟩ := mem_iUnion.mp (Lap.cover hi h.1)
    exact ((v.row hj).y q ⟨Lap.row hj w, h.2.1⟩).congr fun _ hx =>
      ((v.valid hx).lap_eq ij hj ⟨w, h.2⟩).symm
  curl q h := by
    obtain ⟨⟨j, ij, hj⟩, w⟩ := mem_iUnion.mp (Lap.cover hi h.1)
    exact ((v.row hj).curl q ⟨Lap.row hj w, h.2.1⟩).congr fun _ hx =>
      ((v.valid hx).curls ij hj ⟨w, h.2⟩).symm

end

theorem express :
    WStep (Itinerary Sloop.Almanac Booth Warranty HarmonicTransfer.FarApart) (: Express) := by
  filter_upwards
  intros
  exact {
    hop_pair := fun v _ hi => v.pair hi
    hop_short := fun v _ hi => v.short hi
    patch := fun v _ _ ij hj => v.patch ij hj
    run := fun v _ s _ hi => v.run s hi
    coldY := fun v _ hi =>
      fore_batch hi v.lap_eq (fun hj => (v.row hj).coldY)
    coldCurl := fun v _ hi =>
      fore_batch hi v.curls (fun hj => (v.row hj).coldCurl)
    trail := fun v _ hi => v.fast hi
  }

end

/-! ## From express to replay -/

namespace Arcade
open PortEnvironment

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [ReferenceMotion.Plate] [Material.Farm]

abbrev reserve := Studio.focus.grow waxCore
abbrev focus := Studio.focus.make reserve waxX card.p
abbrev disk := Studio.two.make reserve waxX card.p

abbrev Band := Studio.focus.Band

omit [VorticityPreparation.LaunchDepth.Cabinet] [Material.Farm] in
theorem depth_reach [FarApart] [WindingPlacement.Interlude]
    [Depth₂] {i} (hi : i ≤ t2.m) : waxZ ≤ R₂ i ^ 2 :=
  depth.trans (pow_le_pow_left₀ (Real.exp_pos _).le (depth_i hi) _)

variable [WindingPlacement.Interlude]

class Replay : Prop where
  passive : reserve ⊆ active
  sharp {i U} : Band i U →
    (focus i U).Blue t2 i gate₂ waxX (WindingPlacement.reach₂ i)
  roomy {i U} : Band i U →
    (disk i U).Blue t2 i gate₂ waxX (Studio.two.j i)
  lit {i U} : Band i U → ∀ {r : VorticityClearance.Pass}, r.Valid → ∃ h,
    (focus i U).Plain r.π h ∧ EqOn (r.row i) ((focus i U).root h) (U ×ˢ front)
  all {i U} : Band i U → ∀ {r : VorticityClearance.Pass}, r.Valid → ∃ h,
    (disk i U).Plain r.π h ∧ EqOn (r.row i) ((disk i U).root h) (U ×ˢ workspace)

variable [Booth]
variable [Repinning.Base] [Express] [Warranty]

theorem compare {i U} (w : Band i U) {r : VorticityClearance.Pass} (v : r.Valid)
    {Ω K Y} (s : soil ⊆ Ω)
    (b : Hop t2 i U Ω K gate₂ r.π Y) : EqOn (r.row i) Y (U ×ˢ (workspace ∩ Ω)) := by
  have q := Booth.pattern v.seal w.le
  have a := v.seal.valid
  have b' := v.seal.holds.mono (front_soil.trans s)
  rcases w with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · exact ((Express.hop_short v hi).replay_short b Warranty.two hi q a b').2
  · exact ((Express.hop_pair v hi).replay_pair b Warranty.two hi q a b').2

theorem build [FarApart] [Depth₂] [Studio.Issued] [PlainTheory] : Replay := by
  have sharp := Studio.Issued.focus
  have full := Studio.Issued.two
  have p := price Booth.wax
  have c := sharp.costs p
  have f := sharp.backed p .rfl
  have g : Studio.two.Backed card reserve := full.backed p inter_subset_left
  refine ⟨f.core.inset.sub.trans inter_subset_right,
    fun w => (f.band sharp w (depth_i w.le)).1,
    fun w => (g.band full w (depth_i w.le)).1, ?_, ?_⟩
  · intro i U w r v
    obtain ⟨b, l⟩ := f.band sharp w (depth_i w.le)
    obtain ⟨_, k⟩ := PlainTheory.service b.ok
    have h := k.plain (c.seed l (base v.seal))
    exact ⟨_, h, (compare w v .rfl (b.hop h.pose)).mono
      (prod_mono .rfl (subset_inter inter_subset_left front_soil))⟩
  · intro i U w r v
    obtain ⟨b, l⟩ := g.band full w (depth_i w.le)
    obtain ⟨_, k⟩ := PlainTheory.service b.ok
    have h := k.plain (c.seed l (base v.seal))
    exact ⟨_, h, (compare w v inter_subset_left (b.hop h.pose)).mono
      (prod_mono .rfl (subset_inter .rfl Booth.disk))⟩

end

theorem replay [PlainTheory] :
    WStep (Booth FarApart Depth₂ Studio.Issued Express Warranty) (: Replay) := by
  filter_upwards
  intros
  exact build

end Arcade
end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
