module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge.Rooms
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Persistent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Express
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.VorticityClearance.Concierge
open Analysis.AsymptoticField MovingDomain Set Cadence HarmonicTransfer PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder (Dates Signal)
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

namespace Upstairs

/-! ## Two tools: rough prices through any room; restricting slice geometry -/

section
variable [Scale]

-- Timely ignores the spatial cap. Avoid having the kernel defeq-test
-- the two expensive and distinct caps in this application.
lemma reset {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {e : Emulsion} {p q f A}
    (h : MovingDomain.Timely (e.page p) f A) :
      MovingDomain.Timely (e.page q) (f : 𝓡 × AsymptoticVector3 → E) A :=
  fun x hx => h x hx

variable [Params] [FarApart]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [Return.Baseline] [RP.BannerID]
variable [Recorder]

lemma rough {r : Room} {Y : Film} {χ : 𝓡 → 𝓡} {Z}
    (a : Guest r Y χ Z) (z : Z ≤ rate 811.8) (σ) :
    Roughly (r.book Z) (Y σ) := by
  let L := (r.page Z).lines
  have ok : L.OK := a.record.lines
  have b := a.record.book (E := AsymptoticVector3)
  have estimate {f : Film} (h : Fresh RP.banner (r.book Z) f)
      (p : MovingDomain.Timely L (f σ) Room.spotCost) :
      MovingDomain.LineExtensionBound L (MovingDomain.frame (f σ)) (Room.spotCost * rate 811.8) :=
    StressInverse.frame_lineExtensionBound ok (((b.rules h).filed σ).improve ok (Real.exp_pos _).le p)
      (Real.exp_pos _).le fun i _ _ =>
        (StressInverse.norm_cap_asymptoticUnitVec_le (Real.exp_pos _) a.width.tall i).trans z
  have f := estimate a.fresh (reset (a.pos σ))
  have inv := f.inv_unit_det (a.move σ).vol
  have s : MovingDomain.LineExtensionBound L (MovingDomain.strainY (Y σ)) (rate 812) :=
    ((estimate ((b.rules a.fresh).cd (1, 0)) (reset (a.vel σ))).matMul inv).mono (by tfast)
  exact ⟨reset ((f.mono (by tfast)).timely ok), reset ((inv.mono (by tfast)).timely ok),
         reset (s.timely ok), reset ((StressInverse.axial_lineExtensionBound s).timely ok)⟩

end

section
open NonlinearStack
variable [Scale] [Params] {I : Type} [Fintype I] {J : ℕ}
variable {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ} {Y Y' : Field I AsymptoticVector3}

lemma lanes_congr (eq : ∀ σ, EqOn (Y σ) (Y' σ) W)
    {p} (l : Lanes b W Z Y' p) : Lanes b W Z Y p := by
  intro x hx
  obtain ⟨c⟩ := l x hx
  exact ⟨{ c with
    agree := fun σ => ((eq σ).mono c.sub).trans (c.agree σ)
    outside := fun σ _ hy => by rw [eq σ hx, eq σ hy]; exact c.outside σ _ hy
    late := fun i σ τ => by rw [eq σ hx, eq τ hx]; exact c.late i σ τ }⟩

lemma rig_congr [FarApart] (w : Width b W Z) (eq : ∀ σ, EqOn (Y σ) (Y' σ) W)
    (r : Rigged b W Z Y') : Rigged b W Z Y := by
  refine r.imp (lanes_congr eq) fun ⟨l, h, j⟩ => ⟨lanes_congr eq l,
    fun σ => ((eq σ).trans (h σ)).trans (eq 0).symm, ?_⟩
  intro x hx y hy a ha
  refine (j x hx y hy a ha).congr fun t ht => ?_
  have m : t • a • asymptoticUnitVec 2 ∈ step Z := by
    have g : ‖t • a • (asymptoticUnitVec 2 : AsymptoticVector3)‖ < Z⁻¹ := by
      rw [norm_smul, norm_smul, norm_asymptoticUnitVec]
      trop [ha, w.tall, MovingDomain.norm_le_of_slit ht]
    exact ⟨g.trans_le (by trop [w.tall]), (norm_le_pi_norm _ _).trans_lt g⟩
  rw [eq _ (w.move x hx _ m), eq _ (w.move y hy _ m)]
end

section
-- Private proofs through the show at this stage. Progressively add the
-- hypotheses we have here; not aiming at minimal contexts for each lemma.

/-!
## Through the guest rooms

After clearance. Geometry of both rooms; entrance to the later one.
-/

wvariable FarApart GridOK

omit [FarApart] in
lemma site : nodeV ≤ t2.m := GridOK.v.lt.le

lemma ample : waxX ≤ tower := by
  unfold tower PortEnvironment.Era.wind; trop [GridOK.v.lo]

lemma taller : tower ≤ ceiling := by
  unfold tower PortEnvironment.Era.wind; trop [GridOK.v.lo]

lemma cap : ceiling ≤ rate 811.8 := by trop [GridOK.v.lo, GridOK.v.hi]

wvariable YardLaws Accepted Hotel Booking Itinerary

section
open WindingPlacement

omit [FarApart] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] [Interlude] [Itinerary] in
lemma closed : IsClosed inner := by
  refine (YardLaws.isClopen _).isClosed.inter (isOpen_compl_iff.mp (Metric.isOpen_iff.mpr ?_))
  intro x hx
  refine ⟨‖kappa‖⁻¹, by rw [GridOK.norm_kappa]; positivity, fun y hy h => hx (cars_local ?_ h)⟩
  exact (norm_le_pi_norm (x - y) 2).trans_lt (by rwa [← dist_eq_norm_sub, dist_comm])

omit [FarApart] [BufferedCylinder.Hall] [Encore] [GridOK] [ReferenceMotion.Plate] [Signal]
  [Repinning.Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [Interlude] [Itinerary] in
lemma inset : MovingDomain.Inset front inner :=
  inset_core (YardLaws.margin (by norm_num) (by norm_num))

omit [YardLaws] [ReferenceMotion.Plate] [Signal] [Repinning.Base]
  [Return.Baseline] [Accepted] [Hotel] [Interlude] [Itinerary] in
lemma width : Width RP.banner front ceiling := by
  have w := (Booking.width (ample.trans taller)).width
  change Width _ (workspace ∩ active) _
  rw [← cars_active]
  exact ⟨w.tall, inter_subset_left.trans w.sub, w.region.inter (cars_open _),
    fun x hx v hv => ⟨w.move x hx.1 v hv, cars_local (by
      rw [Pi.add_apply, add_sub_cancel_left, GridOK.norm_kappa]
      exact hv.2.trans_le (by trop [GridOK.v.lo])) hx.2⟩⟩

omit [FarApart] [Encore] [Act] [GridOK] [YardLaws] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [Repinning.Base] [Accepted] [Booking] [Interlude] [Itinerary] in
lemma dial : RP.D.OK := (Hotel.ready le_rfl).dial

lemma foyer_suite : Suite foyer ceiling where
  dial := dial
  clock := (Itinerary.windows dial).ok site
  times := inter_subset_left.trans inter_subset_left
  ord := Itinerary.ord _
  warrant := Accepted.warrant
  width := width
  inset := inset
  side := width.region.isOpen.sdiff closed

end

wvariable Bonded Clearances Codicil

omit [Itinerary] in
lemma later : Guest annex airing Signal.shutter tower := by
  have b := Hotel.ready le_rfl
  have w := (Booking.width ample).width
  have e σ := (Bonded.tail σ).congr (Clearances.late σ nodeV) (eqOn_refl ..) (eqOn_refl ..)
  exact {
    dial := dial
    clock := b.record.ok.clock
    times := inter_subset_left
    ord := b.ord
    warrant := Accepted.warrant
    width := w
    inset := inset.left inter_subset_left
    side := w.region.isOpen.sdiff closed
    fresh := Codicil.fresh
    move := fun σ => (e σ).move
    vortex := fun σ _ hp ne =>
      ⟨hp.1, spark_inner ((e σ).inside hp ne).2⟩
    pos := fun σ _ hp => Codicil.pos σ _ hp.1 _ hp.2
    vel := fun σ _ hp => Codicil.vel σ _ hp.1 _ hp.2
    safe := Codicil.safe
    shutter := b.shutter }

/-! ## Restricting aperture claims to the motion shown on a patch -/

section

/-- The shown pose agrees through open neighborhoods in spacetime
with one of the pass pieces (see `near`). -/
def Patch (t : 𝓡) (i : ℕ) : Prop :=
  nodeV ≤ i ∧ i ≤ t2.m ∧ t ∈ lap nodeV i

variable {t : 𝓡} {i : ℕ}

omit [YardLaws] [ReferenceMotion.Plate] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Accepted] [Hotel] [Booking] [VorticityPreparation.LaunchDepth.Cabinet]
  [Cleared] [Bonded] [Clearances] [Codicil] [FarApart] in
lemma find (ht : t ∈ foyer.time) : ∃ i, Patch t i :=
  let ⟨⟨i, h, g⟩, u⟩ := mem_iUnion.mp (Lap.cover site ht)
  ⟨i, h, g, u⟩

open Cleared

namespace Patch
variable (b : Patch t i)
include b

omit [FarApart] [GridOK] [Material.Farm] [YardLaws] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking]
  [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil] in
lemma piece : t ∈ Sloop.piece i := Lap.row b.2.1 b.2.2

open scoped Topology

omit [Bonded] [Codicil] in
lemma near (σ) {x} (hx : x ∈ front) :
    airing σ =ᶠ[𝓝 (t, x)] (pass σ).row i :=
  (Clearances.patch σ b.1 b.2.1).eventuallyEq_of_mem
    (((Lap.op _ _).prod foyer_suite.width.region).isOpen.mem_nhds ⟨b.2.2, hx⟩)

wvariable Depth₂

omit [Material.Farm] [YardLaws] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] [Itinerary]
  [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil] in
lemma rates : 0 < Sloop.secZ i ∧ Sloop.secZ i ≤ ceiling ∧ R₂ i ^ 3 * rate 490 ≤ ceiling := by
  have a := Depth₂.gear.one_le i
  have c := Depth₂.gear.anti b.1
  have h : R₂ i ^ 3 * rate 490 ≤ ceiling := by trop [a, c, GridOK.v.lo]
  rw [Sloop.secZ]; split
  · exact ⟨by trop [a], by trop [a, c, GridOK.v.lo], h⟩
  · exact ⟨Real.exp_pos _, by trop [GridOK.v.lo], h⟩

end Patch

omit [YardLaws] [ReferenceMotion.Plate] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking] [Bonded] [FarApart] in
lemma ni : NearlyInternalOn (fun q => airing q.1 q.2) (univ ×ˢ foyer.S) := by
  refine niOn_of_pull_cover NearlyInternalOn.id.snd.fst
    (fun i : Icc nodeV t2.m => Lap.op nodeV i.1) (fun _ h =>
      mem_iUnion.mp (Lap.cover site h.2.1)) ?_
  rintro ⟨i, a, b⟩
  exact ((Codicil.through b).ni.mono
    (fun _ h => ⟨h.1.1, Lap.row b h.2, h.1.2.2.1⟩)).congr
      fun _ h => Clearances.patch _ a b ⟨h.2, h.1.2.2⟩

omit [Bonded] in
lemma geometry [Depth₂] (ht : t ∈ foyer.time) :
    Good RP.banner front ceiling (still airing t) ∧
    Rigged RP.banner front ceiling (still airing t) := by
  obtain ⟨i, b⟩ := find ht
  obtain ⟨p, r, s⟩ := b.rates
  have eq (σ) : EqOn (still airing t σ) (MovingDomain.freeze ((pass σ).row i) t) front :=
    fun _ hx => (b.near σ hx).eq_of_nhds
  have g := Codicil.tack b.2.1 t b.piece
  exact ⟨(g.pos.mono .rfl p r).congr eq, rig_congr width eq (g.rigged r s)⟩

end

/-!
## Early room

With sharp blue-lane prices on the shown film through the overlap.
-/

wvariable Vanguard Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂ Atlas.Premium Recorder

section

variable {t w : 𝓡} {x : AsymptoticVector3}

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch (K)

omit [FarApart] [GridOK] [YardLaws] [ReferenceMotion.Plate] [Signal] [Repinning.Base]
  [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID]
  [Accepted] [Hotel] [Booking] [WindingPlacement.Interlude] [Itinerary]
  [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil] [Vanguard]
  [Calendar] [Routes] [Dates] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma sub : foyer.S ⊆ PortEnvironment.Launch.K.domain :=
  fun _ h => ⟨h.1.1, h.2.1, .inr h.2.2⟩

omit [VorticityPreparation.LaunchDepth.Cabinet] [Bonded] [Clearances] [Codicil] [Calendar]
  [Routes] [Dates] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma move (σ) : MovingDomain.Move foyer.S (airing σ) :=
  (Vanguard.law σ).move.mono
    (foyer_suite.clock.openRep.prod foyer_suite.width.region) sub

omit [FarApart] [GridOK] [YardLaws] [ReferenceMotion.Plate] [Signal]
  [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID]
  [Accepted] [Hotel] [Booking] [WindingPlacement.Interlude] [Itinerary]
  [VorticityPreparation.LaunchDepth.Cabinet] [Bonded] [Clearances] [Codicil] [Calendar]
  [Routes] [Dates] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma spark_of_vortex (σ) {q} (hq : q ∈ foyer.S)
    (ne : MovingDomain.curlY (airing σ) (MovingDomain.dot (airing σ)) q ≠ 0) :
    q.2 ∈ sparkCore :=
  Vanguard.spark σ _ (sub hq) ne

omit [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil] [Vanguard]
  [Calendar] [Routes] [Dates] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma stays (ht : t ∈ foyer.time) (hw : w ∈ RP.D.width t) {z} (hz : z ∈ MovingDomain.slit) :
    t + z * w ∈ foyer.time :=
  foyer_suite.clock.mem ht (foyer_suite.clock.same_slit ht hw hz)

omit [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil] [Vanguard]
  [Calendar] [Routes] [Dates] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma ray (ht : t ∈ foyer.time) (hx : x ∈ front) (hw : w ∈ RP.D.width t) :
    ∀ z ∈ MovingDomain.slit, (t + z * w, x) ∈ PortEnvironment.Launch.K.domain :=
  fun _ hz => sub ⟨stays ht hw hz, hx⟩

omit [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil]
  [Vanguard] [Routes] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma narrow (ht : t ∈ foyer.time) (hw : w ∈ RP.D.width t) :
    ‖w‖ ≤ (rate 352.99)⁻¹ :=
  Atlas.strip_rate (foyer_suite.times ht) hw

section
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas (deep small)
open PortEnvironment

-- Atlas has a sharp dawn price through this entire room, because
-- the depth is still large.
omit [YardLaws] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking]
  [Itinerary] [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances]
  [Codicil] [Vanguard] [Dates] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma rich (ht : t ∈ foyer.time) : Atlas.deep nodeV t := by
  refine le_trans ?_ (Depth₂.anti _ (Sloop.half_before ht.2).le)
  rw [show d₂ true nodeV (t1.gate 0) = _ from Atlas.depth_gate site (Nat.zero_le _), GridOK.top₁]
  tfast

section

omit [VorticityPreparation.LaunchDepth.Cabinet] [Bonded] [Clearances] [Codicil] [Recorder]

lemma gust (σ) (ht : t ∈ foyer.time) (hw : w ∈ RP.D.width t) :
    Gust Launch.K.domain (airing σ) t w (Atlas.small 208)⁻¹ (Atlas.small 208.6) where
  open_S := (Vanguard.law σ).move.op.isOpen
  reg := (Vanguard.law σ).move.reg
  width := by trop [narrow ht hw]
  pos := (Real.exp_pos _).le
  small := by trop [narrow ht hw]
  catchJets z hz :=
    let m := stays ht hw hz
    (Atlas.Premium.raw σ).dawn.low _ m.1 (rich m)

lemma pos (σ) : MovingDomain.Timely (foyer.book ceiling) (airing σ) Room.spotCost :=
  fun _ hp _ hw => ((gust σ hp.1 hw).position
    (ray hp.1 hp.2 hw)).mono (by tfast)

lemma vel (σ) : MovingDomain.Timely (foyer.book ceiling)
    (MovingDomain.dot (airing σ)) Room.spotCost := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩ w hw
  have g := gust σ ht hw
  have h := ray ht hx hw
  obtain ⟨_, c, d⟩ := MovingDomain.exists_dilator g.width
  exact (g.lightDot h c d).fare fun _ hz =>
    (((g.catchJets _ hz).velocity _ (h _ hz)).norm).trans (by tfast)

end

omit [Bonded] in
lemma early : FullGuest foyer airing (ramp nodeV) ceiling where
  toSuite := foyer_suite
  fresh := foyer_suite.record.book.build ni pos fun _ ht => (geometry ht).1
  move := move
  vortex σ _ h ne := ⟨h.1, spark_inner (spark_of_vortex σ h ne)⟩
  pos := pos
  vel := vel
  safe σ _ h := Itinerary.safe site _ h.1 _ (Vanguard.size σ _ (sub h))
  shutter := (Itinerary.windows dial).half site
  pairs σ _ ht _ hx _ hy _ hw := (gust σ ht hw).keel
    (ray ht hx hw)
    (ray ht hy hw)
  rig _ ht := (geometry ht).2

end

/-! ## Blue

The early Sloop prices also apply along each temporal slit:
one can change patches as necessary (only the depth normalization
on this lane has to be held fixed). Use local CJet through a larger
temporal direction along the slit, then interpolate.
-/

open Metric

omit [VorticityPreparation.LaunchDepth.Cabinet] [Cleared] [Bonded] [Clearances] [Codicil]
  [Vanguard] [Routes] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma fare {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
      [FiniteDimensional 𝓡 E] {f : 𝓡 × AsymptoticVector3 → E} {A : ℝ}
    (ht : t ∈ foyer.time) (hx : x ∈ front) (hw : w ∈ RP.D.width t)
    (reg : RegularOn f foyer.S)
    (h : ∀ z ∈ MovingDomain.slit, JetBound (closedBall 0 (rate 300)⁻¹)
      (fun s => f (s, x)) (t + z * w) A) :
    Fare (fun z => f (t + z * w, x)) A := by
  obtain ⟨_, c, d⟩ := MovingDomain.exists_dilator (show ‖w‖ < (rate 300)⁻¹ by trop [narrow ht hw])
  exact MovingDomain.fare_of_cjet (reg.comp (RegularOn.id.prod (.const x)) (fun _ h => ⟨h, hx⟩))
    foyer_suite.clock.openRep.isOpen (fun _ => stays ht hw) h c
    (mem_closedBall_zero_iff.mpr ((norm_smul ..).trans_le d.le))

open scoped Topology

omit [Codicil] [Routes] [Depth₁] [Depth₂] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma small (σ) :
    let ω := MovingDomain.curlY (airing σ) (MovingDomain.dot (airing σ))
    MovingDomain.Timely (foyer.book ceiling) ω (rate 356)⁻¹ ∧
    ∀ q ∈ foyer.S, ω q ≠ 0 → q.2 ∈ WindingPlacement.lanes true := by
  dsimp only
  refine ⟨?_, fun _ h ne => Sloop.spark_lanes (spark_of_vortex σ h ne)⟩
  have m := move σ
  have r := m.reg_curlY (m.reg.timeDot m.op.isOpen)
  rintro ⟨t, x⟩ ⟨ht, hx⟩ w hw
  refine fare ht hx hw r fun z hz => ?_
  obtain ⟨i, b⟩ := find (stays ht hw hz)
  have j := ((Bonded.valid σ).row b.2.1).coldCurl.jet ⟨b.piece, hx.1⟩
  refine (j.mono (by tfast)).congr ?_
  exact (continuousAt_id.prodMk_nhds continuousAt_const).eventually <|
    (b.near σ hx).eventuallyEq_nhds.mono fun _ h => MovingDomain.curlY_congr h
      (MovingDomain.eventually_dot h)

omit [Codicil] [Routes] [Depth₁] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma frame_price (σ) (ht : t ∈ foyer.time)
    (hx : x ∈ front ∩ WindingPlacement.lanes true) (hw : w ∈ RP.D.width t) :
    Fare (fun z => Geo.fb (airing σ) (d₂ true nodeV t) (t + z * w, x)) Sloop.low := by
  have m := move σ
  refine fare ht hx.1 hw (Geo.reg_fb m.reg m.op.isOpen _) fun z hz => ?_
  obtain ⟨i, b⟩ := find (stays ht hw hz)
  have d : d₂ true nodeV t = d₂ true i (t + z * w) := by
    have n : ‖t + z * w - t‖ < Cadence.collar := by
      rw [add_sub_cancel_left]
      trop [MovingDomain.norm_le_of_slit hz, narrow ht hw]
    rw [← (Depth₂.line true).nearby site n]
    rcases b.1.eq_or_lt with rfl | l
    · rfl
    · exact (Depth₂.line true).same b.1 b.2.1 (SupplementaryPaths.Roll.patch_suffix l b.2.2.1)
  rw [d]
  have jet := ((Bonded.wear σ σ b.2.1 _ b.piece).active ⟨hx.1.1, hx.2⟩).frame
  refine (jet.congr ((b.near σ hx.1).eventuallyEq_nhds.mono
    fun _ h => congrArg (Geo.bar _) (MovingDomain.frame_congr h))).left ?_
  exact fun _ hv => ⟨(mem_closedBall_zero_iff.mp hv).trans (by tfast),
    WindingPlacement.window_zero (by tfast) (inv_nonneg.mpr b.rates.1.le)⟩

omit [Codicil] [Routes] [Depth₁] [Atlas.Charts] [Rough] [Atlas.Premium] [Recorder] in
lemma blue (σ) (ht : t ∈ foyer.time)
    (hx : x ∈ front ∩ WindingPlacement.lanes true) (hw : w ∈ RP.D.width t) :
    let F := fun z => Geo.fb (airing σ) (d₂ true nodeV t) (t + z * w, x)
    Fare F (rate 301) ∧ Fare (fun z => (F z)⁻¹) (rate 301) :=
  have p := frame_price σ ht hx hw
  ⟨p.mono (by tfast), (p.inv_unit_det fun _ hz =>
    (Geo.det_bar ..).trans
      ((Vanguard.law σ).move.vol _ (ray
        ht hx.1 hw _ hz))).mono (by tfast)⟩

end

/-!
## Upstairs after clearance

Rough rates from either room, spliced film for the whole stage.
-/

lemma display : Display := by
  have a := early
  have b := later
  let r := { foyer with time := LaunchDepth.Track.screen t2 nodeV }
  have cover : r.time = foyer.time ∪ annex.time := Itinerary.cover site
  have c : r.clock.OK := dial.screen t2 nodeV

  have d := page c a.warrant a.width
  have u := a.record.book.rules a.fresh
  have v := b.record.book.rules b.fresh

  have f : Fresh RP.banner (r.book ceiling) airing := by
    refine d.book.build ?_ (A := Room.spotCost) ?_ ?_
    · exact niOn_of_pull_cover₂ NearlyInternalOn.id.snd.fst a.clock.openRep b.clock.openRep
        (fun _ h => cover.le h.2.1)
        (u.joint.ni.mono fun _ h => ⟨h.1.1, h.2, h.1.2.2⟩)
        (v.joint.ni.mono fun _ h => ⟨h.1.1, h.2, h.1.2.2.1⟩)
    · exact fun σ _ h => Or.elim (cover.le h.1) (fun m => a.pos σ _ ⟨m, h.2⟩)
        (fun m => b.pos σ _ ⟨m, h.2.1⟩)
    · exact fun t h => Or.elim (cover.le h) (u.good t) fun m =>
        (v.good t m).mono inter_subset_left ((Real.exp_pos _).trans_le ample) taller

  have g := (d.book.rules f).cd (1, 0)
  exact ⟨d.ledger, d.turn, f, g, f.motion_frame d, g.motion_frame d⟩

lemma booked [NearlyInternal.ColKernelTheory] : Annex where
  fore := early.ready
  rear := later.ready Codicil.project
  keeps := early.keeps
  trusted := Codicil.trusted
  rough := rough early.toGuest cap
  also := rough later (taller.trans cap)
  small := small
  blue σ _ ht _ hx _ hw := blue σ ht hx hw

end

end Upstairs

public theorem encore [NearlyInternal.ColKernelTheory] :
    WStep (FarApart GridOK YardLaws Accepted Hotel Booking Itinerary Bonded Clearances
          Calendar Routes BufferedCylinder.Dates Depth₁
            Depth₂ Atlas.Premium Vanguard Codicil Recorder)
      (Annex : Display) := by
  filter_upwards
  intros
  exact ⟨Upstairs.booked, Upstairs.display⟩

end PressureFeedback.VorticityClearance.Concierge

end OAI.MathematicalPhysics.NavierStokes
