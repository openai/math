module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Concierge.Rooms
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Targets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Aero.CovectorFormulasForVelocity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules

/-!
# On stage and behind the scenes

RX.g2. Our main computational device is to calculate Biot–Savart on
**stage** instead of on **material labels**. This does not change the
self-field, provided we carry the label covector (and hence its curl)
correctly. The coefficient of the axial covector composes with M,
the map from stage to material labels.

Here we verify the setting, establish the modulation identity for the
two launches, and record freshness of the stage inputs for kernel work.

We also record a separate consequence: Leray estimates from reindexing
by M, for later use off stage (on material labels). Finally we
check zero data and recovery of true Euler solutions.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VorticityClearance.Solver

open Aero

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Repinning Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

-- Common hypotheses of Aero, including geometry, incumbent, launch services.

wvariable Hotel Booking Accepted GridOK Motif
  ReferenceMotion.Plate.OnScreen YardLaws HarmonicTransfer.FarApart
variable [Geo.SectorTheory] [Geo.CollarTheory]

/-- Material launch coefficient. -/
def launch (x : Pose) (i : Bool) (σ : Pitch) (p : ST) : 𝓡 := x.μ i σ p.2

/-- Launch coefficient on stage. -/
def script (x : Pose) (i : Bool) (σ : Pitch) := launch x i σ ∘ x.M σ

abbrev primitive (p : ST) := linger p.2

abbrev density (x : Pose) (i : Bool) (σ : Pitch) :=
  curlDensity (x.G σ) (axialForm (script x i σ))

/-- Self-velocity on stage. -/
abbrev speed (x : Pose) (i : Bool) (σ : Pitch) :=
  MovingDomain.pullOp NearlyInternal.cBs lodge.S (x.G σ) (density x i σ)

namespace Playing

variable {l : Stock} {x : Pose} (h : Playing l x)
include h

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma nudge : Nudge l.folio l.folio x.m := h.across.nudge

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] in
lemma change (σ) :
    Change J lodge.S lodge.K (x.Y σ) (x.G σ) (x.material σ) where
  material := ⟨h.travelY σ, (Hotel.ready le_rfl).inlage, fun _ hp => h.positiveY σ hp⟩
  stage := ⟨h.travelG σ, (Hotel.ready le_rfl).inlage, fun _ hp => h.uprightG.pos σ hp⟩
  reg := h.regM σ
  maps := h.nudge.maps σ
  surj := h.surjM σ
  atStage := (h.onStage σ).symm

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma level (σ) : EqOn (fun p => x.material σ p 2) (fun p => p.2 2) lodge.S :=
  fun p hp => by simp [Pose.material, Pose.M, turn, h.across.level σ p hp]

omit [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] in
lemma script_pull (i σ) :
    EqOn (axialForm (script x i σ))
      (MovingDomain.oneForm (x.material σ) (axialForm (launch x i σ) ∘ x.M σ)) lodge.S :=
  fun _ hp =>
    let m := space_open.mem_nhds hp
    axialForm_pull ((h.change σ).reg.regAt m) ((h.level σ).eventuallyEq_of_mem m)

section

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory]

lemma launch_regular (i σ) : Regular (launch x i σ) := by
  have q : Regular (x.μ i σ) := by
    cases i
    · exact h.coin.reg σ
    · exact (h.wax.seal σ).reg
  exact q.comp RegularOn.id.snd (mapsTo_univ _ _)

lemma spin_core (i σ) : Function.support (spin (x.μ i) σ) ⊆ lodge.core := by
  refine Subset.trans ?_ (yard_mono (r := 6.28) (by norm_num))
  cases i
  · exact h.coin.curl σ
  · exact fun _ hx => ((h.wax.seal σ).curl hx).1

lemma launch_curlSource (i σ) : CurlSource lodge.S lodge.K (axialForm (launch x i σ)) :=
  ⟨axialForm_reg ((h.launch_regular i σ).mono (subset_univ _)),
    fun _ hp nz => ⟨hp.1, h.spin_core i σ nz⟩⟩

end

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma script_fresh (i) : l.folio.Fresh (script x i) :=
  h.nudge.pull (h.μ_fresh i)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma script_reg (i σ) : RegularOn (script x i σ) lodge.S :=
  (l.folio.rules (h.script_fresh i)).reg σ

lemma script_spin (i σ) {p} (hp : p ∈ lodge.S) :
    β (script x i σ) p =
      (MovingDomain.frame (x.material σ) p).adjugate *ᵥ spin (x.μ i) σ (x.material σ p) :=
  have e := (h.change σ).piola (h.launch_curlSource i σ).reg (h.script_pull i σ) hp
  e

lemma script_curlSource (i σ) : CurlSource lodge.S lodge.K (axialForm (script x i σ)) := by
  refine ⟨axialForm_reg (h.script_reg i σ), fun p hp nz =>
    ⟨hp.1, (h.nudge.yard σ hp _).mp (h.spin_core i σ ?_)⟩⟩
  intro e
  apply nz
  refine (h.script_spin i σ hp).trans ?_
  rw [show spin (x.μ i) σ (x.material σ p) = 0 from e, Matrix.mulVec_zero]

lemma stage_beam (i σ) :
    breezeSelf x i σ = beam .bs lodge.S (x.G σ) (density x i σ) :=
  funext fun t => funext fun y =>
    congrFun ((h.change σ).rebase_wind (h.launch_curlSource i σ).reg
      (h.script_pull i σ)).symm (t, y)

lemma echo_eq (i) :
    echo x i =
      emit (expose .bs lodge.S (x.G 0)
        (density x i 0) HarmonicTransfer.BufferedCylinder.Signal.shutter) := by
  unfold echo expose
  rw [← h.stage_beam]
  rfl

lemma aero_eq (i σ) :
    aero x i σ = fun p => speed x i σ p + (total x).ambient p.1 (x.G σ p) := by
  unfold aero
  rw [h.stage_beam]
  rfl

lemma source (i σ) : Source lodge.S lodge.K (density x i σ) :=
  (h.change σ).stage.curlDensity_source (h.script_curlSource i σ)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
/-- Symbol regularity of the stage density. -/
lemma density_fresh (i) : l.folio.Fresh (density x i) := by
  have a : Fresh RP.banner l.ledger (fun σ => axialForm (script x i σ)) := by
    unfold axialForm
    spool [h.script_fresh i]
  unfold Folio.Fresh density curlDensity
  simp only [MovingDomain.labelCurl_eq, axial]
  spool [a.motion_frame l.folio.recd, h.freshG.motion_frame l.folio.recd]

end Playing

/-! ## The primitive trick on stage -/

omit [SeparatedParameters.Params] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Hotel] [Booking] [ReferenceMotion.Plate] [Base] [Accepted] [Encore]
  [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma primitive_regular : Regular primitive :=
  linger_regular.comp RegularOn.id.snd (mapsTo_univ _ _)

omit [HarmonicTransfer.Material.Farm] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [RP.BannerID] [Hotel] [Booking] [ReferenceMotion.Plate] [Base] [Accepted]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma dirDerivWithin_primitive (p v) : dirDerivWithin univ
    (0, v) primitive p = (rhythm p.2 - 1) * v 2 := by
  rw [← MovingDomain.dirDerivWithin_freeze (primitive_regular.regAt univ_mem)]
  exact dirDerivWithin_linger p.2 v

namespace Playing

variable {l : Stock} {x : Pose} (h : Playing l x)
include h

lemma modulation (σ) :
    Modulation lodge.S lodge.K (script x false σ) (script x true σ) primitive where
  plain := h.script_reg false σ
  full := h.script_reg true σ
  prim := primitive_regular.mono (subset_univ _)
  inside := (h.script_curlSource false σ).inside
  outside := (Hotel.ready le_rfl).outside
  vertical _ _ _ := by simp [dirDerivWithin_primitive, asymptoticUnitVec, mul_comm]
  modulate p hp := by
    have a : 1 + dirDerivWithin univ (0, asymptoticUnitVec 2) primitive p = rhythm p.2 := by
      simp [dirDerivWithin_primitive, asymptoticUnitVec]
    have w : rhythm (x.material σ p) = rhythm p.2 :=
      congrArg (fun z => Motif.χ (WindingPlacement.phase z)) (h.level σ hp)
    rw [a, ← w, h.script_spin true σ hp, h.script_spin false σ hp,
      ← Matrix.mulVec_smul]
    exact congrArg (_ *ᵥ ·) (spin_cut (h.coin.reg σ) _)

end Playing

/-! ## Day estimates through a kernel

These are particularly convenient on stage where the geometry and
aperture conditions are favorable. On material labels we'll get the
same estimates by carrying momenta onto the stage.
-/

section Curtain
variable {core : Set AsymptoticVector3} {Y : Film}
  {T : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3}
variable {l : Stock} {k : Hour} {A : ℝ}

abbrev theaterAt (core : Set AsymptoticVector3) := Room.mk J lodge.W core

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Encore] [Act]
  [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma develop_timely (d : (theaterAt core).Developer Y l.Z T) (σ : Pitch)
    {n : Vec} (s : Source lodge.S (theaterAt core).K n)
      (price : MovingDomain.LineExtensionBound (l.day k) n A) :
    MovingDomain.Timely (l.day k) (MovingDomain.pullOp T lodge.S (Y σ) n) A :=
  fun p hp w hw =>
    d.fare σ s.reg s.inside _ hp.1.1 w hw A price.nonneg
      (fun y hy => price.timely (l.dayOK k) (p.1, y) ⟨⟨hp.1.1, hy⟩, hp.2⟩ w hw)
      _ hp.1.2

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Encore] [Act]
  [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma develop_price (d : (theaterAt core).Developer Y l.Z T)
    {n : Film} (fresh : l.folio.Fresh n)
      (inside : ∀ σ, MovingDomain.Inside lodge.S (theaterAt core).K (n σ))
    {σ} (price : MovingDomain.LineExtensionBound (l.day k) (n σ) A) :
    MovingDomain.LineExtensionBound (l.day k) (MovingDomain.pullOp T lodge.S (Y σ) (n σ)) A :=
  l.folio.improve (d.pull fresh inside) σ price.nonneg
    (develop_timely d σ ⟨(l.folio.rules fresh).reg σ, inside σ⟩ price)

namespace Playing

variable {x : Pose} (h : Playing l x)
include h

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] in
lemma develop {m} (t : MovingDomain.CargoOp m T) : lodge.Developer x.G l.Z T :=
  Concierge.developer (Hotel.ready le_rfl).inset h.lens.studio t

variable [NearlyInternal.ColKernelTheory]

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] in
lemma theater : theaterRoom.Developer x.G l.Z NearlyInternal.cLeray :=
  Concierge.developer
    (YardLaws.margin (by norm_num) (by norm_num)) { h.lens.studio with }
    MovingDomain.door_cLeray.cargo

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] in
lemma curtains : Curtains l x := by
  intro n fresh inside
  let stageInput (σ : Pitch) (p : ST) := jacdet x.material σ p • n σ (x.M σ p)
  have f : Fresh RP.banner l.ledger stageInput := by
    have pn : Fresh RP.banner l.ledger (fun σ p => n σ (x.M σ p)) := h.nudge.pull fresh
    unfold stageInput
    spool [h.detM_fresh, pn]
  have i σ : MovingDomain.Inside lodge.S theaterRoom.K (stageInput σ) := by
    intro p hp nz
    have a : n σ (x.M σ p) ≠ 0 := fun e => nz (by simp [stageInput, e])
    exact ⟨hp.1, (h.nudge.yard σ hp _).mp (inside σ (h.nudge.maps σ hp) a).2⟩
  have eq : lodge.lamp x.Y n = fun σ => lodge.lamp x.G stageInput σ ∘ x.N σ := by
    funext σ p
    have e := (h.change σ).density (n := stageInput σ) (n' := n σ) (fun _ _ => rfl)
    unfold Room.lamp light MovingDomain.pullOp MovingDomain.emitOp
    rw [← e]; rfl
  rw [eq]
  have a := h.across.reversed.nudge
  refine ⟨a.pull (h.theater.pull f i), fun k σ A price => ?_⟩
  refine (a.carries k σ).pull (develop_price h.theater f i ?_)
  exact ((h.uprightM.day σ k).smul ((h.nudge.carries k σ).pull price)).mono
    (one_mul A).le

end Playing

end Curtain

/-! ## Recovery and recognition of solutions -/

variable {l : Stock} {x : Pose} {i : Bool}

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [RP.BannerID] [Hotel] [Booking]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Encore] [Act]
  [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma initial_total : total initialPose = incumbent.x := add_zero _

section

omit [Booking] [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory]

/-- Cauchy's formula on the incumbent identifies the density. -/
lemma initial_beam (σ) :
    breezeSelf initialPose false σ =
      fun t y => MovingDomain.glow lodge.S (old σ) (velocity old σ) (t, y) := by
  have run := Accepted.owner.run σ
  have m : MovingDomain.Move lodge.S (old σ) := run.euler.move
  have k := run.cauchy (Hotel.ready le_rfl).ord
  have e : MovingDomain.denPush2 lodge.S (old σ) (spring initialPose false σ) =
      MovingDomain.put2 lodge.S (old σ) (MovingDomain.curlY (old σ) (velocity old σ)) := by
    rw [m.denPush_eq]
    refine put_eq m.toTravel fun p hp => ?_
    rw [spring, initial_Y,
      show initialPose.μ false = incumbent.mint from add_zero _]
    exact (k _ hp).symm
  unfold breezeSelf beam
  rw [initial_Y, e, MovingDomain.glow_eq]
  rfl

lemma initial_aero (σ) : EqOn (aero initialPose false σ) (velocity old σ) lodge.S := by
  intro p hp
  rw [aero, initial_beam, initial_G, initial_total, add_comm]
  exact ((Accepted.owner.run σ).euler.velo _ hp).symm

lemma initial_agreement : Agreement initialPose false := by
  intro σ p hp
  rw [initial_aero σ hp, Function.comp_apply, initial_M, id_eq, initial_Y]

end

omit [RP.BannerID] [Hotel] [Booking] [ReferenceMotion.Plate] [Base] [Accepted] [Encore]
  [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma echo_of_glow {Y : Vec}
    (h : breezeSelf x i 0 = fun t y => MovingDomain.glow lodge.S Y (MovingDomain.dot Y) (t, y)) :
    echo x i = emit (RP.fade Y (MovingDomain.dot Y)) := by
  unfold echo expose
  unfold breezeSelf at h
  rw [h]
  rfl

namespace Playing

variable [NearlyInternal.ColKernelTheory] [Profile]
variable (h : Playing l x)
include h

omit [Booking] [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [Geo.SectorTheory]
  [Geo.CollarTheory] [NearlyInternal.ColKernelTheory] in
lemma ambient_fair : Fair RP.D region (total x).ambient (HarmonicTransfer.Return.fee 300) :=
  (Profile.report dial).ambient (Holds.total_cheap h)

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Geo.SectorTheory]
  [Geo.CollarTheory] [NearlyInternal.ColKernelTheory] [Profile] in
lemma reach (σ) : MapsTo (MovingDomain.along (x.Y σ)) lodge.S region :=
  fun _ hp => (h.safeG σ (h.mapsN σ hp)).in_region hp.1.1

omit [Encore] [Act] [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] in
lemma allowed (σ) : Allowed lodge.S (x.Y σ) (SupplementaryPaths.recv (total x).ambient (x.Y σ)) :=
  h.ambient_fair.allowed (h.travelY σ) region_open (h.reach σ)

variable (ag : Agreement x i)
include ag

omit [NearlyInternal.ColKernelTheory] [Profile] [Encore] [GridOK]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] in
/-- Agreement on stage means the exact velocity equation in material labels. -/
lemma velocity_eq (σ) : EqOn (MovingDomain.dot (x.Y σ))
    (SupplementaryPaths.recv (total x).ambient (x.Y σ) +
      wind lodge.S (x.Y σ) (axialForm (launch x i σ)) ∘ MovingDomain.along (x.Y σ)) lodge.S := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := (h.change σ).surj hq
  have e : x.Y σ (x.M σ p) = x.G σ p := h.onStage σ hp
  refine (ag σ hp).symm.trans ?_
  rw [aero, ← e, add_comm]
  rfl

lemma move (v : Start x) (σ) : MovingDomain.Move lodge.S (x.Y σ) :=
  (h.change σ).material.conserve (h.launch_curlSource i σ) (h.allowed σ) (h.velocity_eq ag σ)
    star (fun y hy => v σ y hy.2)

lemma earned : echo x i = emit (RP.fade (x.Y 0) (velocity x.Y 0)) :=
  echo_of_glow (funext fun t => funext fun y =>
    congrFun ((h.change 0).material.earned (h.launch_curlSource i 0)
      (h.allowed 0) (h.velocity_eq ag 0)) (t, y))

omit ag in
lemma blown (a : Agreement x true) (v : Start x) : Blown x where
  euler σ := by
    have ready := Hotel.ready le_rfl
    have k : MovingDomain.Inset lodge.W sparkCore :=
      ready.inset.mono subset_rfl (inter_subset_left.trans (yard_mono (by norm_num)))
    have c : Chart J lodge.S (J ×ˢ sparkCore) (x.Y σ) := { (h.change σ).material with
      inlage := Inlage.prod ready.open_time ready.open_W k }
    have s : CurlSource lodge.S (J ×ˢ sparkCore) (axialForm (launch x true σ)) :=
      ⟨(h.launch_curlSource true σ).reg, fun _ hp nz => ⟨hp.1, (h.wax.seal σ).curl nz⟩⟩
    exact c.euler s (h.allowed σ) (h.velocity_eq a σ) (h.move a v σ)
      ⟨vertical (x.μ true σ), rfl⟩
  launch σ := by
    rw [← MovingDomain.fibre_prod_of_mem first_mem lodge.W]
    exact (h.change σ).material.launch (h.launch_curlSource true σ) (h.allowed σ)
      (h.velocity_eq a σ) (h.move a v σ) start

end Playing
end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
