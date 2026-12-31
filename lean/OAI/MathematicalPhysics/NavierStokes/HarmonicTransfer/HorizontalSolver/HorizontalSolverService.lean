module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalSolver.HorizontalSolverDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpoolMomentGuarantees
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets

/-!
# Running the solver in the actual release

We have a single-world solver on each compact strip and the two settings
from the post.

1. Compute the prescribed data at these settings.
2. Verify the conditions of the Release strip solver, using the actual setting.
3. Compare active compact return moments with the Engine, using the ideal
   setting for the latter.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.HorizontalSolver
open Analysis.AsymptoticField
open scoped FastPack

/-!
## Settings of the dial

We plug a scene into a dial. At zero knobs a banked lane yields the Engine
kit. At unit knobs, with amendments, a lane gets the inputs dictated by
the actual post. No estimates here.
-/

section
open Packet ElasticDrive Ride Dial

variable [Scale] [AxisymmetricTransport] [Vacuum]

namespace Rider

variable [Challenge] [Birth]

/-- The actual settings. -/
private structure SetUp (b : Block) (i : Strip) (p : Post) (w : World) (r : Rider) : Prop where
  b₀ : r.x.b₀ = playQ (AxisymmetricTransport.u b i - Compact.speed)
  v₀ : r.x.v₀ = 0
  m₀ : r.x.m₀ = playQ (AxisymmetricTransport.m b i + (p.scene w).inject b i)
  Y₀ : r.x.Y₀ = playQ (AxisymmetricTransport.Y b i)
  Z₀ : r.x.Z₀ = playQ (AxisymmetricTransport.Y b i)
  dY : r.x.dY = playQ (liftQ ((p.scene w).dY b)) + (p.scratch w).Y
  fz : r.x.fz = playQ (-gz (liftQ ((p.scene w).dp b))) +
    ((p.scratch w).fz - TrigonometricField.dz (p.scratch w).p)
  fa : r.x.fa = playQ (-da (liftQ ((p.scene w).dp b))) +
    ((p.scratch w).fa - Motion.da (p.scratch w).p)
  fm : r.x.fm = (p.scratch w).fm
  fresh : r.I = playQ ((p.scene w).inject b i)

end Rider

variable [ElasticDrive.Base] [Reference] [GratingSpectrum] [Birth]

section Scene
variable (b : Block) (i : Strip) (s : Scene) (a : 𝓡) (m : Scratch)

/-- Use the same knob for bed and gas. -/
private def tap : Dial := (offsets b s, (a, a), m)

local notation "d" => tap b s a m

omit [ElasticDrive.Base] in
private theorem pour :
    (d).fresh b i =
      let dose₀ := dose b i s.gr
      playQ (dose₀ + a • (s.inject b i - dose₀)) := by
  have e : (d).data = s.gr := add_sub_cancel _ _
  rw [fresh_eq, birthCorrection, e]
  have eq : (d).bed = a := rfl
  rw [eq]
  dsimp only
  unfold dose Scene.inject
  split
  · rfl
  · rw [sub_self]

/-- The two settings agree on how the scene changes and amendments
enter; only the knob-dependent parts differ. -/
private theorem fields : (d).load b i =
    ((a • playQ (AxisymmetricTransport.u b i - Compact.speed), 0,
      playQ (free b i) + a • playQ (AxisymmetricTransport.m b i - free b i) + (d).fresh b i),
     (playQ (liftQ (sheet b)) + a • playQ (AxisymmetricTransport.Y b i - liftQ (sheet b)),
      a • playQ (AxisymmetricTransport.Y b i),
      playQ (liftQ (s.dY b)) + m.Y),
     (playQ (-gz (liftQ (s.dp b))) + (m.fz - TrigonometricField.dz m.p),
      playQ (-da (liftQ (s.dp b))) + (m.fa - Motion.da m.p), a • m.fm)) := by
  have z (f : PhysQ) : playQ 0 + f = f := by rw [playQ.map_zero, zero_add]
  have eq : (if AxisymmetricTransport.banked b i then (d).bed else (d).gas) = a := by split <;> rfl
  have mass := load_m d b i
  rw [density, eq] at mass
  have p_merge (g : Qpkt →L[𝓒] Qpkt) (f) :
      playQ (-g (liftQ (staticP b))) + (-playQ (g (liftQ (d).1.p)) + f) =
      playQ (-g (liftQ (s.dp b))) + f := by
    have e : staticP b + (d).1.p = s.dp b := add_sub_cancel _ _
    rw [← add_assoc, ← playQ.map_neg, ← playQ.map_add, ← neg_add,
      ← g.map_add, ← liftQ.map_add, e]
  have y : playQ (liftQ (staticY b)) + (d).dy = playQ (liftQ (s.dY b)) + m.Y := by
    have e : staticY b + (d).1.dY = s.dY b := add_sub_cancel _ _
    rw [Dial.dy, ← add_assoc, ← playQ.map_add, ← liftQ.map_add, e]
    rfl
  -- Specify the common values to avoid expensive defeq checks between
  -- identically indexed projections from different large tuples.
  exact Prod.ext
    (Prod.ext (z ((d).drift b i)) (Prod.ext (z 0) mass)) (Prod.ext
    (Prod.ext (Eq.refl (playQ (liftQ (sheet b)) + (d).warp b i)) (Prod.ext (z ((d).height b i)) y))
    (Prod.ext (p_merge gz _) (Prod.ext (p_merge da _) (load_fm d b i))))

end Scene

private theorem placed_setUp [Challenge] [Solver] [Wake.Factory] (b i p w) :
    Rider.SetUp b i p w (placed b i p w) := by
  have f : (tap b (p.scene w) 1 (p.scratch w)).fresh b i =
      playQ ((p.scene w).inject b i) := by
    rw [pour]; dsimp only
    rw [one_smul, add_sub_cancel]
  have h := fields b i (p.scene w) 1 (p.scratch w)
  rw [f] at h
  have merge (x y : Qpkt) : playQ x + playQ (y - x) = playQ y :=
    (playQ.map_add ..).symm.trans (congrArg _ (add_sub_cancel _ _))
  simp only [one_smul, merge] at h
  rw [← playQ.map_add] at h
  exact {
    b₀ := congrArg Kit.b₀ h
    v₀ := congrArg Kit.v₀ h
    m₀ := congrArg Kit.m₀ h
    Y₀ := congrArg Kit.Y₀ h
    Z₀ := congrArg Kit.Z₀ h
    dY := congrArg Kit.dY h
    fz := congrArg Kit.fz h
    fa := congrArg Kit.fa h
    fm := congrArg Kit.fm h
    fresh := f }

private theorem machine (b i s) :
    (tap b s 0 0).load b i = Kit.play (stage b i s.gr (s.dY b) (s.dp b)) ∧
    (tap b s 0 0).fresh b i = playQ (dose b i s.gr) := by
  have f : (tap b s 0 0).fresh b i = playQ (dose b i s.gr) := by
    rw [pour]; dsimp only
    rw [zero_smul, add_zero]
  refine ⟨?_, f⟩
  rw [fields, f]
  simp only [zero_smul, show Scratch.p 0 = 0 by rfl, show Scratch.fz 0 = 0 by rfl,
    show Scratch.fa 0 = 0 by rfl, show Scratch.Y 0 = 0 by rfl,
    ContinuousLinearMap.map_zero, sub_zero, add_zero]
  rw [← playQ.map_add]
  have z := playQ.map_zero.symm
  exact Prod.ext
    (Prod.ext z (Prod.ext z rfl)) (Prod.ext
    (Prod.ext rfl (Prod.ext z rfl))
    (Prod.ext rfl (Prod.ext rfl z)))

/-- At the ideal setting a banked lane runs the Engine. -/
private theorem horse_ideal [Challenge] [Solver] [Wake.Factory] (b : Bank) (p : Post) (w : World) :
    horse (block b) .rc (ideal (block b) p w) =
    let a := (p.scene w).engine.drive b
    ⟨a.wakeKit b, a.wakeRun b, playQ (a.injection b)⟩ := by
  change horse _ _ (tap _ _ 0 0) = _
  rw [horse, studio_eq, (machine ..).1, (machine ..).2]
  cases b <;> rfl

end

/-!
## Service on a compact strip

We supply the compact strip solver (`solve`), using the visit at
the actual setting. This setting gives:
* the exact equations of the post as a rewriting of the riding
  equations (subtracting Bed terms; adding the injection into
  Bed does *not* change the momentum equations);
* the agreement, saddle (scalar transport), etc.;
* actual returned moment equal to the rider's bill.

Keeping the same settings, we also obtain anchoring at canonical
references when building broad solutions; used for string length.
-/

section
open Packet Ride

section

variable [Scale]

/-! ## Reading the motion and the bill -/

namespace Rider

omit [Scale] in
private lemma align {R : Type} [CommRing R] (a b c d : R) :
    a * b - (c * b)^2 - d^2 = b * a - (b * c)^2 - d^2 := by
  rw [mul_comm a, mul_comm c]

private lemma now_rr {r : Rider} (h : r.x.Z = r.x.Y) :
    r.now.rr r.x.Y = r.x.rr r.y := by
  rw [Kit.rr, Kit.H, h]
  exact align _ _ _ _

private lemma old_D (r : Rider) (f : PhysQ) : r.old.D f = r.x.D₀ f := by
  rw [Motion.D, show r.old.w = 0 by rfl, zero_mul, add_zero]
  rfl

private lemma old_rr {r : Rider} (h : r.x.Z₀ = r.x.Y₀) :
    r.old.rr r.x.Y₀ = r.x.rr₀ := by
  simp only [Kit.rr₀, Kit.H₀, h, Motion.rr, old_D]
  exact align _ _ _ _

open PhysQ (sumQ)

private lemma sum_sub {w f g} (hf : Train w f) (h : Train w (f - g)) :
    sumQ f - sumQ g = sumQ (f - g) :=
  (hf.sumQ_sub (by simpa using hf.sub h)).symm

private lemma bill_eq [Challenge] {w a} {r : Rider}
    (h : r.Visit w a) (e : r.x.Z₀ = r.x.Y₀) (s : r.x.Z = r.x.Y) :
    r.now.mom r.x.Y - r.old.mom r.x.Y₀ = r.bill := by
  have press : Train w r.gnow := (h.m.mul h.rr).neg.train
  have flux := h.m.train.mul h.u.train
  have p : red (sumQ r.gnow) - red (sumQ r.gold) = red (sumQ r.g) :=
    (red.map_sub ..).symm.trans (congrArg red (sum_sub press h.g.train))
  rw [Motion.mom, Motion.mom, Motion.g, Motion.g, old_rr e, now_rr s]
  exact Prod.ext (sum_sub h.m.train h.n.train) (Prod.ext (sum_sub flux h.j.train) p)

end Rider

open ContinuousLinearMap renaming map_add → c_add, map_zero → c_zero

omit [Scale] in
private lemma row {G : Type} [AddCommGroup G] {D D₀ p p₀ s t f : G}
    (h : D₀ + p₀ + t = 0) (eq : D + s - (D₀ + t) - f = 0) {rhs}
    (total : p - p₀ + f = rhs) :
    D + p + s = rhs := by
  rw [add_right_comm] at h
  rw [add_right_comm, (sub_eq_zero.mp ((sub_sub ..).symm.trans eq)),
    eq_neg_of_add_eq_zero_left h, ← total]
  abel

variable [Challenge] [AxisymmetricTransport] [Vacuum] [Birth]

namespace Rider.SetUp
variable {b : Block} {i : Strip} {p : Post} {w : World} {r : Rider}
  (h : r.SetUp b i p w)
include h

private lemma contour : r.x.Y = p.Y b i w := by
  rw [Kit.Y, h.Y₀, h.dY, Post.Y, Scene.Ybase, playQ.map_add, add_assoc]

private lemma e₀ : r.x.Z₀ = r.x.Y₀ := h.Z₀.trans h.Y₀.symm
private lemma e : r.x.Z = r.x.Y := congrArg (· + r.x.dY) h.e₀

private lemma u₀ : r.x.u₀ = playQ (AxisymmetricTransport.u b i) := by
  rw [Kit.u₀, h.b₀, Grid.speed_PhysQ, playQ.map_sub, add_sub_cancel]

private lemma bed : r.old = AxisymmetricTransport.motion b i := by
  have m : r.old.m = playQ (AxisymmetricTransport.m b i) := by
    change r.x.m₀ - r.I = _
    rw [h.m₀, playQ.map_add, h.fresh, add_sub_cancel_right]
  exact Prod.ext (Prod.ext h.u₀ h.v₀) (Prod.ext rfl m)

private lemma actual_bill {a} (s : r.Visit w.width a) :
    p.returnMom b i w r.now = r.bill := by
  rw [Post.returnMom, ← h.contour, ← h.bed, ← h.Y₀]
  exact bill_eq s h.e₀ h.e

variable [BedLaneLaw] [BedEst]

private lemma rest :
    r.old.res r.x.Y₀ (playQ (gz (AxisymmetricTransport.p b i)))
      (playQ (da (AxisymmetricTransport.p b i))) = 0 := by
  rw [h.bed, h.Y₀, ← AxisymmetricTransport.play_lane]
  have k := BedLaneLaw.eqs b i
  rw [Lane.play_res _ _ (near_unit (AxisymmetricTransport.small_Y b i)),
    k.axial, k.angular, k.continuity, c_zero]
  rfl

private lemma base_cont :
    Grid.dt r.old.m + Grid.dz r.old.j = 0 := by
  have d : TrigonometricField.dt r.old.m + TrigonometricField.dz r.old.j +
      Motion.da (r.old.m * r.old.v) + Motion.dq (r.old.m * r.old.w) = 0 :=
    congrArg Run.dm h.rest
  rwa [show r.old.v = 0 from h.v₀, show r.old.w = 0 by rfl,
    mul_zero, c_zero, c_zero, add_zero, add_zero] at d

variable [GratingSpectrum] [BirthLaw] (hg : GrateShape w.width (p.scene w).gr)
include hg

omit [BedLaneLaw] [BedEst] in
private lemma fresh_cont :
    Grid.dt r.I + Grid.dz (r.I * r.x.u₀) = 0 := by
  rw [h.u₀, h.fresh, Grid.dt_PhysQ, Grid.dz_PhysQ, mul_comm,
    ← Lane.playQ_mul, ← playQ_dt, ← playQ_dz, ← c_add]
  unfold Scene.inject
  split
  · next e =>
      obtain ⟨rfl, rfl⟩ := e
      rw [BirthLaw.cont hg, c_zero]
  · rw [mul_zero, c_zero, c_zero, add_zero, c_zero]

private lemma cont₀ : r.x.cont₀ = 0 := by
  have m : r.x.m₀ = r.old.m + r.I := (sub_add_cancel _ _).symm
  rw [Kit.cont₀, h.v₀, mul_zero, Grid.da_PhysQ, c_zero, add_zero, m, add_mul,
    Grid.dt_PhysQ, Grid.dz_PhysQ, c_add, c_add, add_add_add_comm]
  exact (congrArg₂ _ h.base_cont (h.fresh_cont hg)).trans (add_zero _)

/-- The Kit equation is exactly the desired equation with Bed subtracted. -/
private lemma res (eq : r.x.residual r.y = 0) :
    r.now.res (p.Y b i w) (p.pz b i w) (p.pa b i w) = (p.scratch w).force := by
  have base := h.rest
  rw [Motion.res, old_rr h.e₀, old_D, old_D] at base
  rw [Kit.residual, h.e, h.e₀, h.cont₀ hg, h.fm, sub_zero] at eq
  have add (d : Qpkt →L[𝓒] Qpkt) (m f : PhysQ) :
      let p₂ := liftQ ((p.scene w).dp b)
      (playQ (d ((p.scene w).pbase b i)) + m) - playQ (d (AxisymmetricTransport.p b i)) +
        (playQ (-d p₂) + (f - m)) = f := by
    dsimp only
    rw [Scene.pbase, c_add, c_add, add_sub_right_comm, add_sub_cancel_left,
      add_add_add_comm, playQ.map_neg, add_neg_cancel, zero_add, add_sub_cancel]
  rw [← h.contour, Motion.res, now_rr h.e]
  exact Prod.ext
    (row (congrArg Run.du base) (congrArg Run.du eq) (by rw [h.fz]; exact add gz _ _))
    (Prod.ext (row (congrArg Run.dv base) (congrArg Run.dv eq) (by rw [h.fa]; exact add da _ _))
      (sub_eq_zero.mp (congrArg Run.dm eq)))

variable [SceneRule] [SceneLaw]
    (hp : p ∈ Post.box b i) (hr : star (p.scene w).gr = (p.scene w).gr)
include hp hr

omit [BedLaneLaw] hg in
private lemma real_x : Kit.Rel Wake.Conj Wake.Conj r.x r.x := by
  have k := Post.Okay.scratch hp w
  have sp (v) : star (TrigonometricField.pd v (p.scratch w).p) = _ :=
    (TrigonometricField.pd_star ..).symm.trans (congrArg _ k.p.real)
  have lift {q : Ypk} (e : star q = q) : star (liftQ q) = liftQ q :=
    (vert_liftQ.star _).symm.trans (congrArg _ e)
  have c := SceneLaw.bounds (Post.Okay.scene hp)
  have pr := lift ((c.dp b).good w).real
  have pz := (gz_star _).symm.trans (congrArg _ pr)
  have pa := (da_star _).symm.trans (congrArg _ pr)
  have y := Wake.play_star (BedEst.base_Y b i).real
  have m : star ((p.scene w).inject b i) = (p.scene w).inject b i := by
    unfold Scene.inject; split
    · exact (BirthLaw.star _).symm.trans (congrArg _ hr)
    · exact star_zero _

  exact
    { b₀ := h.b₀.symm ▸ Wake.play_star
        (IsSelfAdjoint.sub (BedEst.base_u b i).real Compact.star_speed)
      v₀ := h.v₀.symm ▸ IsSelfAdjoint.zero _
      m₀ := h.m₀.symm ▸ Wake.play_star (IsSelfAdjoint.add (BedEst.base_m b i).real m)
      Y₀ := h.Y₀.symm ▸ y
      Z₀ := h.Z₀.symm ▸ y
      dY := h.dY.symm ▸ IsSelfAdjoint.add (Wake.play_star (lift ((c.dY b).good w).real)) k.Y.real
      fz := h.fz.symm ▸ IsSelfAdjoint.add (Wake.play_star (IsSelfAdjoint.neg pz))
        (.sub k.fz.real (sp _))
      fa := h.fa.symm ▸ IsSelfAdjoint.add (Wake.play_star (IsSelfAdjoint.neg pa))
        (.sub k.fa.real (sp _))
      fm := h.fm.symm ▸ k.fm.real }

private lemma weld (c : track b i = .compact)
    {s} (visit : r.Visit w.width s)
    (thin : ¬ AxisymmetricTransport.banked b i → Wake.Bound w.width thinRadius r.now.m) :
    p.Weld b i w r.now := by
  have real := visit.real (h.real_x hp hr)
  have m : star r.now.m = r.now.m := congrArg Motion.m real
  have vanish (x) (e : Grid.damp (R := PhysQ) x = 0) : r.now.w x = 0 := by
    change r.x.w r.y x = _
    rw [Kit.w, TrigonometricField.mul_apply, e, zero_mul]
  have fit {f k} (hf : Wake.Bound w.width k f) (e : star f = f) :
      TrackFit w.width (track b i) f k := by rw [c]; exact hf.fit e
  have s₀ := visit.silent
  exact {
    res := h.res hg visit.equation
    collar := fun _ hx edge => vanish _ (Wake.damp_collar hx edge)
    sil_u := by
      change TrigonometricField.Silent (r.x.u₀ + r.y.du - _)
      rw [h.u₀, add_sub_cancel_left]; exact s₀.du
    sil_v := by
      change TrigonometricField.Silent (r.x.v₀ + r.y.dv)
      rw [h.v₀, zero_add]; exact s₀.dv
    sil_w := (s₀.du.add (s₀.dv.mul_left _)).mul_left _
    sil_m := by
      change TrigonometricField.Silent (r.x.m₀ + r.y.dm - _)
      rw [h.m₀, add_sub_cancel_left]; exact s₀.dm
    u := fit visit.u (congrArg Motion.u real)
    v := fit visit.v (congrArg Motion.v real)
    w_fit := fit (visit.drift.mono (by tfast)) (congrArg Motion.w real)
    m := fit (visit.m.mono (by tfast)) m
    thin pe := fit (thin ((sleeping c).mp pe)) m
    far x hx far := vanish _ (by
      by_contra e
      have small := far.trans (Wake.damp_support hx e).2.1
      exact small.not_gt (by tfast))
    detuned ne := (ne c).elim }

end Rider.SetUp
end

/-! ## Service -/

open Wake

section
variable [Scale] [Challenge]

private lemma saddle [TransportLaw] {s : Reference} (hs : s.Good)
    (w : World) {S} (carry : ∀ l ∈ S, Carried w.width s l ∧ star l = l) :
    Saddle w.width .compact S := by
  intro spin
  obtain ⟨F, h⟩ := TransportLaw.retarded w hs spin
  refine ⟨F, fun r => ?_⟩
  have quiet : Ticket w.width .compact r ⊆ Quiet w.width :=
    fun _ hf => ⟨hf.1.trainBound.train, hf.2⟩
  constructor
  · intro l hl f hf
    obtain ⟨c, real⟩ := carry l hl
    have b := hf.1.trainBound
    exact ⟨h.solves c (quiet hf), ((h.bound c hf.2 b).mono
      (mul_le_mul_of_nonneg_right (by tfast) b.nonneg)).fit
        (h.real c (quiet hf) real hf.1.real), (h.quiet c (quiet hf)).2⟩
  · exact fun _ => h.rig.mono (fun _ hp => ⟨(carry _ hp.1).1, quiet hp.2⟩)

variable [AxisymmetricTransport] [ElasticDrive.Base]
  [Vacuum] [GratingSpectrum] [ElasticDrive.Reference] [Birth]
  [Solver] [Factory] [SceneRule] [Dispatch]

private lemma actual_mem {b i} (c : track b i = .compact) {p} (hp : p ∈ Post.box b i)
    (w : World) : actual b p w ∈ Dial.box w.width := by
  obtain ⟨k, h⟩ := Dispatch.settings c hp
  have disk := isDisk_duoSet Dispatch.disk
  have b := disk.add (disk.smul (show ‖entry‖ ≤ 1 by tfast) h) k
  rw [smul_inv_smul₀ (cpowN_pos _).ne', sub_add_cancel] at b
  exact b.1 w

private lemma placed_visit {b i} (c : track b i = .compact) {p} (hp : p ∈ Post.box b i)
    (w) : (placed b i p w).Visit w.width (studio b i) :=
  Dispatch.visit c w (actual_mem c hp w)

open ElasticDrive
variable [TransportLaw] [Loading]
  [BedEst] [BedLaneLaw] [BirthLaw] [SceneLaw] [Capacity] [Playbook]
  [SceneEngineLaw] [CastFullLaw]

public theorem service {b i} (c : track b i = .compact) :
    Service b i (solve b i) := by
  have weld (p) (hp : p ∈ Post.box b i) (w) : p.Weld b i w (placed b i p w).now := by
    have g := (CastFullLaw.good (SceneEngineLaw.full (Post.Okay.scene hp)) w .core).input
    exact (placed_setUp ..).weld g.gr.toGrateShape hp g.gr_real c (placed_visit c hp w)
      (fun off => Dispatch.thin c w (actual_mem c hp w) off rfl)
  exact {
    rig := RigOn.pi fun w => (Dispatch.rig c w).comp (Dispatch.project b i w)
      (fun _ hp => actual_mem c hp w)
    weld := weld
    saddle w := by
      rw [c]
      refine saddle (Loading.canonical b i).toGood w ?_
      rintro _ ⟨p, hp, rfl⟩
      have h := weld p hp w
      exact ⟨(placed_visit c hp w).carried,
        Prod.ext (Prod.ext h.u.real h.v.real) (Prod.ext h.w_fit.real h.m.real)⟩ }

end

public theorem anchored :
    WStep (Formula Loading Dispatch WideOnly) (: SheetCirculation.Anchored) := by
  filter_upwards
  intros
  constructor
  intro b i c
  rw [Formula.eqn b i c]
  exact ⟨_, Loading.canonical b i, fun _ hp => World.wet_wide ▸
    (placed_visit c hp .wet).carried⟩

end

/-!
## Assembling the compact-strip return estimate

At the ideal setting, the bill is the Engine response.
Bills are rigid and bounded (with startup weights) on the parameter disk.
But our two settings are P^−.30-close even in the sense of the paired disk.
Thus so are our bills, by rigid propagation.

Meanwhile the actual bill is the Spool return.
As both actual and ideal moments are independently known to be good,
this gives all the estimates of Wall.CompactReturns.
-/

section
open Packet ElasticDrive Ride

section
variable [Scale]

/-! ## Reading Engine bills -/

namespace Rider

variable [ElasticDrive.Base]

private lemma reply {b : Bank} {r : Rider} (fr : Free r.x)
    (m : r.old.m = playQ (Base.m b)) :
    Casting.reply b r.x r.y = r.bill := by
  have j : r.old.j = playQ (Base.m b * Compact.speed) := by
    rw [Kit.playQ_mul, Motion.j, m]
    change _ * r.x.u₀ = _
    rw [fr.u₀_eq]
    rfl
  rw [bill, n, m, Rider.j, j, g, gold, fr.rr₀_zero, mul_zero, neg_zero, sub_zero]
  rfl

end Rider

variable [Challenge] [ElasticDrive.Base] [AxisymmetricTransport]
  [Vacuum] [GratingSpectrum] [Reference] [Birth]
    [Solver] [Wake.Factory] [SceneRule]

section
variable [Capacity] [Playbook] [CastFullLaw] [SceneEngineLaw]

private lemma engine_reply (b) {p : Post} (hp : p ∈ Post.box (block b) .rc) (w : World) :
    let a := (p.scene w).engine.rows b
    a = (horse (block b) .rc (ideal (block b) p w)).bill ∧ a.Good w.width := by
  have s := SceneEngineLaw.full (Post.Okay.scene hp)
  have h := CastFullLaw.good s w b
  dsimp only
  rw [← CastFullLaw.output s w b, horse_ideal]
  have z := playQ.map_zero
  let a := (p.scene w).engine.drive b
  let r : Rider := ⟨a.wakeKit b, a.wakeRun b, playQ (a.injection b)⟩
  refine ⟨Rider.reply (b := b) (r := r) ⟨z, z, z, z⟩ ?_, h.output⟩
  change playQ (_ + _) - playQ _ = _
  rw [playQ.map_add, add_sub_cancel_right]

end

/-! ## Comparing responses -/

variable [Dispatch]

open Wall (prad)
open Set Dial

private lemma compare {b i} (c : track b i = .compact)
    {p : Post} (hp : p ∈ Post.box b i)
    (ga : ∀ w, (placed b i p w).bill.Good w.width)
    (gi : ∀ w, (horse b i (ideal b p w)).bill.Good w.width) :
    Wall.AgreeMom (fun w => (placed b i p w).bill)
      (fun w => (horse b i (ideal b p w)).bill) := by
  have t := IsTest.wOver (b := ySlab) (Cost.const_nonneg
    (show 0 ≤ freshCost from Real.exp_nonneg _)) tWeight univ
  have field (f : Mom → Ypk)
      (rig : ∀ w : World, RigOn (fun d => f (horse b i d).bill) (box w.width))
      (price : ∀ {w s} {r : Rider}, r.Visit w s →
        WOver (f r.bill) tWeight univ (.const freshCost))
      (good : ∀ {w} {z : Mom}, z.Good w → Packet.Good w (f z)) :
      Fits (fun w => f (placed b i p w).bill - f (horse b i (ideal b p w)).bill) (prad (-0.2)) := by
    obtain ⟨mem, step⟩ := Dispatch.settings c hp
    have h := duoSet_schwarz Dispatch.disk (fun _ => t.disk) (fun _ => t.closed)
      (fun _ => saturated_wOver _ _ _) rig
      (fun w _ hd => price (Dispatch.visit c w hd))
      (show ‖entry‖ < 1 by tfast) mem step
    have k := (dWOver_iff.mpr h).smul entry
    rw [smul_inv_smul₀ (cpowN_pos _).ne'] at k
    exact ⟨k.le (show ‖entry‖ * freshCost ≤ _ by tfast),
      fun w => (good (ga w)).sub (good (gi w))⟩
  exact {
    n := field Mom.n (fun w => (Dispatch.reports c w).fst)
      (fun h => h.n.sumQ) Mom.Good.n
    j := (field Mom.j (fun w => (Dispatch.reports c w).snd.fst)
      (fun h => h.j.sumQ) Mom.Good.j).mean
    g := field Mom.g (fun w => (Dispatch.reports c w).snd.snd)
      (fun h => h.g.sumQ.red h.g.train.sumQ.z) Mom.Good.g }

/-! ## Compact strip law -/

variable [Capacity] [Playbook] [CastFullLaw] [SceneEngineLaw]
  [Spool] [Formula] [Spool.ReturnGood]

private lemma agree (b) (p : Post) (hp : p ∈ Post.box (block b) .rc) :
    Wall.AgreeMom (Spool.returnMom (block b) .rc p) (fun w => (p.scene w).engine.rows b) := by
  have c := compact_lane b
  have eq (w) : Spool.returnMom (block b) .rc p w = (placed (block b) .rc p w).bill := by
    rw [Spool.returnMom, Formula.eqn _ _ c]
    exact (placed_setUp ..).actual_bill (placed_visit c hp w)
  have e := engine_reply b hp
  rw [funext eq, funext (fun w => (e w).1)]
  exact compare c hp
    (fun w => (eq w) ▸ Spool.ReturnGood.good _ _ hp w)
    (fun w => (e w).1 ▸ (e w).2)

end

public theorem compact :
    WStep (Dispatch SceneEngineLaw CastFullLaw
      Formula Spool.ReturnGood)
      (: Wall.CompactReturns) := by
  filter_upwards
  intros
  exact ⟨agree .core, agree .spin⟩

end

end HarmonicTransfer.HorizontalSolver

end

end OAI.MathematicalPhysics.NavierStokes
