module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Feedback
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Outflow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Observation of the change and assembly of the feedback

To the collar correction we attach weak observations at bore center.
The observation is tiny (by through extension); its time regularity
may be read separately, using the high/low cancellation from `Resolve`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Set Filter Topology EmissionCurve.Shoal

variable {t : 𝓡}

namespace Watch

/-! ## Cylinder observation -/

abbrev late := Segment.full

section
variable [ExRad]

abbrev tank := late.tile.prod (PhysicalExtension.cartTile .inner)

theorem hole (ht : t ∈ timeTile.dom) : (t, (0 : AsymptoticVector3)) ∈ tank.dom :=
  ⟨Segment.last_sub_full ht, PhysicalExtension.cart_zero_mem⟩

theorem reg_bore (ht : t ∈ timeTile.dom) (f : TrigonometricField tank) :
    RegularAt (cgrad univ fun y => f (t, y)) 0 :=
  ((f.jet (hole ht)).reg.comp ((RegularAt.const _).prod .id)).cgrad

variable [Capacity] (l : ObsKey degree)

def mark : TrigonometricField tank →L[𝓒] TrigonometricField tank :=
  TrigonometricField.pds
    ((l.word.map asymptoticUnitVec ++ [asymptoticUnitVec l.i]).map fun w => (0, w))

/-- Sample cylinder observation from a deep potential. -/
def bore : TrigonometricField tank →L[𝓒] TrigonometricField timeTile :=
  (TrigonometricField.restrict Segment.last_sub_full (fun _ h => h)).comp
    ((TrigonometricField.slice 0).comp (mark l))

set_option backward.isDefEq.respectTransparency false in
theorem bore_at (ht : t ∈ timeTile.dom) (f : TrigonometricField tank) :
    bore l f t = observe degree (cgrad univ fun y => f (t, y)) 0 l := by
  rw [bore, ContinuousLinearMap.comp_apply,
    TrigonometricField.restrict_apply _ _ _ ht, ContinuousLinearMap.comp_apply,
    TrigonometricField.slice_apply _ (hole ht).2 (hole ht).1,
      mark, TrigonometricField.pds_apply _ _ (hole ht),
    ← (f.jet (hole ht)).reg.cds_right, cds_append, cds_singleton]
  exact (reg_bore ht f).cdr.cds_apply _ _

theorem bore_slow {d : Delta} (h : d.Ready) :
    Cap.Slow .wide (bore l ((d.low .inner).deep late)) := by
  let f := (d.low .inner).deep late
  obtain ⟨M, hm⟩ : TrigonometricField.Rate 1 late.tFreq (TrigonometricField.slice 0 (mark l f)) :=
    (h.rate.pds late.rate_t.left _).slice PhysicalExtension.cart_zero_mem
  refine ⟨M, fun t ht => ?_⟩
  have ht' := Segment.last_sub_full ht
  refine ((hm t ht').congr ht ht' ?_).mono (Segment.t_pos ht').le (Segment.t_le ht') le_rfl
  filter_upwards [timeTile.isOpen.mem_nhds ht] with u hu
  exact TrigonometricField.restrict_apply Segment.last_sub_full (fun _ h => h) _ hu

end

/-! ## Sea observation -/

def center : 𝓡 →L[𝓡] AsymptoticVector3 :=
  (-(ContinuousLinearMap.id 𝓡 𝓡).smulRight U).smulRight (asymptoticUnitVec 2)

def track : 𝓡 →L[𝓡] 𝓡 × AsymptoticVector3 :=
  (ContinuousLinearMap.id 𝓡 𝓡).prod center

theorem norm_center (u) : ‖center u‖ = ‖u‖ * ‖U‖ := by
  change ‖(- (u * U)) • (asymptoticUnitVec 2 : AsymptoticVector3)‖ = _
  rw [norm_smul, norm_neg, norm_mul, norm_asymptoticUnitVec, mul_one]

theorem center_buffer (ht : t ∈ timeTile.dom) : ‖center t‖ ≤ buffer := by
  rw [norm_center]
  exact (mul_le_mul_of_nonneg_right (Time.norm_le ht) (norm_nonneg _)).trans (by tfast)

variable [Params] [EmissionCurve] [EmissionCurve.Props]

theorem center_clear (ht : t ∈ timeTile.dom) : EmissionCurve.Shoal.Clear (center t) 1 := by
  refine ⟨one_pos, fun a => ?_⟩
  rw [← add_zero (center t)]
  apply EmissionCurve.Track.aperture_clear (Time.norm_le ht) (by simp)
  exact (show ‖(0 : 𝓡)‖ < 1 by simp)

abbrev grounds := late.tile.dom ×ˢ domain

theorem grounds_open : IsOpen grounds := late.tile.isOpen.prod EmissionCurve.SolveTheory.domain_open

theorem grounds_track (ht : t ∈ timeTile.dom) : track t ∈ grounds :=
  ⟨Segment.last_sub_full ht, EmissionCurve.SolveTheory.clear_iff.mp ⟨_, center_clear ht⟩⟩

abbrev seaVel (f : JumpPair late) (y : 𝓡 × AsymptoticVector3) := (EmissionCurve.sea y.1 y.2 f).2

theorem reg_vel (f) : RegularOn (seaVel f) grounds := (EmissionCurve.JumpSolver.reg_sea f).snd

theorem reg_center (ht : t ∈ timeTile.dom) (f) : RegularAt (seaVel f) (t, center t) :=
  (reg_vel f).regAt (grounds_open.mem_nhds (grounds_track ht))

variable [Capacity] (l : ObsKey degree)

def row (f) (u : 𝓡) :=
  cds univ ((l.word.map asymptoticUnitVec).map fun w => (0, w)) (seaVel f) (track u) l.i

omit [Params] [EmissionCurve.Props] in
theorem row_jet {D : Set 𝓡} (h0 : 0 ∈ D)
    (hd : D ⊆ EmissionCurve.Shoal.rad (‖Om‖⁻¹)) {M} {f}
    (j : JetBound (D ×ˢ EmissionCurve.Shoal.rad 1) (seaVel f) (track t) M) :
    JetBound D (row l f) t M := by
  apply JetBound.apply _ _
  refine (j.cds _ ?_).comp ((PositiveOrderJetBound.id h0 Subset.rfl).clm track ?_)
  · intro v hv
    simp only [List.mem_map] at hv
    rcases hv with ⟨_, ⟨_, _, rfl⟩, rfl⟩
    exact ⟨h0, by simp [EmissionCurve.Shoal.rad, norm_asymptoticUnitVec]⟩
  · intro v hv
    refine ⟨hv, ?_⟩
    change ‖center v‖ ≤ _
    rw [norm_center]
    exact (mul_le_mul_of_nonneg_right (hd hv) (norm_nonneg _)).trans (by tfast)

theorem row_fits (f) : timeTile.Fits (row l f) := by
  refine ⟨((reg_vel f).cds_univ grounds_open _).apply _ |>.comp (RegularOn.id.clm track)
    (fun _ ht => grounds_track ht), ‖f‖ / min base base, fun t ht => ?_⟩
  exact row_jet l timeTile.zero_mem_cap
    (fun _ hv => (Time.mem_cap.mp hv).trans (by tfast))
    (EmissionCurve.JumpSolver.sea_basic f (Segment.last_sub_full ht) (center_clear ht)).v

/-- Sample physical observation at bore center (moving in station coordinates). -/
def helm (f : JumpPair late) : TrigonometricField timeTile :=
  .of _ (row_fits l f)

theorem helm_raw (f) (ht : t ∈ timeTile.dom) :
    helm l f t = row l f t :=
  TrigonometricField.of_apply _ (row_fits l f) ht

theorem helm_at (ht : t ∈ timeTile.dom) (f) :
    helm l f t = observe degree (fun y => seaVel f (t, y)) (center t) l := by
  rw [helm_raw _ _ ht, observe, (reg_center ht f).cds_right]
  rfl

theorem helm_disc {f : 𝓡 → JumpPair late} (hf : Disc f) : Disc fun z => helm l (f z) := by
  refine TrigonometricField.disc_iff.mpr (fun t ht => ?_)
  simp only [helm_raw _ _ ht]
  exact (Disc.cds_univ grounds_open (fun z _ => reg_vel (f z))
    (fun y _ => (hf.cmap (EmissionCurve.sea y.1 y.2)).snd) _ (grounds_track ht)).apply _

theorem helm_slow [FarApart] {M} {c} (h : Slow c M) :
    Cap.Slow .wide (helm l (c.pair late)) := by
  refine ⟨M / min yaw yaw, fun t ht => ?_⟩
  have h' := Segment.last_sub_full ht
  have j := row_jet l (D := {v | ‖v‖ ≤ ‖Om‖⁻¹}) (by simp; positivity) Subset.rfl
    ((EmissionCurve.JumpSolver.sea_bound (h.wallet h') h' (center_clear ht)).v.mono_set
      (fun _ hv => ⟨le_trans hv.1 (inv_anti₀ (Segment.t_pos h') (Segment.t_le h')), hv.2⟩))
  refine TrigonometricField.rateAt_of_jet ht Width.wide.tRate_pos (j.congr ?_) ?_
  · filter_upwards [timeTile.isOpen.mem_nhds ht] using fun _ => helm_raw _ _
  · intro u hu
    rw [smul_eq_mul, mul_one]
    exact hu

end Watch

open Watch ClearRoom

variable [Params] [EmissionCurve] [EmissionCurve.Props]

section
variable (ht : t ∈ timeTile.dom)
include ht

theorem glade : center t ∈ Metric.ball 0 notch ∩ domain :=
  ⟨mem_ball_zero_iff.mpr ((center_buffer ht).trans_lt (by tfast)), (grounds_track ht).2⟩

theorem within : ∀ᶠ x in 𝓝 (center t), x ∈ domain ∧ x ∈ fair ∧
    EmissionCurve.rimSide x = .inner := by
  have hb : center t ∈ fair := mem_fair.mpr ((center_buffer ht).trans_lt (by tfast))
  have hx := (glade ht).2
  have neg : EmissionCurve.rimGap (center t) < 0 := by
    refine lt_of_le_of_ne ?_ ((EmissionCurve.domain_iff (mem_fair.mp hb).le).mp hx)
    rw [EmissionCurve.rimGap, show area (center t) =
      0 by simp [area, Watch.center, asymptoticUnitVec], sub_nonpos]
    positivity
  filter_upwards [Metric.isOpen_ball.mem_nhds hb, EmissionCurve.SolveTheory.domain_open.mem_nhds hx,
    (EmissionCurve.regular_rimGap.continuousOn.continuousAt univ_mem) (gt_mem_nhds neg)]
    using fun x hb hd hn => ⟨hd, hb, ite_eq_left hn⟩

end

/-! ## News -/

variable [ExRad] [Inflator] {d : Delta} {e : EchoEnd}

section
variable [Capacity] (l : ObsKey degree)

/-- Same goal as in feedback. -/
abbrev news (d : Delta) (e : EchoEnd) : Cap.Goal :=
  fun l => TrigonometricField.build _ (telling d e l)

theorem news_eq (d e) :
    news d e l = helm l (patch d e late) - bore l ((d.total .inner).deep late) := by
  have h (t) (ht : t ∈ timeTile.dom) :
      (helm l (patch d e late) - bore l ((d.total .inner).deep late)) t = telling d e l t := by
    rw [TrigonometricField.sub_apply, helm_at l ht, bore_at l ht]
    rfl
  refine TrigonometricField.ext fun t ht => (TrigonometricField.build_apply ?_ ht).trans (h t ht).symm
  exact (TrigonometricField.fits _).congr (fun t => h t)

theorem news_at (d e) (ht : t ∈ timeTile.dom) : news d e l t = telling d e l t := by
  rw [news_eq, TrigonometricField.sub_apply, helm_at l ht, bore_at l ht]
  rfl

theorem news_disc [PagesTheory] {d : 𝓡 → Delta} {e : 𝓡 → EchoEnd}
    (hd : Disc d) (he : Disc e) :
    Disc (fun z => news (d z) (e z)) := by
  refine Disc.pi fun l => ?_
  simp only [news_eq]
  have f := hd.apply .inner
  exact (helm_disc _ (disc_patch hd he late)).sub
    (((f.fst.add f.snd).snd.apply late).cmap _)

/-- Physical velocity discrepancy, in the low representation. -/
abbrev signal (d : Delta) (e : EchoEnd) (t : 𝓡) := fun x => ((delta d e late).well t x).2

variable (ht : t ∈ timeTile.dom)
include ht

/-- Read the bore difference (in either high representation) from the signal. -/
theorem listen {f : JumpPair late} {p : ∀ i, Piece i}
    (h : ∀ x ∈ domain, x ∈ fair → EmissionCurve.sea t x f -
      (p (EmissionCurve.rimSide x)).wavelet late t x =
      (delta d e late).well t x) :
    RegularAt (signal d e t) (center t) ∧
    helm l f t - bore l ((p .inner).deep late) t =
      observe degree (signal d e t) (center t) l := by
  let v := cgrad univ (fun y => (p .inner).deep late (t, y))
  have germ : signal d e t =ᶠ[𝓝 (center t)] fun x => seaVel f (t, x) - v (liftX t x) := by
    filter_upwards [within ht] with x hx
    rw [signal, ← h x hx.1 hx.2.1, hx.2.2]
    rfl
  have z : liftX t (center t) = 0 := by simp [liftX, Watch.center, mul_comm t U]
  have a : RegularAt v (liftX t (center t)) := z ▸ reg_bore ht _
  have b := a.comp (RegularAt.id.add (RegularAt.const _))
  have c := (reg_center ht f).comp ((RegularAt.const t).prod .id)
  have k : cds univ (l.word.map asymptoticUnitVec) (fun x => v (liftX t x)) (center t) =
      cds univ (l.word.map asymptoticUnitVec) v (liftX t (center t)) :=
    cds_comp_add_right ..
  refine ⟨(c.sub b).congr germ, ?_⟩
  rw [observe, cds_congr_nhds germ, c.cdr.cds_sub b.cdr, k, z,
    helm_at _ ht, bore_at _ ht]
  rfl

end

namespace Inlet

variable [PagesTheory] [NearlyInternal.ColKernelTheory] [FarApart] [InflateAPI]
variable (h : Inlet d e)
include h

section
variable [Capacity] (l : ObsKey degree)
variable (ht : t ∈ timeTile.dom)
include ht

theorem play :
    RegularAt (signal d e t) (center t) ∧ news d e l t =
      observe degree (signal d e t) (center t) l := by
  rw [news_eq, TrigonometricField.sub_apply]
  exact listen l ht (fun _ => h.on_fair (Segment.last_sub_full ht))

omit ht in
theorem news_slow : Cap.Slow .wide (news d e l) := by
  have eq : news d e l =
      helm l ((mellow d e).pair late) - bore l ((d.low .inner).deep late) := by
    refine TrigonometricField.ext fun t ht => ?_
    rw [(h.play l ht).2, TrigonometricField.sub_apply]
    exact (listen l ht (fun x _ hx => by
      rw [← basin_fair hx]
      rfl)).2.symm
  rw [eq]
  exact (helm_slow l h.mellow_slow).sub (bore_slow l h.ready)

theorem news_bound : ‖news d e l t‖ ≤ small := by
  obtain ⟨reg, eq⟩ := h.play l ht
  rw [eq, observe]
  refine of_parts_le fun u hu => ?_
  obtain ⟨w, hw, g⟩ := (h.on_notch (Segment.last_sub_full ht)).fills u hu
  have germ : (fun x => skip u (signal d e t x)) =ᶠ[𝓝 (center t)] velocity w := by
    filter_upwards
      [(Metric.isOpen_ball.inter EmissionCurve.SolveTheory.domain_open).mem_nhds (glade ht)]
    exact fun _ hx => congrArg Prod.snd (hw.well hx).symm
  change ‖skip u _ _‖ ≤ _
  rw [← reg.cdr.cds_clm, cds_congr_nhds germ]
  refine (norm_le_pi_norm ..).trans ((g _ (glade ht).1).bound _ ?_)
  rintro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  rw [mem_closedBall_zero_iff, norm_asymptoticUnitVec]
  tfast

omit ht in
theorem news_small : ‖news d e‖ ≤ small :=
  (pi_norm_le_iff_of_nonneg
    (by tfast)).mpr fun _ => TrigonometricField.norm_le fun _ ht => h.news_bound _ ht

end

/-! ## Feedback -/

variable {s : Segment}

theorem sample (ht : t ∈ s.tile.dom) {z} (hz : ‖z‖ ≤ booth) (θ) :
    let a := world d e s .inner - d.self .inner s
    JetBound (s.directions (t, z)) (fun p => (atEye a p.1 p.2 θ).φ) (t, z) big ∧
    JetBound (s.directions (t, z)) (fun p => (atEye a p.1 p.2 θ).v.r) (t, z) big ∧
    ‖(atEye a t z θ).v‖ ≤ small := by
  rw [h.discrepancy]
  have hb : ‖z‖ ≤ scalePowerNorm 0.105 := hz.trans (by tfast)
  have m := eye_mem ht hb θ
  have j := eye_jet ht hb θ
  have u := h.mellow_slow.sky m.1 .inner m.2
  have l := fine_low (h.ready.low .inner) s _ ⟨m.1, locate_core ht hb⟩
  exact ⟨((u.φ.sub (l.φ _ m.2)).comp (f := fun p => eye p.1 p.2 θ) (x := (t, z)) j).mono
      (max_le (by tfast) (by tfast)),
    ((u.v.r.sub (l.r _ m.2)).comp (f := fun p => eye p.1 p.2 θ) (x := (t, z)) j).mono
      (max_le le_rfl (by tfast)),
    h.air_small m.1 ((locate_le ht (by tfast) hz).trans_lt (by tfast)) m.2 _⟩

/-- The echo hypotheses hold for discrepancy throughout the listening tube. -/
theorem clarity : Schwarz.Clear (fun s => world d e s .inner - d.self .inner s) :=
  let w := h.world_fit
  let b := self_winds h.ready .inner
  { chord := (w.chord _).sub b.chord
    blank := fun s => by simpa only [sub_zero] using (w.blank .inner s).sub (b.blank s)
    vac := fun s => ((w.vac s _).mono (fun _ hx => hx.1)).sub
      ((b.vac s).mono (fun _ hx => ⟨hx.1, hx.2.trans (by tfast)⟩))
    pot := fun _ _ ht _ hz θ => (h.sample ht hz θ).1
    vel := fun _ _ ht _ hz θ => (h.sample ht hz θ).2.2
    radial := fun _ => ⟨_, fun _ ht _ hz θ => (h.sample ht hz θ).2.1⟩
    mean := fun _ _ ht _ hz => h.discrepancy _ _ ▸ (h.routed ht).mean ht hz }

variable [Capacity] [Echo] [EchoAPI]

theorem quality : FeedbackFit d e where
  fit := echo_fit h.clarity h.news_slow h.news_small
  ring := echo_ring h.clarity (news d e)
  tell l t ht := by
    rw [feedback, echo_tell]
    exact news_at _ _ _ ht

omit h in
theorem feedbackAPI : FeedbackAPI where
  world_fit hh := Inlet.world_fit hh
  patch_disc := disc_patch
  world_disc := disc_world
  feedback_fit hh := hh.quality
  feedback_disc hh hd he :=
    echo_disc (fun z hz => (hh z hz).clarity)
      ((Disc.pi fun s => ((disc_world hd he).apply s).apply .inner).sub (self_disc hd _))
      (news_disc hd he)

end Inlet

end HarmonicTransfer.Schwarz
end

public section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField

theorem step_feedback [FiberEquations.PagesTheory] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart ExRad EmissionCurve.Props
      EchoAPI InflateAPI)
      (: FeedbackAPI) := by
  filter_upwards
  intros
  exact Inlet.feedbackAPI

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
