module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Signal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Vista
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.InducedField
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set Cadence VorticityClearance MovingDomain
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## A low-light estimate

For an interior time ball under a dwelling colour.
-/

section

variable [Scale] [p : Params]

open StressInverse MovingDomain Repinning Metric

variable {d : ProbeBudget} {s : Sky AsymptoticVector3} {R r : ℝ} {t : 𝓡}

variable [HarmonicTransfer.Return.Baseline] (c : d.World)
    (hs : s ∈ d.stars) (dw : s.color.Dwell R)
    (hw : 0 < s.color.width) (ax : s.axis = 0)
    (hr : 0 < r) (hlt : r < R) (ht : Metric.ball t R ⊆ s.color.period)
include c hs dw hw ax hr hlt ht

theorem batches {f : Vec} (hl : Lit s f) {A} (size : ∀ p ∈ d.D, ‖f p‖ ≤ A) :
    Batch (d.D ∩ (Metric.ball t R ×ˢ univ)) r f A := by
  have fibre {u x} (hu : u ∈ Metric.ball t R) : (u, x) ∈ d.D ↔ x ∈ s.dom :=
    by rw [← c.toClimate.sky_eq hs (ht hu)]; rfl
  have stable {u v : 𝓡} (hu : u ∈ Metric.ball t R) (h : ‖v - u‖ ≤ r) : v ∈ Metric.ball t R :=
    (IsUltrametricDist.dist_triangle_max v u t).trans_lt
      (max_lt (by rw [dist_eq_norm]; exact h.trans_lt hlt) hu)
  refine ⟨?_, ?_⟩
  · rintro u v x ⟨h, hu, _⟩ hle
    have hv := stable hu hle
    exact ⟨(fibre hv).mpr ((fibre hu).mp h), hv, trivial⟩
  rintro u x ⟨h, hu, _⟩
  have hx := (fibre hu).mp h
  obtain ⟨ni, slow⟩ := (dw.lit hw ax f).mp hl x hx
  have reg : DiscRegion 𝓡 (Metric.ball t R) (closedBall 0 r) := by
    refine ⟨closedBall_mem_nhds _ hr, fun _ v h hv z hz => stable h ?_⟩
    rw [add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg v) hz.le).trans
      (mem_closedBall_zero_iff.mp hv)
  refine DiscMap.cjet ?_ reg (ni.mono ht) hu
  intro y hy v hv
  obtain ⟨_, disc⟩ := slow y v ((mem_closedBall_zero_iff.mp hv).trans hlt.le)
    (fun _ hz => ht (reg.add_smul hy hv hz))
  exact ⟨disc.tate, fun hz => size _ ((fibre (reg.add_smul hy hv hz)).mpr hx)⟩

theorem low_light [NearlyInternal.ColKernelTheory]
    {v w} (cur : MovingDomain.Current d.D d.K d.Y v w)
    (light : d.Starry (MovingDomain.curlY d.Y v))
    {A} (price : MovingDomain.LineExtensionBound d.L (MovingDomain.curlY d.Y v) A)
    {x} (far : 1 < ‖x‖) :
    JetBound {v | ‖v‖ ≤ r} (fun u => MovingDomain.glow d.D d.Y v (u, x)) t
      (exp (p.B 290) ^ 3 * A) := by
  let S := d.D ∩ (Metric.ball t R ×ˢ univ)
  have i := c.layout.inlage.restrict (OpenRep.ball t R)
    (ht.trans (c.layout.epoch.period hs))
  have move : MovingDomain.Move S d.Y := cur.move.mono i.op inter_subset_left
  have source : Source S (d.K ∩ (Metric.ball t R ×ˢ univ)) (MovingDomain.curlY d.Y v) :=
    ⟨cur.reg_curl.mono inter_subset_left, fun _ h hn => ⟨cur.inside h.1 hn, h.2⟩⟩
  have jet := (beam_far .bs i move.toTravel (Real.exp_pos _).le
    (fun _ h => c.look.label _ h.1)
    (batches c hs dw hw ax hr hlt ht (c.ribbon.awake s hs).lit
      (fun _ h => (c.look.safe _ h).here))
    source price.nonneg
    (batches c hs dw hw ax hr hlt ht (light s hs) (fun _ h => price.bound h))
    far).2 t (mem_ball_self (hr.trans hlt))
  change JetBound _ (fun u => MovingDomain.emitOp NearlyInternal.cBs S d.Y _ (u, x)) .. at jet
  rw [← move.glow_emit] at jet
  refine (jet.mono_set fun _ hv => mem_closedBall_zero_iff.mpr hv).congr ?_
  filter_upwards [ball_mem_nhds t (hr.trans hlt)] with u hu
  change MovingDomain.freeze (MovingDomain.glow _ _ _) u x =
    MovingDomain.freeze (MovingDomain.glow _ _ _) u x
  have eq : MovingDomain.fibre S u = MovingDomain.fibre d.D u :=
    Set.ext fun _ => and_iff_left ⟨hu, trivial⟩
  rw [MovingDomain.freeze_glow, MovingDomain.freeze_glow, eq]

end

/-!
## Lit curls
-/

section
open StressInverse

variable [Scale] [Params] {d : ProbeBudget}

lemma curl_ref (c : d.Climate) :
    d.Starry (MovingDomain.curlY d.Y (MovingDomain.dot d.Y)) := by
  intro s hs
  refine Lit.pi fun i => ?_
  simp only [MovingDomain.curlY, axial_apply]
  exact (c.ribbon.skew s hs).entry _ _

lemma curl_glass [HarmonicTransfer.FarApart] [EpochAPI]
    (c : d.Climate) {v} (h : d.Glass v) :
    d.Starry (MovingDomain.curlY d.Y v) := by
  intro s hs
  have j := (h.jacY c).lit s hs
  refine Lit.pi fun i => ?_
  simp only [MovingDomain.curlY, axial_apply]
  exact (j.entry _ _).sub (j.entry _ _)

end

/-!
## Applying with the dark mode moon
-/

open PortEnvironment Tests ExchangeMoments

section
variable [Scale] [p : Params]

section
wvariable Settled

abbrev sky := Era.moon InsertionBounds.moon

lemma dark : sky ∈ (desk true).stars := by
  rw [station_eq]
  exact Or.inr ⟨InsertionBounds.moon, rfl, rfl⟩

end

wvariable Cuts.Gates Cuts.OK

lemma dawn {t} (ht : t ∈ veil) : t2.gate nodeV ≤ t := by
  rw [← Cuts.Gates.v]
  exact (moderate_tv.col_le moderate_tb tv_lt_tb.le).trans ht.1.le

wvariable HarmonicTransfer.FarApart GridOK Settled

open Atlas.Publish

lemma night {t} (ht : t ∈ veil) :
    Metric.ball t Era.low ⊆ InsertionBounds.moon.period := by
  intro u hu
  rw [Color.period, Settled.moon.start, Settled.moon.stop]
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have early : t ≤ 0.30 := ht.2.le.trans
    (sub_le_self _ (div_nonneg (inv_nonneg.mpr (cpowN_pos _).le) (by norm_num)))
  refine ⟨(Fringe.lower ((Fringe.ball' hu).of_le (dawn ht))
    (GridOK.timed₂.laws.start_lt GridOK.v.lt.le) ?_).le,
    (Fringe.upper ((Fringe.ball hu).trans_le early) ?_ ?_).le⟩
  · rw [GridOK.timed₂.laws.norm_start GridOK.v.lt.le, GridOK.timed₂.speed]
    tfast
  · rw [Era.rise, one_mul]
    exact lt_add_of_pos_right _ (cpowN_pos _)
  · rw [Era.rise, one_mul, add_sub_cancel_left]
    tfast

wvariable Atlas.Publish

lemma veil_sub : veil ⊆ (desk true).U :=
  fun _ ht => (world true).layout.epoch.period dark
    (night ht (Metric.mem_ball_self (Real.exp_pos _)))

def SlowBeam (y : AsymptoticVector3) (f : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop :=
  RegularOn (fun t => f (t, y)) veil ∧
    ∀ t ∈ veil, JetBound {v | ‖v‖ ≤ exp (-p.S 204.5)} (fun u => f (u, y)) t tint

abbrev beam := MovingDomain.glow (desk true).D (desk true).Y
abbrev vel := MovingDomain.dot (desk true).Y

section
wvariable Vanguard Routes Archive Footage Gallery.Recalled Success Showtime Gold
open ReturnCalibration Cage

/-- On the veil at exterior points: use that station housing does not
change exterior velocity (even through final layer). -/
lemma real_wind {t} (ht : t ∈ veil) {y} (hy : 1 < ‖y‖) :
    Basin.wind t y = beam vel (t, y) + beam Scrip.gold.1.v (t, y) := by
  have hour := (world true).timing.hours (veil_sub ht)
  have band : t ∈ (LaunchDepth.Track.suffixBand t2) nodeV := subset_thicken (Real.exp_pos _) (dawn ht)
  have recall := Gallery.Recalled.late ⟨hour,
    Routes.routes₂.suffix_anti GridOK.fv.le GridOK.v.lt.le band⟩
  have shown : t ∈ span :=
    ⟨hour, by rw [Routes.routes₂.path GridOK.v.lt.le]; exact Or.inr band⟩
  have patch : t ∈ VV.route.patch 0 nodeV :=
    SupplementaryPaths.Roll.mem_patch (VV.route.station.symm ▸ shown) band
  rw [← recall, Footage.forecast, (Archive.plays Footage.shows).source_patch _ le_rfl _ patch,
    Picture.piece, ite_eq_right (lt_irrefl _),
    SupplementaryPaths.lighting₂.full_suffix GridOK.timed₂ GridOK.v.pos GridOK.v.lt.le band, one_smul]
  have stage := Showtime.pass ⟨Success.here, _, Success.closed⟩
  rw [Gold.snap_eq, stage.exterior 0 _ shown y (fun h => hy.not_ge h.here)]
  congr 1
  have day := veil_sub ht
  rw [desk_U] at day
  unfold beam vel
  rw [desk_D, show (desk true).Y = _ from Atlas.Publish.y]
  exact congrFun (Vanguard.self 0 t day).symm y

end

variable [NearlyInternal.ColKernelTheory]

lemma slow {v w}
    (cur : MovingDomain.Current (desk true).D (desk true).K (desk true).Y v w)
    (light : (desk true).Starry (MovingDomain.curlY (desk true).Y v))
    {A} (price : MovingDomain.LineExtensionBound (desk true).L (MovingDomain.curlY (desk true).Y v) A)
    (cheap : exp (p.B 290) ^ 3 * A ≤ tint)
    {y} (hy : 1 < ‖y‖) : SlowBeam y (beam v) := by
  refine ⟨(cur.reg_glow (world true).layout.inlage).comp
    (RegularOn.id.prod (.const y)) (fun _ h => ⟨veil_sub h, trivial⟩), fun t ht => ?_⟩
  apply JetBound.mono _ cheap
  exact low_light (world true) dark Settled.moon.dwell
    (show 0 < InsertionBounds.moon.width by rw [Settled.moon.width]; exact zero_lt_one)
    rfl (Real.exp_pos _) (by tfast) (night ht) cur light price hy

section
wvariable Vanguard

lemma reference {y} (hy : 1 < ‖y‖) : SlowBeam y (beam vel) := by
  have cur : ∃ w, MovingDomain.Current (desk true).D (desk true).K (desk true).Y vel w := by
    rw [vel, station_eq, Atlas.Publish.y]
    exact ⟨_, (Vanguard.law 0).toCurrent⟩
  obtain ⟨_, c⟩ := cur
  have w := (world true).toClimate
  exact slow c (curl_ref w) (w.curl w.belt.velocity) (by rw [desk_tier]; tfast) hy

end

wvariable Fair Success

variable [EpochAPI]

lemma pale {y} (hy : 1 < ‖y‖) : SlowBeam y (beam Scrip.pale.1.v) := by
  have w := (world true).toClimate
  have v := (Fair.road true).calm Success.early
  exact slow (Success.early.valid (Fair.road true).toOK).current
    (curl_glass w ⟨v.loan.filed, v.lit⟩) (w.curl v.loan) (by rw [desk_tier]; tfast) hy

end

section
variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart Atlas.Publish Settled Success Fair
variable [NearlyInternal.ColKernelTheory]

/-- Switching to pale costs the pose error times a modest rate. -/
lemma near (z) :
    ‖beam Scrip.gold.1.v z - beam Scrip.pale.1.v z‖ ≤ tintErr := by
  have cg := (Success.here.valid (Fair.road false).toOK).current
  have cp := (Success.early.valid (Fair.road true).toOK).current
  have w := Atlas.Publish.world true
  apply cg.glow_gap (fun _ h => (w.look.safe _ h).here) cp.reg_curl cp.inside
    (Real.exp_pos _).le _ z
  intro x hx
  have o := cg.move.isOpen.mem_nhds hx
  rw [← MovingDomain.curlY_sub (cg.reg.regAt o) (cp.reg.regAt o)]
  have m : (desk false).Money (Scrip.gold.1 - Scrip.pale.1) dues := Success.small.1
  exact ((w.toClimate.curl m.speed.loan).bound hx).trans (by rw [desk_tier, desk_tier]; tfast)

end

public theorem fog [NearlyInternal.ColKernelTheory] [EpochAPI] :
    WStep (HarmonicTransfer.FarApart GridOK Routes Settled Atlas.Publish Vanguard
      Fair Success Showtime Gold Archive
      Footage Gallery.Recalled Cuts.Gates Cuts.OK)
      (: Misted) := by
  filter_upwards
  intros
  refine ⟨fun y h => ?_⟩
  have far : 1 < ‖y‖ := by rw [h]; tfast
  obtain ⟨rv, cv⟩ := reference far
  obtain ⟨rp, cp⟩ := pale far
  refine ⟨_, rv.add rp, fun t ht => ((cv t ht).add (cp t ht)).mono
    (max_le le_rfl le_rfl), fun t _ ht => ?_⟩
  dsimp only
  rw [real_wind ht far, add_sub_add_left_eq_sub]
  exact near _

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
