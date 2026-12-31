module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PadEstimate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WakeRegularityTiers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ElasticDrive.Pad

open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

/-! ## Axial regularity -/

section
variable {k : ℕ} {n : Ypk} {r : Run} {f g : Qpkt} {a x : ℝ}

/-- Normalized time cost. -/
lemma time_tier (hf : Tier k f a) : Tier k (P⁻¹ • dt f) (‖sig‖ * a) :=
  (hf.dt.smul _).mono (mul_le_of_le_one_left hf.dt.nonneg (by tfast))

lemma dep_tier (hn : Tier k n a) : Tier k (dep n) a :=
  ((hn.vert (vert_uppY _)).neg.vert vert_liftQ)

lemma DirectRun.v_tier [Base] (h : DirectRun false .narrow n r) : Tier k r.v 0 :=
  h.good.v.macro.quiet (fun i y hy hw => h.noSpin rfl i y hy hw.1)

/-- Costs of the motion variables on the wake. We include the
reciprocal to solve for axial derivatives. -/
structure Pace (k : ℕ) (r : Run) : Prop where
  u : Tier k r.u 1
  v : Tier k r.v 0
  m : Tier k r.m 1
  inverse : ∃ f, f * r.u = 1 ∧ Tier k f 1

open Compact in
lemma DirectRun.mkPace [Base] (h : DirectRun false .narrow n r)
    (hu : Tier k r.u 1) (hm : Tier k r.m 1) : Pace k r := by
  refine ⟨hu, h.v_tier, hm, ?_⟩
  have hq : ‖r.u * invSpeed - 1‖ < 1 := nearer (h.u.norm_const.trans_lt (by tfast))
  refine ⟨invSpeed * Ring.inverse (r.u * invSpeed), ?_, ?_⟩
  · rw [mul_comm _ r.u, ← mul_assoc, Ring.mul_inverse_cancel _ (near_unit hq)]
  · have hi : Tier k invSpeed 1 := Tier.flat
      (.mk₀ zero_le_one profile_invSpeed.macro (.of_norm inv_bound)) profile_invSpeed.dz _
    exact (hi.mul (((hu.mul hi).mono (one_mul _).le).inverse hq)).mono (one_mul _).le

lemma DirectRun.pace₀ [Base] (h : DirectRun false .narrow n r) : Pace 0 r :=
  h.mkPace
    (.mk₀ zero_le_one h.good.macro_u (.of_norm h.ou.norm_const))
    (.mk₀ zero_le_one h.good.macro_m (.of_norm h.om.norm_const))

namespace Pace

variable (h : Pace k r)
include h

lemma divide (hf : Tier k (r.u * f) x) : Tier k f x := by
  obtain ⟨g, he, hg⟩ := h.inverse
  have H := hg.mul hf
  rwa [← mul_assoc, he, one_mul, one_mul] at H

lemma spin (hf : Macro .narrow f) : Tier k (r.v * da f) 0 :=
  (h.v.mul (da_free hf)).mono (zero_mul _).le

lemma along (hf : Tier k f a) (hd : Tier k (dz f) x) (hx : ‖sig‖ * a ≤ x) :
    Tier k (r.along f) x := by
  apply Tier.add_same _ ((h.spin hf.macro).mono hd.nonneg)
  apply Tier.add_same _ ((h.u.mul hd).mono (one_mul _).le)
  exact (time_tier hf).mono hx

/-- With one order to spare, material derivative costs σ. -/
lemma spend (hf : Tier (k + 1) f a) : Tier k (r.along f) (‖sig‖ * a) :=
  h.along hf.prev hf.spend le_rfl

/-- Otherwise it costs 1. -/
lemma cheap (hf : Tier k f a) : Tier k (r.along f) a :=
  h.along hf hf.dz (mul_le_of_le_one_left hf.nonneg (by tfast))

lemma rr (hs : Tier k (r.along g) x) (hd : Tier k (r.along (r.along g)) a)
    (hi : Tier k (Ring.inverse (2 * g)) 1) (ha : x * x ≤ a) :
    Tier k (r.rr g) a := by
  apply Tier.sub_same
  · apply Tier.sub_same ((hd.mul hi).mono (mul_one _).le)
    exact ((hs.mul hi).pow 2).mono (by rw [mul_one, sq]; exact ha)
  · exact (h.v.pow 2).mono (by rw [sq, zero_mul]; exact hd.nonneg)

variable (hm : r.Motion g)
include hm

lemma axial (hf : Tier k (r.rr g * dz g) (‖sig‖ * 1)) : Tier k (dz r.u) (‖sig‖ * 1) := by
  apply h.divide
  have he : r.u * dz r.u =
      -(r.rr g * dz g) - (r.v * da r.u) - P⁻¹ • dt r.u := by
    rw [← hm.axial, Run.along, add_sub_cancel_right, add_sub_cancel_left]
  rw [he]
  exact (hf.neg.sub_same ((h.spin h.u.macro).mono hf.nonneg)).sub_same (time_tier h.u)

lemma density (hf : Tier k (dz r.u) (‖sig‖ * 1)) : Tier k (dz r.m) (‖sig‖ * 1) := by
  apply h.divide
  have he : r.u * dz r.m =
      -(P⁻¹ • dt r.m) - da (r.m * r.v) - r.m * dz r.u := by
    have H := hm.cont
    rw [show dz (r.m * r.u) = _ from pd_mul _ _ _] at H
    rw [mul_comm]
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_comm]
    exact neg_eq_of_add_eq_zero_right (by rw [← H]; abel)
  rw [he]
  apply Tier.sub_same _ ((h.m.mul hf).mono (one_mul _).le)
  exact (time_tier h.m).neg.sub_same
    ((da_free (h.m.macro.mul h.v.macro)).mono hf.nonneg)

end Pace

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]

lemma surf_tier (ht : Tier k n tierSize) : Tier k (surf n) 1 := by
  have ha : Tier k axis 1 := Tier.flat
    (.mk₀ zero_le_one (BaseLaw.axisRef_macro _) (.of_norm (BaseLaw.axisRef_norm _)))
    (BaseLaw.axisRef_dz _) _
  rw [surf_eq]
  exact (ha.vert vert_liftQ).add_same ((dep_tier ht).mono (by tfast))

lemma isurf_tier (hn : n ∈ domain .narrow) (ht : Tier k n tierSize) :
    Tier k (isurf n) 1 := by
  apply Tier.inverse _ (surf_close hn)
  rw [two_mul]
  exact (surf_tier ht).add_same (surf_tier ht)

lemma Pace.speed (h : Pace k r) (ht : Tier (k + 1) n tierSize) :
    Tier k (r.along (surf n)) (‖sig‖ * tierSize) := by
  rw [surf_along]
  exact h.spend (dep_tier ht)

lemma rr_tier (h : Pace k r) (hn : n ∈ domain .narrow) (ht : Tier (k + 1) n tierSize) :
    Tier k (r.rr (surf n)) (‖sig‖ * tierSize) :=
  let hs := h.speed ht
  h.rr hs (h.cheap hs) (isurf_tier hn ht.prev) (by tfast)

namespace DirectRun

variable (h : DirectRun false .narrow n r) (hn : n ∈ domain .narrow)
include h hn

lemma pace (ht : Tier k n tierSize) : Pace k r := by
  induction k with
  | zero => exact h.pace₀
  | succ k ih =>
    have p := ih ht.prev
    have hd := (rr_tier p hn ht).mul (surf_tier ht).spend
    have hu := p.axial (h.motion rfl) (hd.mono (by tfast))
    have hm := p.density (h.motion rfl) hu
    exact h.mkPace (p.u.bottom.promote hu) (p.m.bottom.promote hm)

lemma load_tier (ht : Tier (k + 1) n tierSize) : Tier k (r.load n) (‖sig‖ * tierSize) :=
  let p := h.pace hn ht.prev
  (p.m.mul (rr_tier p hn ht)).mono (one_mul _).le

end DirectRun

lemma tiers [PadPop] [PadPopBounds] [Solver] [SolverLaw] [Elastic] [Formula] :
    ElasticTiers where
  response hm _ ht := by
    rw [Formula.response, press_eq]
    have hn := domain_box hm
    have hl := (SolverLaw.direct (μ := false) (fun _ => rfl) hn).load_tier hn ht
    exact ((hl.vert vert_collect).red.smul _).mono
      (by rw [norm_neg]; tfast)

end

/-! ## Elasticity on a pair -/

open scoped Pointwise
variable [Challenge]

abbrev spare := cpowN (-400)

variable [Reference] {r : Duo Rows}

def stage : Set (Duo Rows) := {r | spinRow r ∈ ample}

section Domain

variable [Capacity] [Elastic] [DirectMap] [Rectification.Solver] [Demand] [ReferenceLaw]

lemma stage_spare (hr : r - seedRows ∈ spare • rowBox) : r ∈ stage := by
  have hb : r ∈ rowBox := by
    have hd := box_row.smul_subset (by tfast) hr
    rw [← sub_add_cancel r seedRows]
    exact box_row.add hd seed_rows
  refine ⟨⟨fun w => domain_box (hb.1 w _), domain_box (hb.2 _)⟩, fun w => ?_⟩
  rcases hr with ⟨d, hd, he⟩
  change WOver ((r - seedRows) w .spin).n _ _ _
  rw [← he]
  exact ((mass_n (domain_box (hd.1 w .spin))).bound.smul spare).mono (by cost_le)

lemma stage_mem : elasticDomain ⊆ stage :=
  fun _ hr => stage_spare (box_row.smul_mono (by tfast) hr)

end Domain

variable [Base] [PadPop] [Paired]

def whole (r : Duo Rows) (w : World) :=
  press ((solveFull (spinRow r) w).load (spinRow r w))

@[implicit_reducible] def op : ElasticOp := ⟨whole⟩

section
variable [Solver]
variable [PairedLaw] [KPop] [DPop] [BaseLaw]

lemma rig_whole : RigOn whole stage := by
  have hn : RigOn spinRow stage := .pi fun w => ((rigOn_apply (t := stage) w).apply .spin).fst
  have hr := PairedLaw.rig.comp hn (fun _ h => h)
  exact .pi fun w =>
    Asymptotic.RigOn.pmap (rig_load (hr.apply w) (hn.apply w) (fun _ h => h.1.1 w)) pressL

variable [PadPopBounds]

lemma bound_whole (hr : r ∈ stage) : Fits (whole r) (Real.exp 100) := by
  have hn := PairedLaw.full hr
  have hl : Fits _ _ := ⟨hn.load, fun w => (hn.good w).load (hr.1.1 w)⟩
  exact ((vert_collect.fits hl).red.smul (-shadeCoeff)).mono (by rw [norm_neg]; tfast)

end

/-! ### Shrinking to the elastic domain -/

variable [Capacity] [Elastic] [DirectMap] [Rectification.Solver] [Demand] [ReferenceLaw]

lemma formulaOK : letI := op; FullFormula := by
  let := op
  exact ⟨fun h => stage_mem h, fun _ _ => rfl⟩

variable [Solver] [PairedLaw]

section
variable [Formula]

lemma dryOK : letI := op; ElasticDryLaw := by
  let := op
  constructor
  · intro r hr
    change whole r _ = _
    rw [Formula.response, whole, (PairedLaw.full (stage_mem hr)).dry]
    rfl
  · intro r hr he
    have he' : spinRow r .dry = spinRow r .wet :=
      congrArg (fun v : Rows => (v .spin).n) he
    change whole r _ = whole r _
    rw [whole, whole, (PairedLaw.full (stage_mem hr)).pure he', he']

lemma whole_seed (w) : whole seedRows w = origin.elastic := by
  let := op
  let : ElasticDryLaw := dryOK
  have hr := nearbyRows.sub_elasticDomain nearby_seed_rows
  rw [ReferenceLaw.core.trial.elastic_eq]
  rcases w.dry_or_wet with rfl | rfl
  · exact ElasticDryLaw.dry hr
  · exact (ElasticDryLaw.pure hr rfl).symm.trans (ElasticDryLaw.dry hr)

end

variable [KPop] [DPop] [BaseLaw] [PadPopBounds]

lemma diff_whole (hr : r ∈ elasticDomain) :
    Fits (whole r - whole seedRows) (Real.exp (-0.41)) := by
  obtain ⟨g, hg, he⟩ := centered_schwarz rig_whole box_row (isBox_fits (Real.exp_pos _).le)
    (fun _ => bound_whole) (cpowN_pos _).ne' (fun h => stage_spare h)
    (θ := cpowN (-500)) (by tfast) (by tfast) hr
  rw [← he]
  exact (Fits.smul hg _).mono (by tfast)

variable [Formula] [ElasticLaw]

lemma whole_maps : MapsTo whole elasticDomain (duoSet elasticBox) := by
  intro r hr
  apply fits_iff_duo.mp
  rw [← sub_add_cancel (whole r) (whole seedRows)]
  have hs : Fits (whole seedRows) (Real.exp (-0.41)) := by
    rw [funext whole_seed, ReferenceLaw.core.trial.elastic_eq]
    have hb := ElasticLaw.paid ReferenceLaw.core.trial.direct
      (ReferenceLaw.core.trial.rows .spin)
    exact Fits.const hb.good (hb.bound.mono (by cost_le))
  exact ((diff_whole hr).add hs).mono (max_self _).le

variable [CoreLaw]

lemma opOK : letI := op; ElasticOpLaw := by
  let := op
  refine ⟨whole_maps, rig_whole.mono stage_mem, whole_seed, ?_⟩
  intro i r hi hr he w
  have hd : Direct true w.width := direct_mask _
  have ht := (CoreLaw.solve hd ((nearbyInput.subset hi).1 w)).2.trial
  rw [ht.elastic_eq]
  have hb := (nearbyRows.subset hr).1 w .spin
  apply Agree.trans _ (ElasticLaw.front hd hd hb (ht.rows .spin) (he w .spin).n)
  rw [Formula.response]
  have hn := PairedLaw.full (stage_mem (nearbyRows.sub_elasticDomain hr))
  exact press_agree stable_front.isOpen
    ((hn.front w).load stable_front.isOpen (domain_box hb) (domain_box hb) (.refl _ _))

end HarmonicTransfer.ElasticDrive.Pad

namespace HarmonicTransfer.ElasticDrive

theorem buildElasticTiers :
    WStep (BaseLaw PadPopBounds Pad.SolverLaw Pad.Formula) (: ElasticTiers) := by
  filter_upwards with _
  intros
  exact Pad.tiers

theorem buildOriginPad :
    WStep (CoreLaw ReferenceLaw SlowLaw) (: Pad.OriginPad) := by
  filter_upwards with _
  intros
  exact ⟨Pad.domain_box (ReferenceLaw.core.trial.rows _),
    (SlowLaw.slow ReferenceLaw.core ReferenceLaw.feed 0).row_rate _⟩

theorem buildElasticOp :
    WStep (BaseLaw PadPopBounds Pad.Formula ElasticLaw
      CoreLaw ReferenceLaw Pad.PairedLaw)
      (ElasticOp Pad.FullFormula ElasticDryLaw : ElasticOpLaw) := by
  filter_upwards with _
  intros
  exact ⟨Pad.op, Pad.formulaOK, Pad.dryOK, Pad.opOK⟩

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
