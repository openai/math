module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Compare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossLabel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossView
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Marked solutions: lifting, recovery, compatibility

* `PlateAPI`: relations between PEC and the tracking gauge, recovery
  of a marked solution via the wall identities in `Nick`.
* `InkAPI`: PEC residuals.

Preparation for the lift (converse):

* `Sheet.exact_source`, `Formal.vac_bottom`: the lifted fields
  satisfy CEFE (actual, resp. to all orders on the bottom). For the
  formal assertion, work on the interior and compare with a matter
  solution in a neighborhood.
* `Sheet.agree`: locality.
* `Formal.solution`: if supplied with a model on the wall
  (see `Port`), the formal lift works. Adjust the temporal gauge
  to be *actually* synced, using the wall retraction.
* Canonical Nick yields this model. Verify the wall frame
  construction. Key calculation (`Canonical.Point`): the lift matrix
  H is orthogonal and maps the normalized tractor to the pole, and
  tangential solder to differentials of H X. This is independent of
  Einstein: we get a genuine wall gauge even for merely formal
  solutions.
* `FormalAPI` and `SheetAPI`: lifts.
* `ThreadAPI`: for the local ODE gauge, solution on the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan _root_.Filter _root_.Matrix
open CEFE hiding adj skew
open _root_.Set hiding pair_comm
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
open scoped PolyFamily

variable {d : Drum} {B : Plate} {k : ℕ∞ω} {p : V 4} {u : V 4 → Raw}

/-! ## Recovery from a solution -/

namespace Recovery
open Drum WallPointCalc ShadowCalc

lemma zero (h : B.Sat d k u p) (hp : p ∈ d.wall) : (u p).I.Ω = 0 := by
  rw [(h.tracks hp).I, shadow_I_wall hp]
  exact (nick_head h.valid hp).adapted.Ω

lemma transverse (h : B.Sat d 1 u p) (hp : p ∈ d.wall) :
    fderiv ℝ (cap u).Ω p ≠ 0 := by
  intro hc
  have hg : Coord.gradUp (cap u).g (cap u).Ω p = 0 := by
    rw [Coord.gradUp, show (fun i => pd i (cap u).Ω p) = 0 by ext; simp [pd, hc], mulVec_zero]
  have hd := h.reg.self_of_nhds.differentiableAt one_ne_zero
  have e := h.exact_eq.normal_sq_at_zero (zero h hp)
  rw [← h.exact_eq.normal_at_zero hd (zero h hp), hg, mulVec_zero,
    mdot_eq_bil, bil_zero_left] at e
  exact zero_ne_one e

public lemma label_eq (u : V 4 → Raw) (h : B.Valid d k p) (hp : p ∈ d.wall) :
    label d (B.marked u) =ᶠ[𝓝 p] B.z ∘ d.retract :=
  (nick_retract h hp).mono fun _ h => Function.invFun_eq h.cyl

lemma ok [GemAPI] (hk : 1 ≤ k) (h : B.Sat d k u p) (hp : p ∈ d.wall) :
    LabelOK d (B.marked u) k p := by
  have he := label_eq u h.valid hp
  have pt : Point B d p (u p) := ⟨h.valid.of_le hk, hp, h.tracks hp⟩
  constructor
  · exact (h.valid.reg_z hp).self_of_nhds.congr_of_eventuallyEq he
  · rw [he.fderiv_eq]
    exact ⟨_, pow_pos pt.nick.pos _, fun _ _ => pt.metric⟩
  · rw [he.fderiv_eq]
    exact pt.time (by rw [tx_single_zero, dotProduct_single_one, conormal_zero])
      (join_eq_tx .. ▸ h.thread.time)

lemma marked_local [GemAPI] [LabelAPI] [BridgeAPI]
    {U : Set (V 4)} (low : 3 ≤ k) (high : k ≤ ∞) (hU : RelOpen U d.tube)
    (h : ∀ p ∈ U, B.Sat d k u p)
    (hpos : ∀ p ∈ interior U, 0 < (u p).I.Ω) :
    (B.marked u).Local k U := by
  have hk : 1 ≤ k := le_trans (by decide) low

  let W := B.marked u
  have hb : W.Basic k U := by
    apply LabelAPI.basic hU (le_trans (by decide) low) high
    · let O := interior {p | ContDiffAt ℝ k u p ∧ TimeFrame (u p).cof}
      have hO (p) (hp : p ∈ O) : ContDiffAt ℝ k u p ∧ TimeFrame (u p).cof := by
        have ha := interior_subset hp
        exact ha
      refine ⟨O, ?_, ?_⟩
      · intro p hp
        have s := h p hp
        exact mem_interior_iff_mem_nhds.mpr (s.reg.and
          ((cd_rawcof s.reg.self_of_nhds).continuousAt.eventually s.thread.toTimeFrame.eventually))
      · exact Rep.regular_of_sliced (fun p => (u p).metric) isOpen_interior
          (fun p hp => (cd_rawmetric (hO p hp).1).contDiffWithinAt)
          (fun p hp => (hO p hp).2.sliced)
    · exact cdNear_iff.mpr fun p hp => (h p hp).reg.mono fun _ hc =>
        (cdAt_iff_contDiffAt (flat 4) line).mpr (cd_rawIΩ hc)
    · intro p hp
      have hu := hU.mem p hp.1
      rw [nhdsWithin_eq_nhds.mpr (tube_mem_nhds (hU.subset hp.1) hp.2)] at hu
      exact hpos p (mem_interior_iff_mem_nhds.mpr hu)
    · exact fun p hp => zero (h p hp.1) hp.2
    · exact fun p hp => transverse ((h p hp.1).of_le hk) hp.2

  change W.Local k U
  constructor
  · have ht : ∀ p ∈ W.face U, W.h.time p (tx 1 0) :=
      fun p hp => (Upright.of_thread (h p hp.1).thread).time
    rw [LabelAPI.iff hb hU ht, LabelAPI.face hb hU]
    exact fun p hp => ok hk (h p hp.1) hp.2
  · refine ⟨hb.phys, ?_⟩
    intro p hp
    have hc := (h p (interior_subset hp)).reg.self_of_nhds
    have he : ∀ᶠ q in 𝓝 p, Exact u 1 q 0 :=
      (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hp)).mono fun q hq => (h q hq).exact_eq
    have eq : W.g.mat =ᶠ[𝓝 p] (cap u).physical := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      rw [Lor.mat, Wall.g_cone (hb.pos hq), Cap.physical, inv_pow]
      rfl
    rw [Mfd.ricci_flat, Coord.ricci_congr eq, eq.eq_of_nhds,
      (recover_vac (hc.of_le low) he (hpos p hp).ne').2, mul_one]

/-! ## PEC equivalence -/

lemma tracks_pec {w : V 4 → State} (hp : p ∈ d.wall) (h : (B.problem d).Sol d w p) :
    Tracks d B.H p ((B.problem d).raw w p) :=
  let hg := (traceGap_iff (h.valid.wallLaw hp).time).mp (h.bc hp)
  ⟨hg.1, hg.2.1⟩

lemma reg_pec [StateAPI] (hu : RegNear k u p) (ht : TimeFrame (u p).cof) :
    RegNear k (writeState u) p := by
  filter_upwards [hu, (cd_rawcof hu.self_of_nhds).continuousAt.eventually ht.eventually] with q hq ht
  rw [← stateOf_spatial_cof] at ht
  exact (cd_stateOf k ht).comp q (rawSpCL.contDiff.contDiffAt.comp _ hq)

end Recovery

open Drum Recovery

/-! ## Plate API -/

public lemma makePlateAPI [StateAPI] [WallDecode] [LabelAPI] [GemAPI]
    [GaugeAPI] [BridgeAPI] : PlateAPI where
  cd_shadowMap := ShadowCalc.cd_map
  cd_shadow := ShadowCalc.cd
  shadow_diff := ShadowCalc.diff_wall
  tracks_iff := ShadowCalc.tracks
  valid_problem := ShadowCalc.valid
  tag_marked := ShadowCalc.tag
  nick_gauge := ShadowCalc.nick_gauge_eq
  tracks_metric h hp hb := WallPointCalc.Point.metric ⟨h, hp, hb⟩
  zero_on_wall := Recovery.zero
  recover_local := marked_local
  tracks_of_sol := tracks_pec
  sat_of_full hv hw h hf :=
    ⟨hv, (hw.and hv.reg).mono fun _ h => Problem.cd_raw h.1 h.2,
      h.thread, hf.1, rfl, fun hp => tracks_pec hp h⟩
  reg_writeState := reg_pec
  raw_writeState {B d p _ u} h := by
    change (stateOf (u p).spatial).raw 1 (B.a p) = _
    rw [← h.temporal]
    apply recode_eq_self h.thread.toTimeFrame
    have he : (unsplitAt u p 0).H = 0 := congrArg Res.H h.exact_eq.eqn
    refine (sub_eq_zero.mp he).trans (show hTarget _ 0 = 0 from ?_)
    exact funext fun _ => Prod.ext rfl (smul_zero _)
  sol_writeState {B d p _ u} hk hp h := by
    have g := h.self_of_nhdsWithin hp
    obtain ⟨hs, -, hf⟩ := sol_decode (P := B.problem d) hp rfl rfl
      (h.mono fun _ h => ShadowCalc.valid hk h.valid)
      (g.reg.self_of_nhds.of_le hk) g.thread
      (h.mono fun _ h => h.exact_eq) (h.mono fun _ h => h.temporal) (fun _ => by
        filter_upwards [self_mem_nhdsWithin,
          h.filter_mono (nhdsWithin_mono p d.wall_subset_tube)] with q hq h
        exact ⟨(h.tracks hq).I, (h.tracks hq).A⟩) rfl
    exact ⟨hs, hf⟩

/-! ## Residual transfer -/

namespace Feed

/-- CEFE vacuum residual due to current. -/
def source (b : Raw × Current) : Res :=
  (0, 0, gSource b.1.I 0 - gSource b.1.I b.2, hTarget b.1.I.Ω b.2 - hTarget b.1.I.Ω 0)

lemma source_eq {Y : Current} (he : unsplitAt u p Y = 0) :
    unsplitAt u p 0 = source (u p, Y) := by
  suffices unsplitAt u p 0 - unsplitAt u p Y = source (u p, Y) by rwa [he, sub_zero] at this
  exact Prod.ext (sub_self _) (Prod.ext (sub_self _) (Prod.ext (add_sub_add_left_eq_sub ..)
    (sub_sub_sub_cancel_left ..)))

lemma source_zero (r : Raw) : source (r, 0) = 0 :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext (sub_self _) (sub_self _)))

lemma source_cd : ContDiff ℝ ∞ source := by
  unfold source
  poly_fam

lemma source_diff {x} : DifferentiableAt ℝ source x :=
  source_cd.contDiffAt.differentiableAt (by decide)

def meld (b : JetOne Raw × JetOne Current) : JetOne (Raw × Current) :=
  ((b.1.1, b.2.1), fun i => (b.1.2 i, b.2.2 i))

def slot := jetMap source ∘ meld

lemma slot_cd (b) : ContDiffAt ℝ ∞ slot b := by
  have h : ContDiffAt ℝ ∞ meld b :=
    (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst).prodMk
      (contDiffAt_pi.mpr fun i =>
        (contDiffAt_pi.mp contDiffAt_fst.snd i).prodMk (contDiffAt_pi.mp contDiffAt_snd.snd i))
  exact (cd_jetMap source_cd.contDiffAt).comp b h

lemma slot_zero (r) : slot (r, 0) = 0 := by
  let L := ContinuousLinearMap.inl ℝ Raw Current
  have e : source ∘ L = Function.const Raw 0 := funext source_zero
  have h := fderiv_comp r.1 source_diff L.differentiableAt
  rw [e, fderiv_const, L.fderiv] at h
  exact Prod.ext (source_zero _) (funext fun i => DFunLike.congr_fun h.symm (r.2 i))

variable {Y : V 4 → Current}

lemma slot_eq (hu : DifferentiableAt ℝ u p) (hy : DifferentiableAt ℝ Y p) :
    slot (jetOne u p, jetOne Y p) = jetOne (fun q => source (u q, Y q)) p := by
  have he : meld (jetOne u p, jetOne Y p) = jetOne (fun q => (u q, Y q)) p :=
    Prod.ext rfl (funext fun _ => (pd_prodMk hu hy).symm)
  rw [slot, Function.comp_apply, he, jetMap_apply source_diff (hu.prodMk hy)]
  rfl

@[expose] public def aOf (u : V 4 → Raw) (q : V 4) := (u q).A 0

public lemma cd_aOf (hu : ContDiffAt ℝ k u p) : ContDiffAt ℝ k (aOf u) p :=
  contDiffAt_pi.mp hu.snd.fst _

lemma resid_aux (hp : p ∈ d.tube)
    (h : ∀ᶠ q in 𝓝[d.tube] p, B.Ink d 2 u q (Y q))
    (hy : DifferentiableAt ℝ Y p) :
    (B.problem d).resid (writeState u) p =
      ({a := aOf u} : Problem).resid (writeState u) p ∧
    slot (jetOne u p, jetOne Y p) = jetOne (fun q => unsplitAt u q 0) p := by
  have g := h.self_of_nhdsWithin hp
  have hu := g.reg.self_of_nhds
  have hd := hu.differentiableAt (by decide)
  constructor
  · exact Problem.resid_congr rfl rfl g.temporal.symm
      (slowParts_congr_rel d.uniqueDiffOn_tube hp
        (g.valid.reg.self_of_nhds.differentiableAt (by decide))
        ((cd_aOf hu).differentiableAt (by decide))
        (h.mono fun _ h => h.temporal.symm))
      rfl rfl
  · rw [slot_eq hd hy]
    symm
    have he : (fun q => unsplitAt u q 0) =ᶠ[𝓝[d.tube] p] fun q => source (u q, Y q) :=
      h.mono fun _ h => source_eq h.exact_eq.eqn
    exact Prod.ext (he.eq_of_nhdsWithin hp) (parts_congr_rel d.uniqueDiffOn_tube hp
      ((Problem.cd_unsplit (k := 1) hu contDiffAt_const).differentiableAt one_ne_zero)
      (source_diff.comp _ (hd.prodMk hy)) he)

/-- Flatness given formal vacuum CEFE and agreement of the temporal gauge. -/
lemma resid_flat [DecodeAPI] [PlateAPI]
    (hu : RegNear ∞ u p)
    (ht : TimeFrame (u p).cof)
    (ha : Agree B.a (aOf u) p)
    (he : FlatAt (fun q => unsplitAt u q 0) p) :
    FlatAt ((B.problem d).resid (writeState u)) p := by
  have hw := (reg_writeState hu ht).self_of_nhds
  have hd : ((B.problem d).cof (writeState u) p).det ≠ 0 := by
    change ((stateOf (u p).spatial).cof (B.a p)).det ≠ 0
    rw [ha.val, aOf, stateOf_spatial_cof]
    exact ht.det
  apply (Problem.agree_resid (P := B.problem d) (Q := {a := aOf u})
    (.refl hw) ha (.const 0) rfl rfl hd).flat_left
  obtain ⟨f, hf, eq⟩ := decoded_residual

  let R := fun q => unsplitAt u q 0
  have hr : Agree (jetOne R) (fun _ => 0) p := by
    have hz : jetOne (fun _ : V 4 => (0 : Res)) = fun _ => 0 :=
      funext fun _ => Prod.ext rfl (funext fun _ => pd_const _)
    rw [← hz]
    exact he.agree.prodMk (.pi he.agree.pd)

  have h := (((Agree.refl (cd_jetOne (k := ∞) hu.self_of_nhds)).prodMk hr).post
    ((hf _ ht).1 ∞ _))
  have ht' := (cd_rawcof hu.self_of_nhds).continuousAt.eventually ht.eventually
  apply (h.flat_left (.congr .zero ?_)).congr
  · filter_upwards [hu, ht'] with q hu ht
    exact (eq u q (hu.of_le (by decide)) ht).symm
  · exact ht'.mono fun _ ht => (hf _ ht).2.symm

lemma flat_vac (hp : p ∈ d.tube)
    (h : ∀ᶠ q in 𝓝[d.tube] p, B.Ink d ∞ u q (Y q))
    (hy : FlatAt Y p) :
    FlatAt (fun q => unsplitAt u q 0) p := by
  have hu := (h.self_of_nhdsWithin hp).reg.self_of_nhds
  have hf := ((Agree.refl hu).prodMk hy.agree).post source_cd.contDiffAt
  exact (Agree.of_eq_rel d.uniqueDiffOn_tube hp (Problem.cd_unsplit hu contDiffAt_const)
      hf.left (h.mono fun _ h => source_eq h.exact_eq.eqn)).flat_left
    (hf.flat_left (.congr .zero (.of_forall fun _ => (source_zero _).symm)))

end Feed

open Feed

public lemma makeInkAPI [DecodeAPI] [PlateAPI] : InkAPI where
  resid_ink := by
    obtain ⟨f, hf, eq⟩ := decoded_residual
    refine ⟨fun b => f (b.1, slot b), fun r ht => ⟨fun y =>
        ((hf r ht).1 ∞ _).comp (r, y) (contDiffAt_fst.prodMk (slot_cd _)), ?_⟩, ?_⟩
    · exact (congrArg (fun s => f (r, s)) (slot_zero r)).trans (hf r ht).2
    intro B d u p Y hp h hy
    have g := h.self_of_nhdsWithin hp
    obtain ⟨h₁, h₂⟩ := resid_aux hp h hy
    dsimp only
    rw [h₁, h₂]
    exact eq u p g.reg.self_of_nhds g.thread.toTimeFrame
  flat_ink hp h hy := by
    have g := h.self_of_nhdsWithin hp
    exact resid_flat g.reg g.thread.toTimeFrame
      (.of_eq_rel (uniqueDiffOn_tube _) hp g.valid.reg.self_of_nhds (cd_aOf g.reg.self_of_nhds)
        (h.mono fun _ h => h.temporal.symm))
      (flat_vac hp h hy)
  corner_sat {B d u x} hx h := by
    have hp : tx 0 x ∈ d.tube := d.wall_subset_tube (by simpa [wall])
    have g := h.self_of_nhdsWithin hp
    have hw := (reg_writeState g.reg g.thread.toTimeFrame).self_of_nhds
    refine Problem.corner hx ?_ hw g.valid.reg.self_of_nhds contDiffAt_const
      (.refl (cd_slice hw))
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h] with q hq h
    exact (sol_writeState (by decide) hq h).1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makePlateAPI
  SmoothBranching.ADS.Sweep.Gauge.makeInkAPI

/-! ## Inputs for lifting a sheet -/

variable {W : Wall (flat 4)} {U : Set (V 4)} {s : V 4 → Mat 4 4}

namespace Sheet

variable (h : Sheet d W k U)
include h

public lemma basic : W.Basic k U := h.dirichlet.toBasic

public lemma high : k ≤ ∞ := h.basic.high

public lemma near_wall (hp : p ∈ U ∩ d.wall) :
    ∀ᶠ q in 𝓝[d.wall] p, q ∈ U ∩ d.wall :=
  inter_mem (nhdsWithin_mono p d.wall_subset_tube (h.tube.mem p hp.1)) self_mem_nhdsWithin

public lemma o_reg (hp : p ∈ U) : RegNear k W.Ω p :=
  (cdNear_iff.mp h.basic.cdNear p hp).mono fun _ => (cdAt_iff_contDiffAt (flat 4) line).mp

public lemma neg (hp : p ∈ U) : W.h.mat p 0 0 < 0 := by
  rw [← bil_single (W.h.mat p), ← tx_single_zero]
  exact (h.basic.good hp).neg (h.time p hp)

public lemma g_reg (hp : p ∈ U) : RegNear k W.h.mat p := by
  obtain ⟨_, hs, hr⟩ := h.basic.regularNear
  obtain ⟨_, ho, hc⟩ := Lor.regular_flat.mp hr
  exact (ho.eventually_mem (hs hp)).mono fun _ hq => hc.contDiffAt (ho.mem_nhds hq)

lemma sliced_near (hp : p ∈ U) : ∀ᶠ q in 𝓝 p, Sliced (W.h.mat q) := by
  obtain ⟨_, hs, hr⟩ := h.basic.regularNear
  filter_upwards [hr.isOpen.mem_nhds (hs hp), (h.g_reg hp).self_of_nhds.continuousAt.eventually
    (h.sliced p hp).eventually_symm] with q hq hg
  exact hg (hr.good q hq).isSymm

public lemma input (hp : p ∈ U) (hs : ContDiffAt ℝ k s p) :
    LiftAt k W.h.mat W.Ω s p :=
  ⟨(h.g_reg hp).self_of_nhds, (h.o_reg hp).self_of_nhds, hs, h.sliced_near hp⟩

public lemma lift_reg [LiftAPI] (N : Bool) {j} (hk : j+3 ≤ k)
    (hp : p ∈ U) (hs : RegNear k s p) :
    RegNear j (wallLift N W s) p := by
  filter_upwards [h.g_reg hp, h.o_reg hp, hs, (h.sliced_near hp).eventually_nhds]
    with q a b c d
  exact cd_lift _ (le_self_add.trans (hk.trans h.high)) (LiftAt.of_le ⟨a, b, c, d⟩ hk)

section
variable [LabelAPI]

public lemma face (hp : p ∈ U ∩ d.wall) : p ∈ W.face U :=
  (LabelAPI.face h.basic h.tube).symm ▸ hp

public lemma label (hp : p ∈ U ∩ d.wall) : LabelOK d W k p :=
  (LabelAPI.iff h.basic h.tube (fun p hp => h.time p hp.1)).mp h.dirichlet p (h.face hp)

end

end Sheet

public lemma cd_lengthSq (hu : ContDiffAt ℝ k u p) :
    ContDiffAt ℝ k (lengthSq u) p :=
  cdDotT (cd_rawI hu) (cd_rawI hu)

namespace Sheet
variable (h : Sheet d W k U)
include h

/-! ### Lifted residuals for actual solutions -/

def ric (W : Wall (flat 4)) := (flat 4).ricci W.g.mat + (3 : ℝ) • W.g.mat

lemma phys (hp : p ∈ interior U) : Coord.IsMetricAt k W.g.mat p :=
  physical_metric (s := 0) (h.input (interior_subset hp) contDiffAt_const) (h.basic.pos hp)

lemma einstein (hp : p ∈ interior U) :
    Coord.einstein W.g.mat p = (3 : ℝ) • W.g.mat p + reverseTr (W.g.mat p) (ric W p) := by
  have hh : reverseTr (W.g.mat p) (W.g.mat p) = - W.g.mat p := by
    rw [reverseTr, metricTrace_self (h.phys hp).isSymm (h.phys hp).det_ne,
      show (4:ℝ)/2 = 2 by norm_num, two_smul]
    abel
  rw [ric, Mfd.ricci_flat, Pi.add_apply, Pi.smul_apply, reverseTr_add, reverseTr_smul,
    hh, smul_neg, add_comm (reverseTr _ _), add_neg_cancel_left, reverseTr, Coord.einstein,
    inv_mul_eq_div]
  rfl

public lemma hasSource_zero (hl : W.Local k U) : HasSource W k U 0 where
  reg _ _ := .of_forall fun _ => contDiffAt_const
  einstein p hp := by
    rw [h.einstein hp, ric, Pi.add_apply, Pi.smul_apply, hl.einstein.ricci p hp, neg_smul,
      neg_add_cancel, reverseTr_zero, Pi.zero_apply, smul_zero]

omit h in
@[elab_without_expected_type]
lemma limit {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T1Space F]
    {x : E} {f : E → F} {a : F} (hc : ContinuousAt f x)
    (he : ∃ᶠ y in 𝓝 x, f y = a) : f x = a :=
  isClosed_singleton.mem_of_frequently_of_tendsto he hc

public lemma exact_source [LiftAPI] [BridgeAPI] [AdapterAPI] [TransformAPI] [InitialAPI]
    (N : Bool) (hk : 4 ≤ k) (hs : HasSource W k U s) (hp : p ∈ U) :
    let u := wallLift N W s
    Exact u 1 p (current (u p).cof (s p)) := by
  intro u
  let Y := fun q => current (u q).cof (s q)
  have hi (q : V 4) (hq : q ∈ U) : LiftAt 4 W.h.mat W.Ω s q :=
    (h.input hq (hs.reg q hq).self_of_nhds).of_le hk
  have he : ∃ᶠ q in 𝓝 p, Exact u 1 q (Y q) :=
    (mem_closure_iff_frequently.mp (h.basic.closure hp)).mono fun q hq =>
      exact_lift_pos N (hi q (interior_subset hq)) (h.basic.pos hq)
        ((isOpen_interior.eventually_mem hq).mono hs.einstein)
  have hd := (lifted N ((hi p hp).of_le (by decide))).frame.det
  have hu := (h.lift_reg N (j := 1) hk hp (hs.reg p hp)).self_of_nhds
  have hc : ContDiffAt ℝ 0 Y p := cd_current (cd_rawcof (hu.of_le zero_le)) hd
    ((hs.reg p hp).self_of_nhds.of_le zero_le)
  exact ⟨hd, limit (cd_lengthSq hu).continuousAt (he.mono fun _ h => h.normEq),
    limit (Problem.cd_unsplit hu hc).continuousAt (he.mono fun _ h => h.eqn)⟩

end Sheet

/-! ### Formal lift

On the interior, compare with an actual solution *with* matter
which is flat on the slice. Then pass the jet identity to the edge
by continuity.
-/

namespace Formal

lemma agree_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : V 4 → F}
    (h : Agree f g p) : Agree (jetOne f) (jetOne g) p :=
  h.prodMk (.pi h.pd)

lemma un_eq (hu : ContDiffAt ℝ ∞ u p) (Y : V 4 → Current) :
    (fun q => unsplitAt u q (Y q)) =ᶠ[𝓝 p] fun q => unsplitRaw (u q) (parts u q) (Y q) := by
  filter_upwards [(hu.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)] with _ h
  exact unsplitAt_eq (h.differentiableAt one_ne_zero) _

lemma agree_un {v : V 4 → Raw} {Y Z : V 4 → Current}
    (h : Agree u v p) (hy : Agree Y Z p) :
    Agree (fun q => unsplitAt u q (Y q)) (fun q => unsplitAt v q (Z q)) p := by
  have hc : ContDiff ℝ ∞ (fun b : JetOne Raw × Current => unsplitRaw b.1.1 b.1.2 b.2) := by
    poly_fam
  exact (((agree_jet h).prodMk hy).post hc.contDiffAt).congr
    (un_eq h.left Y).symm (un_eq h.right Z).symm

lemma agree_wallLift [LiftAPI] (N : Bool) {t : V 4 → Mat 4 4}
    (h : LiftAt ∞ W.h.mat W.Ω s p) (hst : Agree s t p) :
    Agree (wallLift N W s) (wallLift N W t) p := by
  obtain ⟨f, hf, eq⟩ := lift_slots N
  have act {r} (hr : LiftAt ∞ W.h.mat W.Ω r p) :
      (f ∘ jetThree (triple W.h.mat W.Ω r)) =ᶠ[𝓝 p] wallLift N W r := by
    filter_upwards [(hr.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).eventually (by decide)] with _ hh
    exact (eq hh).symm
  have ha : Agree (triple W.h.mat W.Ω s) (triple W.h.mat W.Ω t) p :=
    (Agree.refl h.cd_g).prodMk ((Agree.refl h.cd_Ω).prodMk hst)
  exact ((agree_jet (agree_jet (agree_jet ha))).post (hf _ h.sliced.self_of_nhds)).congr
    (act h) (act ⟨h.cd_g, h.cd_Ω, hst.right, h.sliced⟩)

public structure VacuumJets (u : V 4 → Raw) (p : V 4) : Prop where
  norm : Agree (lengthSq u) (fun _ => 1) p
  eqn : FlatAt (fun q => unsplitAt u q 0) p

lemma of_matter {v : V 4 → Raw}
    (hs : FlatAt s p) (hu : Agree u v p)
    (he : ∀ᶠ q in 𝓝 p, Exact v 1 q (current (v q).cof (s q))) :
    VacuumJets u p := by
  constructor
  · have hn : Agree (lengthSq u) (lengthSq v) p :=
      hu.post (i := fun b => b.I.dot b.I) (cdDotT (cd_rawI contDiffAt_id) (cd_rawI contDiffAt_id))
    exact hn.congr .rfl (he.mono fun _ h => h.normEq)
  · have hy : Agree (fun q => current (v q).cof (s q)) (fun _ => 0) p :=
      (((Agree.refl (cd_rawcof hu.right)).prodMk hs.agree).post
        (cd_current contDiffAt_fst he.self_of_nhds.det contDiffAt_snd)).congr .rfl
        (.of_forall fun _ => current_zero _)
    exact (agree_un hu hy.symm).flat_left (.congr .zero (he.mono fun _ h => h.eqn.symm))

lemma flat_freq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
    (hc : ContDiffAt ℝ ∞ f p) (he : ∃ᶠ q in 𝓝 p, FlatAt f q) :
    FlatAt f p :=
  .of_iter hc fun j => Sheet.limit ((hc.iteratedFDeriv_right
    (show (0 : ℕ∞ω) + j ≤ ∞ by rw [zero_add]; exact le_infOrder _)).continuousAt)
    (he.mono fun _ h => h.iter j)

lemma of_freq (hc : ContDiffAt ℝ ∞ u p) (he : ∃ᶠ q in 𝓝 p, VacuumJets u q) :
    VacuumJets u p where
  norm := .of_flat (cd_lengthSq hc) (flat_freq ((cd_lengthSq hc).sub contDiffAt_const)
    (he.mono fun _ h => h.norm.flat))
  eqn := flat_freq (Problem.cd_unsplit hc contDiffAt_const) (he.mono fun _ h => h.eqn)

open Sheet

lemma on_interior [LiftAPI] [BridgeAPI] [AdapterAPI] [TransformAPI] [InitialAPI]
    (N : Bool) (hw : Sheet d W ∞ U) (hp : p ∈ interior U)
    (he : ∀ j : ℕ, iteratedFDeriv ℝ j (ric W) p = 0) :
    VacuumJets (wallLift N W 0) p := by
  let s := fun q => (W.Ω q ^ 2)⁻¹ • reverseTr (W.g.mat q) (ric W q)
  have hp' : p ∈ U := interior_subset hp
  have hs : FlatAt s p := by
    have hg := hw.phys hp
    have hr : ContDiffAt ℝ ∞ (ric W) p := by
      rw [ric, Mfd.ricci_flat]
      exact (hg.ricci_contDiffAt le_rfl).add (contDiffAt_const.smul hg.contDiffAt)
    have ha := ((Agree.refl hg.contDiffAt).prodMk (FlatAt.of_iter hr he).agree).post
      (cd_reverseTr contDiffAt_fst hg.det_ne contDiffAt_snd)
    have hc := (((hw.o_reg hp').self_of_nhds).pow 2).inv (pow_pos (hw.basic.pos hp) 2).ne'
    have hb := ((Agree.refl hc).prodMk ha).post (contDiffAt_fst.smul contDiffAt_snd)
    apply hb.flat_left
    apply FlatAt.zero.congr
    exact .of_forall fun q => by simp only [Pi.smul_apply', reverseTr_zero, smul_zero]
  have hi := hw.input hp' hs.cd
  apply of_matter hs (agree_wallLift N hi hs.agree).symm
  filter_upwards [(hi.of_le (by decide : (4 : ℕ∞ω) ≤ ∞)).eventually (by decide),
    isOpen_interior.eventually_mem hp] with q hq hq'
  apply exact_lift_pos N hq (hw.basic.pos hq')
  filter_upwards [isOpen_interior.eventually_mem hq'] with r hr
  dsimp only [s]
  rw [hw.einstein hr, smul_smul, mul_inv_cancel₀ (pow_pos (hw.basic.pos hr) 2).ne', one_smul]

public lemma vac_bottom [LiftAPI] [BridgeAPI] [AdapterAPI] [TransformAPI] [InitialAPI]
    (N : Bool) (hw : Sheet d W ∞ U) (hU : tx 0 '' d.base ⊆ U)
    (he : ∀ x ∈ interior d.base, ∀ j : ℕ,
      iteratedFDeriv ℝ j ((flat 4).ricci W.g.mat + (3 : ℝ) • W.g.mat) (tx 0 x) = 0)
    {x} (hx : x ∈ d.base) :
    VacuumJets (wallLift N W 0) (tx 0 x) := by
  apply of_freq (hw.lift_reg N le_rfl (hU ⟨_, hx, rfl⟩) (.of_forall fun _ => contDiffAt_const)).self_of_nhds
  refine (cd_bottom (k := 0)).continuousAt.tendsto.frequently ?_
  have hy : x ∈ closure (interior d.base) := by rwa [closure_interior_base]
  refine (mem_closure_iff_frequently.mp hy).mono fun y hy => on_interior N hw ?_ (he y hy)
  have hp := hU ⟨y, interior_subset hy, rfl⟩
  have hu := hw.tube.mem (tx 0 y) hp
  have hm : d.tube ∈ 𝓝 (tx 0 y) :=
    continuous_sp.continuousAt (by rw [sp_tx]; exact mem_interior_iff_mem_nhds.mp hy)
  rw [nhdsWithin_eq_nhds.mpr hm] at hu
  exact mem_interior_iff_mem_nhds.mpr hu

end Formal

/-! ## Locality and PEC gap -/

public lemma Sheet.agree [LiftAPI] (N : Bool) {W' : Wall (flat 4)}
    (hw : Sheet d W 4 U) (hw' : Sheet d W' 4 U)
    (hg : EqOn W.h.mat W'.h.mat U) (ho : EqOn W.Ω W'.Ω U)
    (hm : EqOn W.mark W'.mark (U ∩ d.wall)) :
    EqOn (wallLift N W 0) (wallLift N W' 0) U ∧
    EqOn (tag d W) (tag d W') (U ∩ d.wall) ∧
    EqOn (wallNick d W (wallLift N W 0)) (wallNick d W' (wallLift N W' 0)) (U ∩ d.wall) := by
  have hlift : EqOn (wallLift N W 0) (wallLift N W' 0) U := by
    intro p hp
    have h0 : RegNear 4 (0 : V 4 → Mat 4 4) p := .of_forall fun _ => contDiffAt_const
    refine sub_eq_zero.mp (Sheet.limit
      (((hw.lift_reg N (j := 1) le_rfl hp h0).self_of_nhds.sub
      (hw'.lift_reg N le_rfl hp h0).self_of_nhds).continuousAt)
      ((mem_closure_iff_frequently.mp (hw.basic.closure hp)).mono ?_))
    intro q hq
    apply sub_eq_zero.mpr
    obtain ⟨f, -, eq⟩ := lift_slots N
    unfold wallLift
    rw [eq ((hw.input (s := 0) (interior_subset hq) contDiffAt_const).of_le (by decide)),
      eq ((hw'.input (s := 0) (interior_subset hq) contDiffAt_const).of_le (by decide))]
    refine congrArg f (jetThree_congr ?_)
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with _ hx
    exact Prod.ext (hg hx) (Prod.ext (ho hx) rfl)
  have hr {p} (hp : p ∈ U ∩ d.wall) :=
    (tendsto_retract hp.2).eventually (hw.near_wall hp)
  have hz {p} (hp : p ∈ U ∩ d.wall) : tag d W =ᶠ[𝓝 p] tag d W' :=
    (hr hp).mono fun _ hx => congrArg cylMap (hm hx)
  refine ⟨hlift, fun _ hp => (hz hp).eq_of_nhds, ?_⟩
  intro p hp
  have hk : wallRatio d W =ᶠ[𝓝 p] wallRatio d W' := by
    filter_upwards [hr hp] with _ hx
    simp only [wallRatio, (hz hx).pd_eq, hg hx.1]
  have he : wallGem d W =ᶠ[𝓝 p] wallGem d W' := by
    filter_upwards [hz hp, hk] with _ a b
    rw [wallGem, wallGem, a, b]
  simp only [wallNick, hlift hp.1, he.pd_eq, he.eq_of_nhds, hk.eq_of_nhds, (hz hp).eq_of_nhds]

public lemma gap_ink [PlateAPI] [WallDecode] (hk : 2 ≤ k) (hp : p ∈ d.wall)
    (h : ∀ᶠ q in 𝓝[d.wall] p, ∃ Y, B.Ink d k u q Y) :
    (B.problem d).gap d (writeState u) p = 0 := by
  obtain ⟨Y, g⟩ := h.self_of_nhdsWithin hp
  have hz : (u p).I.Ω = 0 := by
    rw [(g.tracks hp).I, ShadowCalc.shadow_I_wall hp]
    exact (ShadowCalc.nick_head g.valid hp).adapted.Ω
  have hu := (g.reg.self_of_nhds.of_le hk).differentiableAt (by decide)
  apply gap_decode hp rfl _ hu g.thread.toTimeFrame
  · filter_upwards [self_mem_nhdsWithin, h] with q hq hh
    obtain ⟨_, i⟩ := hh
    exact ⟨(i.tracks hq).I, (i.tracks hq).A⟩
  · exact congrArg Res.F g.exact_eq.eqn
  · have he : (unsplitAt u p Y).H = 0 := congrArg Res.H g.exact_eq.eqn
    have ht : hTarget (u p).I.Ω Y = hTarget (u p).I.Ω 0 := by
      funext i
      simp [hz, hTarget]
    change _ - hTarget (u p).I.Ω 0 = 0
    rw [← ht]
    exact he
  · exact h.mono fun _ hh => hh.elim fun _ i => valid_problem hk i.valid

/-! ## Temporal correction off shell

When lifting formal data, one has a genuine candidate marking and
wall gauge. There is a flat discrepancy from tracking it. This gives
a compatibility jet for the reduced system, provided we adjust the
*prescribed* gauge coefficient `a` by a flat amount so it matches the
shadow on the wall.
-/

namespace Formal

lemma mask_I (hp : p ∈ d.wall) : (mask d u p).I = (u p).I := by
  change (pullRaw ..).I = _
  rw [pullRaw_I, retract_eq hp]

lemma mask_A (hp : p ∈ d.wall) :
    (mask d u p).A = pull₁ (d.tang p) (u p).A := by
  change (pullRaw ..).A = _
  rw [pullRaw_A, retract_eq hp, jacmat_retract hp]

lemma ret_flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} (hp : p ∈ d.wall)
    (hf : FlatAt f p) (he : f =ᶠ[𝓝[d.wall] p] g) :
    FlatAt (g ∘ d.retract) p :=
  have hf' : FlatAt f (d.retract p) := by rwa [retract_eq hp]
  (hf'.comp (contDiffAt_retract hp)).congr (he.comp_tendsto (tendsto_retract hp))

lemma gap_flat [PlateAPI] [WallDecode]
    (hp : p ∈ d.wall)
    (hv : ∀ᶠ q in 𝓝[d.wall] p, B.Valid d ∞ q)
    (hu : ContDiffAt ℝ ∞ u p)
    (ht : TimeFrame (u p).cof)
    (he : VacuumJets u p)
    (hm : Agree (mask d u) (shadow d B.H) p) :
    FlatAt ((B.problem d).gap d (writeState u) ∘ d.retract) p := by
  refine gap_decode_formal hp rfl (hv.mono fun _ h => valid_problem (by decide) h)
    hm.right hu ht ?_ ?_ (ret_flat hp he.eqn .rfl)
  · apply ret_flat hp (hm.post (i := Shadow.I) contDiffAt_fst).flat
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [mask_I hq]; rfl
  · apply ret_flat hp (hm.post (i := Shadow.A) contDiffAt_snd).flat
    filter_upwards [self_mem_nhdsWithin, hv] with q hq h
    have eq := shadow_A (H := B.H) (depth_lt_width hq) (by
      rw [retract_eq hq]
      exact (h.reg_H hq).self_of_nhds.differentiableAt (by decide))
    rw [jacmat_retract hq, retract_eq hq] at eq
    rw [mask_A hq, eq]
    rfl

variable {H : V 4 → Mat 6 6} {z : V 4 → V 4}

public structure Stage (d : Drum) (z : V 4 → V 4) (H : V 4 → Mat 6 6)
    (u : V 4 → Raw) (p : V 4) : Prop where
  reg : RegNear ∞ u p
  thread : Thread (u p).cof 0
  vac : VacuumJets u p
  reg_z : p ∈ d.wall → RegNear ∞ (z ∘ d.retract) p
  reg_H : p ∈ d.wall → RegNear ∞ (H ∘ d.retract) p
  nick : p ∈ d.wall → ∀ᶠ q in 𝓝[d.wall] p, Nick (z q) (H q)
  agree : p ∈ d.wall → Agree (mask d u) (shadow d H) p

def discrepancy (d : Drum) (H : V 4 → Mat 6 6) (u : V 4 → Raw) (q : V 4) :=
  (shadow d H q).A 0 - (mask d u q).A 0

lemma Stage.flat (h : Stage d z H u p) (hp : p ∈ d.wall) :
    FlatAt (discrepancy d H u) p :=
  ((h.agree hp).symm.post (i := fun a => a.A 0)
    (contDiffAt_pi.mp contDiffAt_snd _)).flat

lemma Stage.reg_discrepancy (h : Stage d z H u p) (hp : p ∈ d.wall) :
    RegNear ∞ (discrepancy d H u) p := by
  filter_upwards [h.reg_H hp, eventually_depth_wall hp,
    ((tendsto_retract hp).mono_right nhdsWithin_le_nhds).eventually h.reg]
    with q hH hd hu
  exact (contDiffAt_pi.mp (ShadowCalc.cd (k := ∞) hH).snd 0).sub
    (cd_aOf (cd_pullRaw hu (contDiffAt_retract' hd)))

def cut (d : Drum) (p : V 4) : ℝ :=
  Real.smoothTransition (1 - 2 * d.depth (sp p) / d.width)

def fix (d : Drum) (H : V 4 → Mat 6 6) (u : V 4 → Raw) (p : V 4) :=
  cut d p • discrepancy d H u (d.retract p)

def plate (d : Drum) (z : V 4 → V 4) (H : V 4 → Mat 6 6) (u : V 4 → Raw) : Plate where
  z := z
  H := H
  a p := aOf u p + fix d H u p

lemma sync (hp : p ∈ d.wall) :
    (shadow d H p).A 0 = (plate d z H u).a p := by
  have e : cut d p = 1 := by
    rw [cut, mem_rim.mp hp, mul_zero, zero_div, sub_zero, Real.smoothTransition.one_of_one_le le_rfl]
  change _ = (u p).A 0 + fix d H u p
  rw [fix, e, one_smul, retract_eq hp, discrepancy, mask_A hp, Problem.pull₁_tang_zero,
    add_sub_cancel]

lemma cut_cd (hp : d.depth (sp p) < d.width) : ContDiffAt ℝ ∞ (cut d) p :=
  Real.smoothTransition.contDiff.contDiffAt.comp p
    (contDiffAt_const.sub ((contDiffAt_const.mul ((contDiffAt_depth' hp).comp p
      contDiff_sp.contDiffAt)).div_const _))

variable (hs : ∀ x ∈ d.base, Stage d z H u (tx 0 x))
include hs

lemma fix_ok (x : V 3) : RegNear ∞ (fix d H u) (tx 0 x) ∧ FlatAt (fix d H u) (tx 0 x) := by
  let p := tx 0 x
  by_cases hp : d.depth (sp p) < d.width
  · have hq := retract_mem hp
    have g : Stage d z H u (d.retract p) := by
      rw [← tx_sp (d.retract p)]
      exact hs _ (d.wall_subset_tube hq)
    have hf := (g.flat hq).comp (contDiffAt_retract' hp)
    constructor
    · filter_upwards [((tendsto_retract' hp).mono_right nhdsWithin_le_nhds).eventually
        (g.reg_discrepancy hq), continuous_sp.continuousAt.eventually (eventually_depth' hp)]
        with q hc hq
      exact (cut_cd hq).smul (hc.comp q (contDiffAt_retract' hq))
    · have ha := ((Agree.refl (cut_cd hp)).prodMk hf.agree).post
        (contDiffAt_fst.smul contDiffAt_snd)
      exact ha.flat_left (.congr .zero (.of_forall fun _ => by simp only [Pi.smul_apply', smul_zero]))
  have he : fix d H u =ᶠ[𝓝 p] 0 := by
    have ht : d.width / 2 < d.depth (sp p) := by linarith [d.width_pos]
    filter_upwards [(d.continuous_depth.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds ht)] with q hq
    change d.width / 2 < d.depth (sp q) at hq
    rw [fix, cut, Real.smoothTransition.zero_of_nonpos, zero_smul, Pi.zero_apply]
    rw [sub_nonpos, le_div_iff₀ d.width_pos]
    linarith
  exact ⟨he.eventuallyEq_nhds.mono fun _ h => contDiffAt_const.congr_of_eventuallyEq h,
    .congr .zero he.symm⟩

variable {x : V 3}

lemma valid_near (hx : x ∈ d.base) : ∀ᶠ q in 𝓝 (tx 0 x), (plate d z H u).Valid d ∞ q := by
  have h := hs x hx
  have hr : RegNear ∞ (plate d z H u).a (tx 0 x) := by
    filter_upwards [h.reg, (fix_ok hs x).1] with q hu hf
    exact (cd_aOf hu).add hf
  by_cases hw : tx 0 x ∈ d.wall
  · filter_upwards [hr.eventually_nhds,
      (h.reg_z hw).eventually_nhds, (h.reg_H hw).eventually_nhds,
      eventually_nhdsWithin_iff.mp (eventually_eventually_nhdsWithin.mpr (h.nick hw))]
      with q ha hz hh hn
    exact ⟨ha, fun _ => hz, fun _ => hh, hn, sync⟩
  · filter_upwards [hr.eventually_nhds, d.isClosed_wall.isOpen_compl.mem_nhds hw] with q ha hq
    exact ⟨ha, fun w => (hq w).elim, fun w => (hq w).elim, fun w => (hq w).elim, sync⟩

lemma temporal_agree (hx : x ∈ d.base) :
    Agree (plate d z H u).a (aOf u) (tx 0 x) :=
  Agree.of_flat (valid_near hs hx).self_of_nhds.reg.self_of_nhds
    ((fix_ok hs x).2.congr (.of_forall fun _ => (add_sub_cancel_left ..).symm))

public lemma solution [DecodeAPI] [PlateAPI] [WallDecode] :
    ∃ B : Plate, B.z = z ∧
      (∀ x ∈ d.base,
        (∀ᶠ p in 𝓝[d.tube] (tx 0 x), B.Valid d ∞ p) ∧ B.Sat d ∞ u (tx 0 x)) ∧
      ∀ x ∈ d.rim, (B.problem d).Corner d (writeState u ∘ tx 0) x := by
  refine ⟨plate d z H u, rfl, ?_, ?_⟩
  · intro x hx
    have hv := valid_near hs hx
    have h := hs x hx
    exact ⟨hv.filter_mono nhdsWithin_le_nhds,
      hv.self_of_nhds, h.reg, h.thread, ⟨h.thread.det, h.vac.norm.val, h.vac.eqn.val⟩,
      (temporal_agree hs hx).val.symm, fun hw => tracks_mask hw (h.agree hw).val⟩
  · intro x hx
    have hw : tx 0 x ∈ d.wall := by simpa [wall]
    have hb : x ∈ d.base := d.rim_subset_base hx
    have h := hs x hb
    have ht := h.thread.toTimeFrame
    exact ⟨writeState u, (reg_writeState h.reg ht).self_of_nhds,
      .congr .zero (.of_forall fun _ => (sub_self _).symm),
      resid_flat h.reg ht (temporal_agree hs hb) h.vac.eqn,
      gap_flat hw ((valid_near hs hb).filter_mono nhdsWithin_le_nhds)
        h.reg.self_of_nhds ht h.vac (h.agree hw)⟩

end Formal

end

open Drum

section

/-! ## Canonical Nick -/

variable {d : Drum} {k : ℕ∞ω} {p : V 4}

lemma cdRet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} (hp : p ∈ d.wall) (hu : ContDiffAt ℝ k u p) :
    ContDiffAt ℝ k (u ∘ d.retract) p :=
  ContDiffAt.comp p (by rwa [retract_eq hp]) (contDiffAt_retract hp)

lemma regRet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} (hp : p ∈ d.wall)
    (hu : ∀ᶠ q in 𝓝[d.wall] p, ContDiffAt ℝ k (u ∘ d.retract) q) :
    RegNear k (u ∘ d.retract) p := by
  filter_upwards [(tendsto_retract hp).eventually hu, eventually_depth_wall hp] with q hq hr
  exact (hq.comp q (contDiffAt_retract' hr)).congr_of_eventuallyEq
    ((retract_idem hr).symm.fun_comp u)

/-! ## Wall point calculation -/

namespace Canonical

def src (d : Drum) (u : V 4 → Raw) (p : V 4) :=
  wallFrame (d.conormal p) (u p)

def tgt (d : Drum) (W : Wall (flat 4)) (p : V 4) : Frame :=
  fun i => pd i (wallGem d W) p + d.conormal p i • pole

def cue (d : Drum) (W : Wall (flat 4)) (p : V 4) :=
  (wallRatio d W p)⁻¹ • gemDual (tag d W p)

def tail (d : Drum) (W : Wall (flat 4)) (p : V 4) :=
  companion (wallGem d W p) (tgt d W p) (cue d W p)

/-- Conditions for a usable wall frame and an admissible Dirichlet
marking. k is chosen to be the output regularity of wallNick. -/
structure Point (d : Drum) (W : Wall (flat 4)) (k : ℕ∞ω)
    (u : V 4 → Raw) (p : V 4) : Prop where

  usable : Usable d p (u p)
  adapted : Adapted (Tcr.ofVec (unitTractor (u p)))
  metric : (u p).metric = W.h.mat p
  thread : Thread (u p).cof 0
  cd_g : ContDiffAt ℝ (k+1) (W.h.mat ∘ d.retract) p
  cd_src : ContDiffAt ℝ k (src d u ∘ d.retract) p
  label : LabelOK d W (k+1+1) p

variable {W : Wall (flat 4)} {u : V 4 → Raw}

lemma cyl (d : Drum) (W : Wall (flat 4)) (p : V 4) :
    tag d W p ∈ range cylMap := ⟨_, rfl⟩

lemma self_gem (W : Wall (flat 4)) (hp : p ∈ d.wall) :
    wallGem d W ∘ d.retract =ᶠ[𝓝 p] wallGem d W := by
  filter_upwards [retract_idem (depth_lt_width hp)] with q hq
  simpa only [Function.comp_apply, wallGem, wallRatio, tag] using
    congrArg (fun x =>
      Real.sqrt (W.h.mat x 0 0 / bil (eta 4) (pd 0 (tag d W) x) (pd 0 (tag d W) x)) •
      gem (cylMap (W.mark x))) hq

def speed (d : Drum) (W : Wall (flat 4)) (p : V 4) :=
  bil (eta 4) (pd 0 (tag d W) p) (pd 0 (tag d W) p)

lemma eval_tgt (d : Drum) (W : Wall (flat 4)) (p v : V 4) :
    evalOne (tgt d W p) v =
      fderiv ℝ (wallGem d W) p v + (d.conormal p ⬝ᵥ v) • pole := by
  rw [dotProduct_comm]
  simp only [evalOne, tgt, smul_add, smul_smul, Finset.sum_add_distrib, dotProduct,
    Finset.sum_smul, fderiv_apply_eq_sum_pd]

namespace Point

variable (h : Point d W k u p)
include h

lemma wall : p ∈ d.wall := h.usable.hp

lemma z : ContDiffAt ℝ (k+1+1) (tag d W) p := h.label.cd

lemma neg : W.h.mat p 0 0 < 0 := by
  rw [← h.metric]
  exact axis_negative h.thread

lemma sneg : speed d W p < 0 := by
  obtain ⟨K,hK,e⟩ := h.label.conformal
  apply (mul_lt_mul_iff_right₀ hK).1
  rw [mul_zero]
  exact (e axis axis (axis_tangent ..) (axis_tangent ..)).symm.trans_lt
    ((axis_bil _).trans_lt h.neg)

lemma arg : 0 < W.h.mat p 0 0 / speed d W p :=
  div_pos_of_neg_of_neg h.neg h.sneg

lemma formula : wallRatio d W p = Real.sqrt (W.h.mat p 0 0 / speed d W p) := by
  simp only [wallRatio, retract_eq h.wall]
  rfl

lemma pos : 0 < wallRatio d W p := by rw [h.formula]; exact Real.sqrt_pos.2 h.arg

lemma cd_ratio : ContDiffAt ℝ (k+1) (wallRatio d W) p := by
  have hs : ContDiffAt ℝ (k+1) (speed d W) p :=
    contDiffAt_const.bil (h.z.pd 0 le_rfl) (h.z.pd 0 le_rfl)
  refine ((contDiffAt_matrix.mp h.cd_g 0 0).div (cdRet h.wall hs) ?_).sqrt ?_
  · simpa only [Function.comp_apply, retract_eq h.wall] using h.sneg.ne
  · simpa only [Pi.div_apply, Function.comp_apply, retract_eq h.wall] using h.arg.ne'

lemma image : Image p (wallGem d W) (wallRatio d W) (tag d W) where
  scale := (h.cd_ratio.of_le le_add_self).differentiableAt one_ne_zero
  diff := (h.z.of_le le_add_self).differentiableAt one_ne_zero
  cyl := .of_forall (cyl d W)
  eq := .rfl

lemma ray : wallNick d W u p *ᵥ X = wallGem d W p :=
  h.usable.basis.byBasis_ξ _ (tgt d W p) (tail d W p)

lemma map_frame (v : V 4) :
    wallNick d W u p *ᵥ evalOne (wallFrame (d.conormal p) (u p)) v =
      fderiv ℝ (wallGem d W) p v + (d.conormal p ⬝ᵥ v) • pole := by
  have e (i) : wallNick d W u p *ᵥ wallFrame (d.conormal p) (u p) i = tgt d W p i :=
    h.usable.basis.byBasis_frame (wallGem d W p) _ (tail d W p) i
  rw [mulVec_evalOne, funext e, eval_tgt]

lemma solder {v} (hv : d.conormal p ⬝ᵥ v = 0) :
    wallNick d W u p *ᵥ leg (u p) v = fderiv ℝ (wallGem d W) p v := by
  simpa only [eval_wallFrame, tang_mulVec_eq hv, hv, zero_smul, add_zero] using h.map_frame v

variable [GemAPI]

lemma cd_gemPt : ContDiffAt ℝ (k+1) (wallGem d W) p :=
  h.cd_ratio.smul (cdSeq (h.z.of_le le_self_add) (cd_gem _).contDiffAt)

lemma dtan (v : V 4) :
    fderiv ℝ (wallGem d W) p (d.tang p *ᵥ v) = fderiv ℝ (wallGem d W) p v := by
  have he := (self_gem W h.wall).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [retract_eq h.wall]; exact h.image.dξ)
    (differentiableAt_retract h.wall), retract_eq h.wall] at he
  rw [tang_mulVec, ← fderiv_retract h.wall]
  exact congrArg (· v) he

lemma dmetric {v w} (hv : d.conormal p ⬝ᵥ v = 0) (hw : d.conormal p ⬝ᵥ w = 0) :
    pair (fderiv ℝ (wallGem d W) p v) (fderiv ℝ (wallGem d W) p w) =
      bil (u p).metric v w := by
  obtain ⟨K,-,e⟩ := h.label.conformal
  have e0 : wallRatio d W p ^ 2 = K := by
    rw [h.formula, Real.sq_sqrt h.arg.le, div_eq_iff h.sneg.ne, ← axis_bil (W.h.mat p)]
    exact e axis axis (axis_tangent ..) (axis_tangent ..)
  rw [h.image.metric, e0, h.metric]
  exact (e v w hv hw).symm

lemma gram_eq : gram (tgt d W p) = gram (src d u p) := by
  refine bil_ext fun v w => ?_
  rw [src, h.usable.gram_eval,
    ← h.dmetric (conormal_dot_tang h.wall _) (conormal_dot_tang h.wall _), h.dtan, h.dtan]
  rw [← pair_evalOne, eval_tgt, eval_tgt, pair_add_left, pair_smul_left,
    pair_add_right, pair_smul_right, pair_add_right, pair_smul_right,
    unit_pole, h.image.d_pole_zero, pair_comm pole, h.image.d_pole_zero]
  ring

lemma ok : IsFrame (wallGem d W p) (tgt d W p) where
  null := h.image.null.self_of_nhds
  orth i := by
    rw [tgt, pair_add_right, pair_smul_right, h.image.pole_zero.self_of_nhds, mul_zero, add_zero]
    exact h.image.orth _
  det := by rw [h.gram_eq]; exact h.usable.frame.det

lemma basis : Cartan.IsBasis (wallGem d W p) (tgt d W p) (tail d W p) :=
  basis_companion h.ok (by
    rw [wallGem, cue, pair_smul_left, pair_smul_right, pair_gem_gemDual (cyl ..),
      mul_one, mul_inv_cancel₀ h.pos.ne'])

lemma ortho : IsOrtho (wallNick d W u p) :=
  h.usable.basis.byBasis_ortho h.basis h.gram_eq

lemma unit : wallNick d W u p *ᵥ unitTractor (u p) = pole := by
  have e := h.map_frame (d.conormal p)
  rw [eval_wallFrame, ← h.dtan, tang_conormal h.wall, map_zero, leg, evalOne_zero,
    conormal_unit h.wall, one_smul, one_smul, zero_add, zero_add] at e
  exact e

lemma tint_eq : tint (tag d W p) (wallNick d W u p) = wallRatio d W p := by
  rw [tint, h.ray, wallGem, pair_smul_left, pair_gem_gemDual (cyl ..), mul_one]

lemma nick : Nick (tag d W p) (wallNick d W u p) where
  cyl := cyl ..
  ortho := h.ortho
  pos := by rw [h.tint_eq]; exact h.pos
  ray := by rw [h.ray, h.tint_eq]; rfl
  time := (h.image.tick (b := u p) h.pos (axis_time h.thread) h.ortho h.ray
    (h.solder (axis_tangent ..))).2 (by rw [axis_tx]; exact h.label.pos)
  adapted := by
    rw [← h.unit, mulVec_mulVec, isOrtho_iff_adj.mp h.ortho, one_mulVec]
    exact h.adapted

lemma cd : ContDiffAt ℝ k (wallNick d W u ∘ d.retract) p := by
  have hx : ContDiffAt ℝ k (fun _ => X) p := contDiffAt_const
  have hg := h.cd_gemPt.of_le le_self_add
  have hf : ContDiffAt ℝ k (tgt d W) p :=
    contDiffAt_pi.mpr fun i => (h.cd_gemPt.pd i le_rfl).add
      ((contDiffAt_pi.mp d.contDiff_conormal.contDiffAt i).smul contDiffAt_const)
  have hc : ContDiffAt ℝ k (cue d W) p :=
    ((h.cd_ratio.of_le le_self_add).inv h.pos.ne').smul
      ((cdSeq h.z (cd_gemDual _).contDiffAt).of_le (le_self_add.trans le_self_add))
  have ht : ContDiffAt ℝ k (tail d W) p :=
    cd_companion hg hf hc h.ok.det
  have hd : (gram ((src d u ∘ d.retract) p)).det ≠ 0 := by
    rw [Function.comp_apply, retract_eq h.wall]
    exact h.usable.frame.det
  exact cd_byBasis hx h.cd_src
    (cd_dual hx h.cd_src (by rw [pair_X_right]; exact one_ne_zero) hd) hd
    (cdRet h.wall hg) (cdRet h.wall hf) (cdRet h.wall ht)

lemma model (hk : 1 ≤ k) (hn : ∀ᶠ q in 𝓝[d.wall] p, Point d W k u q) :
    Model d u (wallNick d W u) p where
  ortho := h.ortho
  scale := h.usable.top
  unit := h.unit
  maps v hv := by
    have e : (fun q => (wallNick d W u ∘ d.retract) q *ᵥ X) =ᶠ[𝓝 p] wallGem d W := by
      refine EventuallyEq.trans ?_ (self_gem W h.wall)
      filter_upwards [(tendsto_retract h.wall).eventually hn] with q hq using hq.ray
    rw [h.solder hv, ← e.fderiv_eq]
    have hd := (h.cd.of_le hk).differentiableAt one_ne_zero
    refine (isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply hd
      (differentiableAt_const X) v).trans ?_
    simp

end Point
end Canonical

/-! ## Usability and adaptation for lift -/

section
variable (N : Bool) {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {s : V 4 → Mat 4 4}

lemma iLift (g Ω s p) :
    (lift N g Ω s p).I = gaugeI (turn N (bare g Ω s p)) (bare g Ω s p).I := rfl

lemma last (N : Bool) (b : Raw) :
    ∃ I, gaugeI (turn N b) b.I = gaugeI (adapter I) I := by
  cases N
  · exact ⟨b.I, rfl⟩
  · refine ⟨gaugeI (fixGauge b.spatial) b.I, ?_⟩
    simp only [turn, ↓reduceIte, gaugeI, Tcr.vec_ofVec, mulVec_mulVec]

lemma adapt [AdapterAPI] {b : Raw} (h : Usable d p b)
    (hn : 3/4 ≤ b.I.dot b.I) (hi : ∃ I, b.I = gaugeI (adapter I) I) :
    Adapted (Tcr.ofVec (unitTractor b)) := by
  obtain ⟨I,e⟩ := hi
  have ho := h.top
  have hg := (future_adapter I).gauge
  rw [e, gaugeI_Ω _ hg, factor_adapter, one_mul] at ho
  rw [e, gaugeI_dot _ hg] at hn
  obtain ⟨hs,ht⟩ := adapter_wall ho hn
  rw [← e] at hs ht
  let J := Tcr.ofVec (unitTractor b)
  let a := (Real.sqrt (b.I.dot b.I))⁻¹
  have h₁ : J.Ω = 0 := h.unit_top
  have h₂ : J.s = 0 := by
    change a * b.I.s = 0
    rw [hs, mul_zero]
  have h₃ : J.n 0 = 0 := by
    change a * b.I.n 0 = 0
    rw [ht, mul_zero]
  have hd : J.dot J = 1 := by
    rw [← Tcr.pair_vec]
    unfold J
    rw [Tcr.vec_ofVec, h.unit]
  rw [dot_of_Ω h₁, mdot, h₃, mul_zero, neg_zero, zero_add] at hd
  exact ⟨h₁, h₂, h₃, hd⟩

variable [AdapterAPI] [InitialAPI] [BridgeAPI]

lemma eLift (h : LiftAt 3 g Ω s p) (i : Fin 4) :
    e (lift N g Ω s p).conn i =
      turn N (bare g Ω s p) *ᵥ e (bare g Ω s p).conn i := by
  have hd := (cdLast N (k := 1) (by decide) h).differentiableAt one_ne_zero
  have hg : ∀ᶠ q in 𝓝 p, IsGauge ((turn N ∘ bare g Ω s) q) :=
    .of_forall fun _ => (futureTurn N _).gauge
  rw [lift, gaugeRaw_conn _ hd hg, e_changeGauge hd hg]
  simp only [Function.comp_apply, factorTurn, one_smul, pd_const, zero_smul, add_zero]
  rfl

lemma pairing (h : LiftAt 3 g Ω s p) (ho : Ω p = 0) (v : V 4) :
    pair (leg (lift N g Ω s p) v) (lift N g Ω s p).I.vec = fderiv ℝ Ω p v := by
  let b := bare g Ω s p
  have e : leg (lift N g Ω s p) v = turn N b *ᵥ leg b v := by
    rw [leg, leg, mulVec_evalOne, funext (eLift N h)]
  have s0 := h.sliced.self_of_nhds
  have e0 : b.I.vec 0 = 0 := (scale_bare g Ω s p).trans ho
  have em : middle b.I.vec = b.I.n := by funext i; fin_cases i <;> rfl
  rw [e, iLift, gaugeI_vec, (futureTurn N b).gauge.ortho.pair_map, pair_slots, top_leg, e0,
    zero_mul, mul_zero, zero_add, zero_add, middle_leg, em]
  rw [cof_bare Ω s s0, n_bare, ← bil_pull, s0.sliceCoframe_pull, bil, Coord.gradUp, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr s0.det_ne), one_mulVec,
    fderiv_apply_eq_sum_pd]
  rfl

end

/-! ## Applying to sheets -/

open Canonical

structure Input (d : Drum) (W : Wall (flat 4)) (k : ℕ∞ω)
    (U : Set (V 4)) (s : V 4 → Mat 4 4) : Prop where
  sheet : Sheet d W (k+8) U
  reg_s : ∀ p ∈ U, RegNear (k+8) s p

variable {W : Wall (flat 4)} {U : Set (V 4)} {s : V 4 → Mat 4 4}

namespace Input

lemma zero (hw : Sheet d W (k+8) U) : Input d W k U 0 :=
  ⟨hw, fun _ _ => .of_forall fun _ => contDiffAt_const⟩

variable (h : Input d W k U s)
include h

lemma three (hp : p ∈ U) : LiftAt 3 W.h.mat W.Ω s p :=
  (h.sheet.input hp (h.reg_s p hp).self_of_nhds).of_le
    (le_trans (by decide) le_add_self)

variable [LiftAPI]

lemma reg (N : Bool) (hp : p ∈ U) : RegNear (k+2) (wallLift N W s) p :=
  h.sheet.lift_reg N (by rw [add_assoc]; gcongr; decide) hp (h.reg_s p hp)

lemma thread (N : Bool) (hp : p ∈ U) : Thread (wallLift N W s p).cof 0 :=
  (lifted N (h.three hp)).thread (h.sheet.neg hp)

variable [LabelAPI] [AdapterAPI] [InitialAPI] [BridgeAPI] {N : Bool}

lemma point (hp : p ∈ U ∩ d.wall)
    (hn : 3/4 ≤ lengthSq (wallLift N W s) p) :
    Point d W (k+2) (wallLift N W s) p := by
  have ho := (h.sheet.face hp).2
  have hℓ := lifted N (h.three hp.1)
  have hu : Usable d p (wallLift N W s p) := by
    refine ⟨hℓ.frame.det, hp.2, lt_of_lt_of_le (by norm_num) hn, hℓ.scale.trans ho,
      fun v hv => ?_⟩
    obtain ⟨c,-,e⟩ := LabelAPI.normal h.sheet.basic h.sheet.tube (h.sheet.face hp)
    rw [pairing N (h.three hp.1) ho, e, hv, mul_zero]
  have hk : k+2+1+1 ≤ k+8 := by rw [add_assoc, add_assoc]; gcongr; decide
  have hz := h.sheet.label hp
  refine ⟨hu, adapt hu hn ?_, hℓ.metric, h.thread N hp.1,
    cdRet hp.2 ((h.sheet.g_reg hp.1).self_of_nhds.of_le (le_self_add.trans hk)),
    cdRet hp.2 (cd_wallFrame' d.contDiff_conormal.contDiffAt
      (h.reg N hp.1).self_of_nhds hu.pos),
    ⟨hz.cd.of_le hk,hz.conformal,hz.pos⟩⟩
  rw [iLift]
  exact last ..

variable [GemAPI]

lemma activation (hp : p ∈ U ∩ d.wall)
    (hn : lengthSq (wallLift N W s) p = 1) :
    let u := wallLift N W s
    let H := wallNick d W u
    RegNear k (tag d W ∘ d.retract) p ∧ RegNear k (H ∘ d.retract) p ∧
    (∀ᶠ q in 𝓝[d.wall] p, Nick (tag d W q) (H q)) ∧
    Port d u H p := by
  intro u H
  have hu := (h.reg N hp.1).self_of_nhds
  have hs : ∀ᶠ q in 𝓝[d.wall] p, Point d W (k+2) u q := by
    have he : ∀ᶠ q in 𝓝 p, 3/4 < lengthSq u q :=
      (cd_lengthSq hu).continuousAt.eventually (lt_mem_nhds (by rw [hn]; norm_num))
    filter_upwards [h.sheet.near_wall hp, he.filter_mono nhdsWithin_le_nhds]
      with q hq he using h.point hq he.le
  have hs0 := hs.self_of_nhdsWithin hp.2
  have h1 : 1 ≤ k+2 := le_trans (by decide) le_add_self
  refine ⟨regRet hp.2 (hs.mono fun _ hq => cdRet hq.wall
      (hq.z.of_le (le_self_add.trans (le_self_add.trans le_self_add)))),
    regRet hp.2 (hs.mono fun _ hq => hq.cd.of_le le_self_add),
    hs.mono fun _ hq => hq.nick,
    hp.2, hu.of_le h1, hs0.cd.of_le le_add_self, hs0.usable.det, ?_⟩
  filter_upwards [hs, eventually_mem_nhdsWithin_iff.mpr hs] with q hq he using hq.model h1 he

end Input

section
variable [LiftAPI] [LabelAPI] [AdapterAPI] [InitialAPI] [BridgeAPI]
  [GemAPI] [TransformAPI] [GaugeAPI]

lemma ink (N : Bool) (hw : Sheet d W (k+8) U) (hs : HasSource W (k+8) U s)
    (hp : p ∈ U) :
    let u := wallLift N W s
    (liftPlate d N W s).Ink d k u p (current (u p).cof (s p)) := by
  intro u
  have h : Input d W k U s := ⟨hw, hs.reg⟩
  have he {q} (hq : q ∈ U) := hw.exact_source N (le_trans (by decide) le_add_self) hs hq
  have hw' (hq : p ∈ d.wall) := h.activation ⟨hp,hq⟩ (he hp).normEq
  have ht (hq : p ∈ d.wall) : Tracks d (liftPlate d N W s).H p (u p) :=
    (hw' hq).2.2.2.tracks ((hw.near_wall ⟨hp,hq⟩).mono fun _ g => ⟨_,he g.1⟩)
  have hr := (h.reg N hp).of_le le_self_add
  refine ⟨⟨hr.mono fun _ => Feed.cd_aOf, fun hq => (hw' hq).1,
    fun hq => (hw' hq).2.1, fun hq => (hw' hq).2.2.1, fun hq => ?_⟩,
    hr, h.thread N hp, he hp, rfl, ht⟩
  change _ = (u p).A 0
  simpa only [Problem.pull₁_tang_zero] using (congrFun (ht hq).A 0).symm

end

public theorem makeFormalAPI [LiftAPI] [LabelAPI] [AdapterAPI] [InitialAPI] [BridgeAPI]
    [GemAPI] [TransformAPI] [GaugeAPI] [PlateAPI] [WallDecode] [DecodeAPI] : FormalAPI where
  formalLift N {d W U} hw hU he := by
    intro u
    apply Formal.solution (H := wallNick d W u)
    intro x hx
    have hp := hU ⟨x,hx,rfl⟩
    have h := Input.zero (k := ∞) hw
    have hv := Formal.vac_bottom N hw hU he hx
    have hs (hq : tx 0 x ∈ d.wall) := h.activation ⟨hp,hq⟩ hv.norm.val
    have hr := h.reg N hp
    exact ⟨hr, h.thread N hp, hv, fun hq => (hs hq).1,
      fun hq => (hs hq).2.1, fun hq => (hs hq).2.2.1,
      fun hq => (hs hq).2.2.2.jets hr.self_of_nhds hv.norm hv.eqn⟩

/-! ## Smooth Nick from second jets

The formula for H does not require third derivatives. Smoothness
along the wall, even if W is not smooth up to it. -/

section
variable (N : Bool) {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {r : V 4 → V 4}

lemma smooth_bare [ManufacturingAPI]
    (hg : ContDiffAt ℝ ∞ (jetTwo g ∘ r) p)
    (ho : ContDiffAt ℝ ∞ (jetTwo Ω ∘ r) p)
    (h : ∀ᶠ q in 𝓝 p, LiftAt 3 g Ω 0 (r q)) :
    ContDiffAt ℝ ∞ (bare g Ω 0 ∘ r) p := by
  obtain ⟨f,hf,he⟩ := make_slots
  let J : V 4 → Manufacturing :=
    fun q => (jetTwo g (r q), jetTwo Ω (r q), 0, 0)
  have hj : ContDiffAt ℝ ∞ J p :=
    hg.prodMk (ho.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hc := cdSeq hj (hf (J p) h.self_of_nhds.sliced.self_of_nhds).1
  apply hc.congr_of_eventuallyEq
  filter_upwards [h] with q hq
  have ht := hq.of_le (by decide : 2 ≤ (3 : ℕ∞ω))
  exact he ⟨g,Ω,0⟩ 0 _ ht.cd_g ht.cd_Ω ht.sliced.self_of_nhds

lemma smooth_src [AdapterAPI] [InitialAPI] [BridgeAPI] {s}
    (hr : ContDiffAt ℝ ∞ r p)
    (hb : ContDiffAt ℝ ∞ (bare g Ω s ∘ r) p)
    (h : ∀ᶠ q in 𝓝 p, LiftAt 3 g Ω s (r q))
    (hp : 0 < lengthSq (lift N g Ω s) (r p)) (d : Drum) :
    ContDiffAt ℝ ∞ (src d (lift N g Ω s) ∘ r) p := by
  let u := lift N g Ω s ∘ r
  have ht : TimeFrame ((bare g Ω s ∘ r) p).cof := by
    have hs := h.self_of_nhds.sliced.self_of_nhds
    rw [Function.comp_apply, cof_bare Ω s hs]
    exact timeFrame_sliceCoframe hs
  have hQ := cdSeq hb (cdTurn N ht)
  have hi : ContDiffAt ℝ ∞ (fun q => (u q).I) p :=
    (cd_gaugeI hQ (cd_rawI hb)).congr_of_eventuallyEq
      (.of_forall fun _ => iLift N g Ω s _)
  refine cd_wallFrame (u := u) (cdSeq hr d.contDiff_conormal.contDiffAt)
    (Tcr.cd_vec hi) ?_ hp
  apply contDiffAt_pi.mpr
  intro i
  refine (hQ.matrix_mulVec (contDiffAt_pi.mp (cd_e (cd_rawconn hb)) i)).congr_of_eventuallyEq ?_
  filter_upwards [h] with q hq
  exact eLift N hq i

end

public theorem makeSheetAPI [LiftAPI] [LabelAPI] [AdapterAPI] [InitialAPI] [BridgeAPI]
    [GemAPI] [TransformAPI] [GaugeAPI] [PlateAPI] [WallDecode] [ManufacturingAPI] :
    SheetAPI where
  sheetLiftAt {_ _ _ _} hw {_} hp {_} hs := hw.input hp hs
  sat_lift N {_ _ _ _} hw hl {_} hp := by
    have h := ink N hw (hw.hasSource_zero hl) hp
    simp only [Pi.zero_apply, current_zero] at h
    exact Plate.ink_zero.mp h
  ink_lift N {_ _ _ _ _} hw hs {_} hp := ink N hw hs hp
  ink_gap := gap_ink
  sheet_agree N {_ _ _ _} hw := Sheet.agree N hw
  smoothNick N {d W U} hw hl {p} hp hg ho hz := by
    have h := Input.zero (k := 0) hw
    apply regRet hp.2
    filter_upwards [hw.near_wall hp, hg.filter_mono nhdsWithin_le_nhds,
      ho.filter_mono nhdsWithin_le_nhds, hz.filter_mono nhdsWithin_le_nhds]
      with q hq hg ho hz
    let u := wallLift N W 0
    have hn : lengthSq u q = 1 :=
      (hw.exact_source N (by decide) (hw.hasSource_zero hl) hq.1).normEq
    have H := h.point (N := N) hq (by rw [hn]; norm_num)
    apply Point.cd (u := u)
    have hr := (tendsto_retract hq.2).eventually
      ((hw.near_wall hq).mono fun _ he => h.three he.1)
    have hs := smooth_bare hg ho hr
    exact { H with
      cd_g := hg.fst.fst
      cd_src := smooth_src N (contDiffAt_retract hq.2) hs hr
        (by rw [retract_eq hq.2, hn]; exact zero_lt_one) d
      label := { H.label with cd := hz } }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeSheetAPI
  SmoothBranching.ADS.Sweep.Gauge.makeFormalAPI

end

/-! ## Thread gauge change

Near the wall, the ODE changing prescriptions can be solved on
the wall *algebraically*. Invert one label at the other, and use
the relative gauge computed from the Nicks.
-/

namespace ThreadChange

variable {d : Drum} {B B' : Plate} {k : ℕ∞ω} {p q : V 4} {u : V 4 → Raw}

variable {U : Set (V 4)} [PlateAPI]

lemma inverse (hU : RelOpen U d.tube)
    (h : ∀ r ∈ U, B.Sat d 3 u r)
    (hpos : ∀ r ∈ interior U, 0 < (u r).I.Ω)
    (hq : q ∈ U ∩ d.wall) :
    ∃ f : V 4 → V 4, ContDiffAt ℝ 3 f (B.z q) ∧
      (∀ᶠ s in 𝓝[d.wall] q, f (B.z s) = s) ∧
      (∀ᶠ z in 𝓝[range cylMap] (B.z q), f z ∈ U ∩ d.wall ∧ B.z (f z) = z) := by
  have he (s) (hs : s ∈ U ∩ d.wall) := tag_marked (h s hs.1).valid hs.2 u
  have hw := (recover_local le_rfl (by decide) hU h hpos).toDirichlet
  have hf := view_face hw.toBasic hU
  obtain ⟨f,hc,hl,hr⟩ := label_inverse hw hU (hf.symm ▸ hq)
  rw [he q hq] at hc hr
  refine ⟨f,hc,?_,?_⟩
  · filter_upwards [hl, nhdsWithin_mono q d.wall_subset_tube (hU.mem q hq.1),
      self_mem_nhdsWithin] with s hs hu hw
    rwa [← he s ⟨hu,hw⟩]
  · rw [hf] at hr
    filter_upwards [hr] with z hz using ⟨hz.1,(he _ hz.1).symm.trans hz.2⟩

end ThreadChange

public theorem makeThreadAPI [PlateAPI] [TransformAPI] : ThreadAPI where
  recolorWall {d U u B B' p q} hU h hpos hp hq hv hz := by
    obtain ⟨f,hc,hl,hr⟩ := ThreadChange.inverse hU h hpos hq
    let z := B'.z ∘ d.retract
    let y := f ∘ z
    let G := fun r => adj ((B'.H ∘ d.retract) r) * (B.H ∘ d.retract) (y r)
    have ez : z p = B.z q := (congrArg B'.z (retract_eq hp)).trans hz
    have ey : y p = q := (congrArg f ez).trans (hl.self_of_nhdsWithin hq.2)
    have hv₀ := (hv.self_of_nhdsWithin hp).of_le (by decide : 1 ≤ (2 : ℕ∞ω))
    have cz : ContDiffAt ℝ 1 z p := (hv₀.reg_z hp).self_of_nhds
    rw [← ez] at hc hr
    have cy : ContDiffAt ℝ 1 y p := (hc.of_le (by decide)).comp p cz
    have cs := (((h q hq.1).valid.reg_H hq.2).self_of_nhds.of_le
      (by decide : 1 ≤ (3 : ℕ∞ω)))
    rw [← ey] at cs
    have cg : ContDiffAt ℝ 1 G p :=
      (cd_adj (hv₀.reg_H hp).self_of_nhds).matrix_mul (cs.comp p cy)
    refine ⟨{s | f (B.z s) = s}, y, G, hl, ey, cy, cg, ?_⟩
    have hn := ShadowCalc.nick_retract hv₀ hp
    have ht : Tendsto z (𝓝 p) (𝓝[range cylMap] (z p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cz.continuousAt, hn.mono fun _ h => h.cyl⟩
    have ha : ∀ᶠ r in 𝓝 p, y r ∈ U ∩ d.wall ∧ B.z (y r) = z r := ht.eventually hr
    have hg : ∀ᶠ r in 𝓝 p, IsGauge (G r) := by
      filter_upwards [hn,ha] with r hn ha
      have hs := ShadowCalc.nick_head (h _ ha.1.1).valid ha.1.2
      rw [ha.2] at hs
      simpa only [G, Function.comp_apply, retract_eq ha.1.2] using (nick_gauge hs hn).1
    have hw : ∀ᶠ r in 𝓝[d.wall] p, ThreadWall d B B' y G r := by
      filter_upwards [self_mem_nhdsWithin, hv₀.nick hp, ha.filter_mono nhdsWithin_le_nhds]
        with r hr hn ha
      refine ⟨ha.1.2,(congrArg B'.z (retract_eq hr)).symm.trans ha.2.symm, ?_⟩
      dsimp only [G, Function.comp_apply]
      rw [retract_eq hr, retract_eq ha.1.2, ← mul_assoc,
        mul_eq_one_comm.mp (isOrtho_iff_adj.mp hn.ortho), one_mul]
    have he := (((cy.eventually (by decide)).and (cg.eventually (by decide))).and
      (hg.eventually_nhds.and ha))
    filter_upwards [self_mem_nhdsWithin, hv, hw, eventually_mem_nhdsWithin_iff.mpr hw,
      he.filter_mono nhdsWithin_le_nhds] with r hr hv hw hwe he
    obtain ⟨⟨hy,hg⟩,hg',hu⟩ := he
    have hd := hg.differentiableAt one_ne_zero
    have hs := (h _ hu.1.1).of_le (by decide : 1 ≤ (3 : ℕ∞ω))
    have hv₁ := hv.of_le (by decide : 1 ≤ (2 : ℕ∞ω))
    refine ⟨hw,(ode_dye hd hg' hs.thread.det _).2 (temporal_track hr hv₁ ?_),
      fun s hs e => (congrArg f ((congrArg B'.z (retract_eq hr)).trans e)).trans hs⟩
    change ∀ᶠ r' in 𝓝[d.wall] r, ThreadWall d B B' y G r' at hwe
    exact track_dye hd hg' hr (hy.differentiableAt one_ne_zero) hs.valid hv₁
      (hs.tracks hw.maps) (hwe.mono fun _ h => h.maps) (hwe.mono fun _ h => h.nick)

  recolorAt {d k u B B' p y G} low h hv hy hd hG hg hode hwall ht := by
    have h1 := le_trans (by decide : (1 : ℕ∞ω) ≤ 2) low
    have h2 := low.trans (le_self_add (b := 1))
    have hu := h.reg.self_of_nhds
    have cy := hy.self_of_nhds
    have c₂ := cy.of_le h2
    have g₂ := hG.self_of_nhds.of_le h2
    have dg := g₂.differentiableAt (by decide)
    have he : transform u y G =ᶠ[𝓝 p] dye u y G := by
      filter_upwards [cy.continuousAt.eventually
        ((cd_rawcof hu).matrix_det.continuousAt.eventually_ne h.thread.det),
        (cy.jacmat le_rfl).matrix_det.continuousAt.eventually_ne hd,
        hG,hg.eventually_nhds] with r hs hr cg hg
      exact transform_eq hs hr ((cg.of_le h2).differentiableAt (by decide)) hg
    refine ⟨hv,?_,ht,?_,?_,?_⟩
    · filter_upwards [cy.continuousAt.eventually h.reg, hy,hG,hg,he.eventuallyEq_nhds]
        with r hu hy cg hg he
      exact (cd_gaugeRaw (cd_pullRaw hu hy) cg hg).congr_of_eventuallyEq he
    · have cu := hu.of_le h1
      exact ((h.exact_eq.coordinate_vac (cu.differentiableAt one_ne_zero) c₂ hd).gauge_vac
        ((cd_pullRaw cu c₂).differentiableAt one_ne_zero) g₂ hg).congr he
    · rw [he.eq_of_nhds]
      exact (ode_dye dg hg h.thread.det _).1 hode
    · intro hp
      rw [he.eq_of_nhds]
      exact track_dye dg hg hp (c₂.differentiableAt (by decide)) (h.valid.of_le h1) (hv.of_le h1)
        (h.tracks ((hwall hp).self_of_nhdsWithin hp).maps)
        ((hwall hp).mono fun _ h => h.maps) ((hwall hp).mono fun _ h => h.nick)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeThreadAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
