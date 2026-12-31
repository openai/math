module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Red match and zoom chart

Proofs of `ZoomGentleAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Matched

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open SmoothBranching.Frame Ultra.Frame

variable {a : ℕ} {P : ℝ}

lemma wrap (hP : 0 < P) (t : Hy ℝ) :
    ∃ (n : Hy ℤ) (b : ℝ), Near (𝓝 b) (t + n • P) := by
  let n : Hy ℤ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists.choose
  have hk : Ev (t + n • P ∈ Icc 0 (0 + P)) :=
    .of_forall (Ico_subset_Icc_self (existsUnique_add_zsmul_mem_Ico hP t 0).exists.choose_spec)
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_near hk
  exact ⟨n, b, hb⟩

lemma past_back (hP : 0 < P) : Tendsto (fun n : ℤ => n • P) atBot atBot := by
  simp only [zsmul_eq_mul]
  refine Tendsto.atBot_mul_const hP (tendsto_atBot.2 fun b => ?_)
  filter_upwards [eventually_le_atBot ⌊b⌋] with n hn
  exact (Int.cast_le.mpr hn).trans (Int.floor_le b)

section fixed

variable {h : Sheet} {g : Met} {src sink : ℝ → V 3} {r : Rates} {s : ℝ → Slot a}
  (H : h.Matched g P src sink r s)
include H

def rate := H.labeling.choose

lemma labels : h.Labeling g P H.rate := H.labeling.choose_spec
lemma valid : h.Valid g := H.labels.valid
lemma raw : h.Raw g := H.valid.raw
lemma period : h.Periodic g P := H.labels.periodic
lemma source : h.Orbit g src := H.ns.sourcePole.orbit
lemma target : h.Orbit g sink := H.ns.sinkPole.orbit

lemma phase_period (n : ℤ) (t : ℝ) (x : V 3) :
    h.phase (t + n • P) x = h.phase t x :=
  (show Function.Periodic (fun b => h.phase b x) P from fun b =>
    H.period.phase_period b x).zsmul n t

variable [ReadingAPI]

lemma aligned_phase (t : ℝ) : normed (s t).ray = h.phase t (src t) := by
  rw [H.aligned.facts.pRay_eq, H.red, H.valid.invariant, H.source.step]

lemma ready : Ready P g r s := by
  refine ⟨H.aligned, fun t _ => ?_⟩
  rw [← H.aligned.facts.pt]
  exact (H.cd t).of_le (Nat.cast_le.mpr (by omega))

-- Internal results; keep common hypotheses.

set_option linter.unusedSectionVars false
variable [RayAPI] [LabelAPI] [ZoomAPI]
  {t : ℝ} {e l : Phase} {x : V 3}

/-! ## Which rays? -/

lemma orbit_near {u : Hy ℝ} {n : Hy ℤ} {b : ℝ} (hu : Near (𝓝 b) (u + n • P)) :
    Near (𝓝 (src b)) (src u) :=
  (hu.map_nhds ((H.source.cd H.raw).continuous.continuousAt)).congr
    (.of_forall (H.per_src.zsmul n u))

lemma phase_near {u : Hy ℝ} {n : Hy ℤ} {b : ℝ} (hu : Near (𝓝 b) (u + n • P))
    (hx : rad x = 1) {y : Hy (V 3)} (hy : Near (𝓝 x) y) :
    Near (𝓝 (h.phase b x)) (h.phase u y) :=
  ((hu.prodMk hy).map_nhds (H.valid.reg.phase b hx).continuousAt).congr
    (.of_forall (H.phase_period n u y))

lemma red_near {u : Hy ℝ} {n : Hy ℤ} {b : ℝ} (hu : Near (𝓝 b) (u + n • P)) :
    Near (𝓝 (h.phase b (src b))) (normed (s u).ray) :=
  (H.phase_near hu (H.source.rad b) (H.orbit_near hu)).congr
    (.of_forall (H.aligned_phase u).symm)

lemma to_gentle (ha : Frame.Approaches g s t e) : h.Approaches g t e := by
  refine ⟨ha.lives, tendsto_iff_near.mpr fun u hu => ?_⟩
  obtain ⟨n, b, hb⟩ := wrap H.period.pos u
  have hq : Near (𝓝 (h.phase b (src b))) (pRay g t e u) := by
    simpa only [zero_add, sub_add_cancel] using (hu.map ha.tends).add (H.red_near hb)
  have ok := (hb.prodMk hq).map_nhds
    (H.valid.reg.cd_defect b (H.valid.phase_ne b (src b))).continuousAt
  simp only [Function.uncurry, H.valid.defect_phase] at ok
  refine ok.congr (.of_forall ?_)
  intro i
  simp only [defect, ← shift_state, shift_zsmul H.period.sheet]

lemma basin_src (hx : rad x = 1) (hn : x ≠ sink 0) :
    Tendsto (fun u => dist (src u) (h.step g 0 x u)) atBot (𝓝 0) := by
  have hb := H.ns.backward hx hn
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨T,hT⟩ := hb _ (half_pos hδ)
  filter_upwards [eventually_le_atBot (-T)] with u hu
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  exact (hT u (by simpa using neg_le_neg hu)).trans_lt (half_lt_self hδ)

lemma tracks (ha : h.Approaches g t e) :
    Tendsto (fun u => pRay g t e u - h.phase u (h.step g 0 (h.labelAt g t e 0) u))
      atBot (𝓝 0) := by
  have aux : Tendsto (fun u => Real.exp (0.7*H.rate*u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
      (mul_pos (by norm_num) H.labels.gentle.pos))
  have hh := aux.smul ((H.labels.track ha).tendsto_apply tendsto_const_nhds)
  simpa only [labelAt, H.raw.step_comp, smul_smul, mul_neg, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul, zero_smul] using hh

lemma ray_iff : HasLabel g r s t e ↔ h.Approaches g t e ∧ h.labelAt g t e 0 ≠ sink 0 := by
  rw [H.ready.facts.hasLabel_iff]
  constructor
  · intro ha
    refine ⟨H.to_gentle ha, fun he => ?_⟩
    have he' := ha.tends.sub (H.tracks (H.to_gentle ha))
    simp only [H.aligned_phase, he, H.target.step, sub_sub_sub_cancel_left, sub_self] at he'
    have echo (z : ℝ → V 3) (hz : Function.Periodic z P) (n : ℤ) :
        h.phase (n • P) (z (n • P)) = h.phase 0 (z 0) := by
      simpa only [zero_add, H.phase_period] using
        ((H.phase_period n 0 _).trans (congrArg (h.phase 0) (hz.zsmul n 0)))
    have he'' := he'.comp (past_back H.period.pos)
    simp only [Function.comp_def, echo _ H.per_src, echo _ H.per_sink] at he''
    have ee := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he'')
    refine H.ns.ne 0 ?_
    simpa only [H.valid.angle_phase, angle_eq (H.target.rad 0), angle_eq (H.source.rad 0)]
      using congrArg (fun z => angle z.1) ee.symm
  · rintro ⟨ha,hn⟩
    refine ⟨ha.lives, tendsto_iff_near.mpr fun u hu => ?_⟩
    obtain ⟨n, b, hb⟩ := wrap H.period.pos u
    have hb' := H.phase_near hb (H.source.rad b)
      ((H.orbit_near hb).trans_dist (hu.map (H.basin_src (by apply rad_step) hn)))
    simpa only [zero_add, sub_add_cancel, sub_self] using
      ((hu.map (H.tracks ha)).add hb').sub (H.red_near hb)

lemma sheet_iff (hx : rad x = 1) :
    HasLabel g r s 0 (h.phase 0 x) ↔ x ≠ sink 0 := by
  rw [H.ray_iff, labelAt, H.valid.label_phase, H.raw.step_self, angle_eq hx,
    angle_eq hx, and_iff_right (H.valid.approaches_phase 0 x)]

lemma κ_bounds : 0.9*H.rate ≤ r.κ ∧ r.κ ≤ 1.1*H.rate := by
  obtain ⟨A,hA⟩ := H.labels.gentle.m_hi 1 zero_lt_one
  obtain ⟨B,hB⟩ := H.labels.gentle.m_lo 1 zero_lt_one
  obtain ⟨n, hn⟩ := ((past_back H.period.pos).eventually
    (eventually_lt_atBot (-max 0 (max A B)))).exists
  change n • P < -max 0 (max A B) at hn
  have he : h.m g 0 (src 0) (n • P) = Real.exp ((n • P) * r.κ) := by
    have hz := H.raw.orbit_m_zsmul H.period H.source H.per_src 0 n
    rw [zero_add] at hz
    rw [hz, m, ← H.red, H.aligned.facts.red.mult, zsmul_eq_mul, mul_assoc]
    apply Complex.ofReal_injective
    simp [Complex.exp_int_mul]
  rcases max_lt_iff.mp (show max 0 (max A B) < -(n • P) by simpa using neg_lt_neg hn)
    with ⟨h0,h1⟩
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h1
  specialize hA 0 _ (n • P) (H.source.rad 0) (by simpa using ha.le)
  specialize hB 0 _ (n • P) (H.source.rad 0) (by simpa using hb.le)
  simp only [Pi.mul_apply, Pi.inv_apply, weight, he, ← Real.exp_neg, ← Real.exp_add,
    Real.exp_le_one_iff] at hA hB
  constructor
  · apply le_of_mul_le_mul_right _ h0
    linear_combination hA
  · apply le_of_mul_le_mul_right _ h0
    linear_combination hB

lemma track_slow (i : Fin 2) (ha : h.Approaches g t e) :
    Tendsto (fun u => Real.exp (-u * r.b i) •
      ((ray g t e u).1 - (ray g 0 (h.phase 0 (h.labelAt g t e 0)) u).1))
      atBot (𝓝 0) := by
  have hi : 0 < 0.7*H.rate - r.b i := by
    rw [← H.aligned.valid.κ_mul_α]
    have hh := mul_lt_mul_of_pos_left (H.aligned.valid.α_small i) H.aligned.valid.κ_pos
    linarith only [hh, H.κ_bounds.2, H.labels.gentle.pos]
  have ht := (H.labels.track ha).tendsto_apply tendsto_const_nhds
  have hu : Tendsto (fun u => Real.exp ((0.7*H.rate-r.b i)*u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hi)
  have hv := hu.smul (continuous_fst.continuousAt.tendsto.comp ht)
  rw [zero_smul] at hv
  refine hv.congr' (.of_forall fun u => ?_)
  simp only [Function.comp_def, Prod.smul_fst, smul_smul, ← Real.exp_add, Prod.fst_sub,
    show (0.7*H.rate-r.b i)*u + 0.7*H.rate*(-u) = -u * r.b i by ring]
  rw [show (ray g 0 _ u).1 = (pRay g 0 (h.phase 0 (h.labelAt g t e 0)) u).1 from rfl,
    H.valid.invariant, labelAt, labelAt, H.raw.step_comp]
  rfl

/-- A ray and its gentle tracker have the same limiting zoom angle:
the angular dilation is much slower than tracking. Test at period multiples. -/
lemma angular_eq (hl : Frame.Label g r s t e l) :
    sp l.1 = h.toY g r s (h.labelAt g t e 0) := by
  obtain ⟨ha,hn⟩ := H.ray_iff.mp hl.hasLabel
  have hq := ((H.sheet_iff (by apply rad_step)).mpr hn).spec
  funext i
  have hu := (tendsto_pi_nhds.mp hl.tendsto.fst_nhds i.succ).sub
    (tendsto_pi_nhds.mp hq.tendsto.fst_nhds i.succ)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (hu.comp (past_back H.period.pos)) ?_
  have hv := tendsto_const_nhds (x := (s 0).A⁻¹) |>.matrix_mulVec
    (continuous_sp.continuousAt.tendsto.comp (H.track_slow i ha))
  rw [sp_zero, Matrix.mulVec_zero] at hv
  refine ((tendsto_pi_nhds.mp hv i).comp (past_back H.period.pos)).congr' (.of_forall fun n => ?_)
  have hs : s (n • P) = s 0 := by simpa using H.aligned.periodic.zsmul n 0
  simp only [Function.comp_def, comoving, hs, Rates.dilPhase, Pi.mul_apply, Slot.back, Slot.inv,
    tx_succ, ← mul_sub, ← Pi.sub_apply _ _ i,
    ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, sp_smul, sp_sub, Matrix.mulVec_smul]
  rfl

/-! ## A local chart wherever defined -/

def full (h : Sheet) (g : Met) (r : Rates) (s : ℝ → Slot a) (x : V 3) : V 3 :=
  tx (rad x) (h.toY g r s x)

lemma toY_angle (x : V 3) : h.toY g r s (angle x) = h.toY g r s x := by
  unfold toY
  rw [H.valid.canonical.phase]

lemma cdY (hx : rad x = 1) (hn : x ≠ sink 0) :
    ContDiffAt ℝ 1 (h.toY g r s) x := by
  have hf := (H.raw.reg_one.phase 0 hx).comp x
    ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id)
  have hb := ((H.sheet_iff hx).mpr hn).spec
  have hu := (hb.facts H.ready).cd_label.comp x
    ((contDiffAt_const (c := (0:ℝ))).prodMk hf)
  exact contDiff_sp.contDiffAt.comp _ hu.fst

lemma cd_full (hx : rad x = 1) (hn : x ≠ sink 0) :
    ContDiffAt ℝ 1 (full h g r s) x :=
  (txCLE 2).contDiff.contDiffAt.comp _ ((contDiffAt_rad
    (rad_pos_iff.mp (hx ▸ zero_lt_one))).prodMk (H.cdY hx hn))

lemma local_right (hx : rad x = 1) (hn : x ≠ sink 0) :
    ∃ F : V 2 → V 3,
      F (h.toY g r s x) = x ∧ ContDiffAt ℝ 1 F (h.toY g r s x) ∧
      ∀ᶠ y in 𝓝 (h.toY g r s x), rad (F y) = 1 ∧ F y ≠ sink 0 ∧ h.toY g r s (F y) = y := by
  let y := h.toY g r s x
  let k := Frame.label g r s 0 (h.phase 0 x)
  have hf := (((H.sheet_iff hx).mpr hn).spec.facts H.ready)
  let K := fun v : V 2 => (tx (k.1 0) v, k.2)
  let e := fun v => ofLabel g r s 0 (K v)
  have hk : K y = k := Prod.ext (tx_sp k.1) rfl
  have he : e y = h.phase 0 x := by dsimp [e]; rw [hk]; exact hf.ofLabel_eq
  have hu : ContDiffAt ℝ 1 (fun v => ((0:ℝ), K v)) y :=
    contDiffAt_const.prodMk (((txCLE 2).contDiff.contDiffAt.comp _
      (contDiffAt_const.prodMk contDiffAt_id)).prodMk contDiffAt_const)
  have hed : ContDiffAt ℝ 1 e y := by
    refine ContDiffAt.comp (g := fun z => ofLabel g r s z.1 z.2) y ?_ hu
    simpa only [hk] using hf.cd_ofLabel
  refine ⟨fun v => h.label g 0 (e v), ?_, ?_, ?_⟩
  · change h.label g 0 (e y) = x
    rw [he, H.valid.label_phase, angle_eq hx]
  · refine ContDiffAt.comp (f := fun v => ((0:ℝ), e v)) (g := fun z => h.label g z.1 z.2) y ?_
      ((contDiffAt_const (c := (0:ℝ))).prodMk hed)
    simpa only [he] using H.labels.label_cd (H.valid.approaches_phase 0 x)
  · have hr : ∀ᶠ v in 𝓝 y, Reaches g r s 0 (K v) :=
      hu.continuousAt.eventually (p := fun z => Reaches _ _ _ z.1 z.2)
        (by simpa only [hk] using hf.eventually_reaches)
    refine hr.mono fun v hv => ?_
    obtain ⟨ha,hn⟩ := H.ray_iff.mp hv.spec.hasLabel
    have hx := H.labels.label_unit ha
    have hei := H.angular_eq hv.spec
    rw [labelAt, H.raw.step_self, angle_eq hx] at hn hei
    exact ⟨hx, hn, hei.symm.trans (sp_tx _ _)⟩

lemma rank_full (hx : rad x = 1) (hn : x ≠ sink 0) :
    (fderiv ℝ (full h g r s) x).IsInvertible := by
  let A := full h g r s
  let y := A x
  obtain ⟨F,hF,hc,he⟩ := H.local_right hx hn
  have hy0 : y 0 = 1 := (tx_zero ..).trans hx
  have hy : sp y = h.toY g r s x := sp_tx ..
  rw [← hy] at hF hc he
  let B := fun v : V 3 => v 0 • F (sp v)
  have hb : B y = x := by simp [B,hy0,hF]
  have bd : DifferentiableAt ℝ B y :=
    ((contDiffAt_apply ℝ ℝ 0 y).smul (hc.comp _ contDiff_sp.contDiffAt)).differentiableAt one_ne_zero
  have he' : A ∘ B =ᶠ[𝓝 y] id := by
    have hp := ((continuous_apply 0).continuousAt (x := y)).eventually
      (lt_mem_nhds (show 0 < y 0 by rw [hy0]; norm_num))
    filter_upwards [hp, continuous_sp.continuousAt.eventually he] with v hv h
    simp only [Function.comp_apply, A, B, full, rad_smul, h.1, mul_one, abs_of_pos hv]
    rw [← H.toY_angle, angle_smul hv, angle_eq h.1, h.2.2, tx_sp]
    rfl
  have ad : DifferentiableAt ℝ A (B y) :=
    hb.symm ▸ (H.cd_full hx hn).differentiableAt one_ne_zero
  have K := fderiv_comp y ad bd
  rw [he'.fderiv_eq, fderiv_id, hb] at K
  let D := fderiv ℝ A x
  have surj : Function.Surjective D.toLinearMap := fun v =>
    ⟨_, DFunLike.congr_fun K.symm v⟩
  exact ⟨ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr surj))
    (LinearMap.range_eq_top.mpr surj), rfl⟩

/-! ## Globalize by echo -/

def comLabel (h : Sheet) (g : Met) (r : Rates) (s : ℝ → Slot a) (x : V 3) : V 3 :=
  (Frame.label g r s 0 (h.phase 0 x)).1

lemma echo_full (hx : rad x = 1) (hn : x ≠ sink 0) (n : ℤ) :
    let y := h.step g 0 x (n • P)
    y ≠ sink 0 ∧ comLabel h g r s y = r.dil (n • P) * comLabel h g r s x := by
  have ha := ((H.sheet_iff hx).mpr hn).spec
  have hb := (ha.facts H.ready).shift (H.valid.lives 0 x (n • P))
  obtain ⟨c,hc,hce⟩ := exists_rescale (ray g 0 (h.phase 0 x) (n • P))
  have hu := (((hb.facts H.ready).rescaled hc).facts H.ready).echo (-n)
  have hp : h.phase (n • P) = h.phase 0 := by
    funext z
    simpa using H.phase_period n 0 z
  rw [neg_smul, add_neg_cancel, neg_neg, ← hce, ← pRay, H.valid.invariant, hp] at hu
  exact ⟨(H.sheet_iff (rad_step ..)).mp hu.hasLabel, congrArg Prod.fst hu.label_eq⟩

lemma echo_Y (hx : rad x = 1) (hn : x ≠ sink 0) (n : ℤ) :
    h.toY g r s (h.step g 0 x (n • P)) = sp (r.dil (n • P)) * h.toY g r s x :=
  congrArg sp (H.echo_full hx hn n).2

lemma com_zero : comLabel h g r s (src 0) = 0 := by
  obtain ⟨c,hc,hce⟩ := exists_rescale (s 0).ray
  have hh := ((H.ready.facts.label_center 0).facts H.ready).rescaled hc
  simp only [Frame.center, neg_zero, zero_mul, Real.exp_zero, rescale_one, ← hce,
    H.aligned_phase] at hh
  exact congrArg Prod.fst hh.label_eq

lemma Y_zero : h.toY g r s (src 0) = 0 :=
  congrArg sp H.com_zero

lemma tends_src (hx : rad x = 1) (hn : x ≠ sink 0) :
    Tendsto (fun n : ℤ => h.step g 0 x (n • P)) atBot (𝓝 (src 0)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (((H.basin_src hx hn).comp (past_back H.period.pos)).congr' (.of_forall fun n => ?_))
  have he : src (n • P) = src 0 := by simpa using H.per_src.zsmul n 0
  rw [Function.comp_apply, he, dist_comm]

lemma inj_Y {z : V 3} (hx : rad x = 1) (hn : x ≠ sink 0) (hz : rad z = 1) (hz' : z ≠ sink 0)
    (he : h.toY g r s x = h.toY g r s z) : x = z := by
  have hr := H.source.rad 0
  have hne := H.ns.ne 0
  obtain ⟨U,hU,hinj⟩ := ((H.cd_full hr hne).tendsCAt
    (l := pure ())).eventually_injOn le_rfl (H.rank_full hr hne)
  obtain ⟨n,hx',hz''⟩ := (((H.tends_src hx hn).eventually_mem hU).and
    ((H.tends_src hz hz').eventually_mem hU)).exists
  refine (H.raw.step_bijOn 0 (n • P)).injOn hx hz
    ((eventually_pure.mp hinj) hx' hz'' ?_)
  simp only [full, rad_step, H.echo_Y hx hn, H.echo_Y hz hz', he]

lemma right_Y (y : V 2) : ∃ x, rad x = 1 ∧ x ≠ sink 0 ∧ h.toY g r s x = y := by
  obtain ⟨F,-,-,hF⟩ := H.local_right (H.source.rad 0) (H.ns.ne 0)
  rw [H.Y_zero] at hF
  have hdil : Tendsto (fun n : ℤ => sp (r.dil (n • P)) * y) atBot (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ht := Real.tendsto_exp_atBot.comp ((past_back H.period.pos).atBot_mul_const
      (H.aligned.valid.speed_pos i.succ))
    simpa only [zero_mul] using! ht.mul_const (y i)
  obtain ⟨n,hx,hn,he⟩ := (hdil.eventually hF).exists
  refine ⟨_, rad_step .., (H.echo_full hx hn (-n)).1, ?_⟩
  rw [H.echo_Y hx hn, he, ← mul_assoc]
  change sp (_ * _) * y = y
  rw [← r.dil_add, neg_smul, neg_add_cancel, r.dil_zero]
  exact one_mul y

lemma A_spec (y : V 2) :
    rad (h.toA g r s y) = 1 ∧ h.toA g r s y ≠ sink 0 ∧ h.toY g r s (h.toA g r s y) = y := by
  have hu : rad (h.toA g r s y) = 1 ∧ HasLabel g r s 0 (h.phase 0 (h.toA g r s y)) ∧
      h.toY g r s (h.toA g r s y) = y := by
    obtain ⟨x,hx,hn,he⟩ := H.right_Y y
    exact Classical.epsilon_spec (p := fun x =>
      rad x = 1 ∧ HasLabel g r s 0 (h.phase 0 x) ∧ h.toY g r s x = y)
      ⟨x, hx, (H.sheet_iff hx).mpr hn, he⟩
  exact ⟨hu.1, (H.sheet_iff hu.1).mp hu.2.1, hu.2.2⟩

lemma A_eq (hx : rad x = 1) (hn : x ≠ sink 0) {y} (he : h.toY g r s x = y) :
    h.toA g r s y = x :=
  H.inj_Y (H.A_spec y).1 (H.A_spec y).2.1 hx hn ((H.A_spec y).2.2.trans he.symm)

lemma A_zero : h.toA g r s 0 = src 0 :=
  H.A_eq (H.source.rad 0) (H.ns.ne 0) H.Y_zero

lemma echo_A (n : ℤ) (y : V 2) :
    h.toA g r s (sp (r.dil (n • P)) * y) = h.step g 0 (h.toA g r s y) (n • P) := by
  obtain ⟨hx,hn,he⟩ := H.A_spec y
  apply H.A_eq (rad_step ..) (H.echo_full hx hn n).1
  rw [H.echo_Y hx hn, he]

lemma echo_Z (n : ℤ) (y : V 2) :
    h.zFace g r s (sp (r.dil (n • P)) * y) = r.dil (n • P) 0 * h.zFace g r s y := by
  obtain ⟨hx,hn,-⟩ := H.A_spec y
  rw [zFace, H.echo_A]
  exact congrFun (H.echo_full hx hn n).2 0

def fullInv (h : Sheet) (g : Met) (r : Rates) (s : ℝ → Slot a) (z : V 3) : V 3 :=
  z 0 • h.toA g r s (sp z)

lemma fullInv_left (hn : HasLabel g r s 0 (h.phase 0 x)) :
    fullInv h g r s (full h g r s x) = x := by
  have hz : angle x ≠ sink 0 := (H.sheet_iff (rad_angle x)).mp
    (by rwa [H.valid.canonical.phase])
  rw [fullInv, full, tx_zero, sp_tx, H.A_eq (rad_angle x) hz (H.toY_angle x)]
  exact rad_smul_angle x

end fixed

/-! ## Comparison -/

structure Scan (h₀ : Sheet) (g₀ : Met) (P : ℝ) (src₀ sink₀ : ℝ → V 3)
    (r₀ : Rates) (s₀ : ℝ → Slot a)
    (h : Hy Sheet) (g : Hy Met) (r : Hy Rates) (s : Hy (ℝ → Slot a)) : Prop where
  model : h₀.Matched g₀ P src₀ sink₀ r₀ s₀
  target : Ev (∃ src sink, h.Matched g P src sink r s)
  sheet : TendsCOn 1 uf (fun _ => h.state) h₀.state {v | rad v.2 = 1}
  rates : Near (𝓝 r₀) r
  slots : TendsCOn 5 uf (fun _ => s) s₀ univ
  mild (t x) : rad x = 1 → PlotAt 2 uf (fun _ (_ : ℝ) => g) (fun _ => g₀) (0, h₀.pt t x)
  red (t : ℝ) :
    PlotAt (a+20 : ℕ) uf (fun _ (_ : ℝ) => g) (fun _ => g₀) (0, (s₀ t).pt t)

variable {h₀ : Sheet} {g₀ : Met} {src₀ sink₀ : ℝ → V 3} {r₀ : Rates} {s₀ : ℝ → Slot a}
    {h : Hy Sheet} {g : Hy Met} {r : Hy Rates} {s : Hy (ℝ → Slot a)}
    (B : Scan h₀ g₀ P src₀ sink₀ r₀ s₀ h g r s)
    {x₀ : V 3}
variable [ReadingAPI] [ZoomAPI] [LabelAPI] [RayAPI]

-- Common hypotheses in internal proofs.

set_option linter.unusedSectionVars false

lemma slot_point (H : h₀.Matched g₀ P src₀ sink₀ r₀ s₀) (t : ℝ) :
    (s₀ t).pt t = h₀.pt t (src₀ t) :=
  congrArg (fun e : Phase => tx t e.1) (H.aligned_phase t)

lemma scan_fixed (H : h₀.Matched g₀ P src₀ sink₀ r₀ s₀) :
    Scan h₀ g₀ P src₀ sink₀ r₀ s₀ h₀ g₀ r₀ s₀ where
  model := H
  target := .of_forall ⟨_, _, H⟩
  sheet z hz := (H.raw.reg_one z.1 (x:=z.2) hz).tendsCAt
  rates := .const r₀
  slots t _ := by
    have hd : ContDiff ℝ (4 + 1 : ℕ) s₀ :=
      H.aligned.facts.cd_of_reg (H.ready.reg.mono (Nat.cast_le.mpr (by omega)))
    exact hd.contDiffAt.tendsCAt
  mild t x _ := by
    have hr : Regular g₀ (h₀.pt t x) := (H.valid.lives t x t).start.1
    exact plotAt_dummy ((H.labels.cd t x).of_le (by decide)).tendsCAt hr
      (tendsto_snd.eventually hr.eventually) 0
  red t := plotAt_dummy (H.cd t).tendsCAt (H.aligned.good t).reg
    (tendsto_snd.eventually (H.aligned.good t).reg.eventually) 0

namespace Scan
include B

lemma plot : ZoomPlot 1 uf (fun _ (_ : ℝ) => P) (fun _ _ => g)
    (fun _ _ => r) (fun _ _ => s) (fun _ => P) (fun _ => g₀)
    (fun _ => r₀) (fun _ => s₀) 0 where
  ready := .of_forall fun _ => B.model.ready
  eventually_ready := tendsto_fst.eventually <| B.target.mono fun ⟨_,_,H⟩ => H.ready
  plot t := (B.red t).of_le (Nat.cast_le.mpr (by omega))
  tends_P := tendsCAt_const tendsto_const_nhds
  tends_r := tendsCAt_const B.rates
  tends_s t := contDiffAt_snd.tendsCAt.andThen ((B.slots t trivial).of_le (by decide))

lemma labeled (hx : rad x₀ = 1) (hn : x₀ ≠ sink₀ 0) :
    LabelPlotFacts 1 uf (fun _ (_ : ℝ) => g) (fun _ _ => r) (fun _ _ => s)
      (fun _ => g₀) (fun _ => r₀) (fun _ => s₀) 0 0 (h₀.phase 0 x₀)
      (Frame.label g₀ r₀ s₀ 0 (h₀.phase 0 x₀)) := by
  refine (B.plot.facts le_rfl).labeled ((B.model.sheet_iff hx).mpr hn).spec fun u _ => ?_
  change PlotAt _ _ _ _ (0, tx u (pRay g₀ 0 (h₀.phase 0 x₀) u).1)
  rw [B.model.valid.invariant]
  exact B.mild _ _ (rad_step ..)

lemma tendsPhase (hx : rad x₀ = 1) :
    TendsCAt 1 uf (fun _ => h.phase 0) (h₀.phase 0) x₀ := by
  have hh := ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id).tendsCAt.andThen
    (B.sheet (0,x₀) hx)
  exact (contDiffAt_id.tendsCAt.prodMk hh).post (cd_toPhase hx _)

lemma tendsPre (hx : rad x₀ = 1) :
    TendsCAt 1 uf (fun _ x => ((0:ℝ),(0:ℝ),h.phase 0 x))
      (fun x => ((0:ℝ),(0:ℝ),h₀.phase 0 x)) x₀ :=
  contDiffAt_const.tendsCAt.prodMk (contDiffAt_const.tendsCAt.prodMk (B.tendsPhase hx))

lemma tendsComLabel (hx : rad x₀ = 1) (hn : x₀ ≠ sink₀ 0) :
    TendsCAt 1 uf (fun _ => comLabel h g r s) (comLabel h₀ g₀ r₀ s₀) x₀ :=
  ((B.tendsPre hx).andThen (B.labeled hx hn).tends_label).post contDiffAt_fst

lemma tendsY (hx : rad x₀ = 1) (hn : x₀ ≠ sink₀ 0) :
    TendsCAt 1 uf (fun _ => h.toY g r s) (h₀.toY g₀ r₀ s₀) x₀ :=
  (B.tendsComLabel hx hn).post contDiff_sp.contDiffAt

lemma tendsFullInv (hx : rad x₀ = 1) (hn : x₀ ≠ sink₀ 0) :
    TendsCAt 1 uf (fun _ => fullInv h g r s) (fullInv h₀ g₀ r₀ s₀) (full h₀ g₀ r₀ s₀ x₀) := by
  have ht : TendsCAt 1 uf (fun _ => full h g r s) (full h₀ g₀ r₀ s₀) x₀ :=
    ((contDiffAt_rad (rad_pos_iff.mp (hx ▸ zero_lt_one))).tendsCAt.prodMk
      (B.tendsY hx hn)).post (txCLE 2).contDiff.contDiffAt
  refine ht.inverse le_rfl (B.model.rank_full hx hn) ?_ ?_
  · filter_upwards [tendsto_fst.eventually B.target,
      (tendsto_fst.prodMk (B.tendsPre hx).tendsto).eventually
        (B.labeled hx hn).eventually_hasLabel]
      with ⟨i,x⟩ ⟨_,_,H⟩ h
    exact H.fullInv_left h
  · exact (((B.tendsPre hx).contDiffAt.continuousAt.eventually
      (B.labeled hx hn).hasLabel)).mono fun _ hz => B.model.fullInv_left hz

lemma tendsA (y : V 2) :
    TendsCAt 1 uf (fun _ => h.toA g r s) (h₀.toA g₀ r₀ s₀) y := by
  obtain ⟨hx,hn,he⟩ := B.model.A_spec y
  have ht := B.tendsFullInv hx hn
  rw [full, he, hx] at ht
  have hp : ContDiffAt ℝ 1 (tx 1) y :=
    (txCLE 2).contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [fullInv, tx_zero, sp_tx, one_smul] using hp.tendsCAt.andThen ht

lemma tendsZ (y : V 2) :
    TendsCAt 1 uf (fun _ => h.zFace g r s) (h₀.zFace g₀ r₀ s₀) y :=
  ((B.tendsA y).andThen (B.tendsComLabel (B.model.A_spec y).1 (B.model.A_spec y).2.1)).post
    (contDiffAt_apply ℝ ℝ 0 _)

end Scan

/-! ## Seeing the sheet in zoom coordinates -/

/-- Actual comoving positions along generators parameterized by limiting Y. -/
def zoomPos (h : Sheet) (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (y : V 2) : V 3 :=
  (comoving r s t (ray g 0 (h.phase 0 (h.toA g r s y)) t)).1

namespace Scan
include B

lemma tendsZoomPos (y : V 2) {t : Hy ℝ} (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ => zoomPos h g r s t)
      (fun z => comLabel h₀ g₀ r₀ s₀ (h₀.toA g₀ r₀ s₀ z)) y := by
  obtain ⟨hx,hn,-⟩ := B.model.A_spec y
  exact ((B.tendsA y).andThen (((B.tendsPre hx).post contDiffAt_snd).andThen
    ((B.labeled hx hn).tends_comoving ht))).post contDiffAt_fst

lemma adjustY {y : V 2} {t : Hy ℝ} (ht : Near atBot t) {w : Hy (V 2)} (hw : Near (𝓝 y) w) :
    ∃ v : Hy (V 2), Near (𝓝 y) v ∧ Ev (sp (zoomPos h g r s t v) = w) := by
  have hb : TendsCAt 1 uf (fun _ z => sp (zoomPos h g r s t z)) id y := by
    have hh := (B.tendsZoomPos y ht).post contDiff_sp.contDiffAt
    rw [show (fun z => sp (comLabel h₀ g₀ r₀ s₀ (h₀.toA g₀ r₀ s₀ z))) = id from
      funext (fun z => (B.model.A_spec z).2.2)] at hh
    exact hh
  obtain ⟨f,f₀,hf,-,he,hv,-⟩ := hb.exists_inverse le_rfl (by
    rw [fderiv_id]; exact ⟨ContinuousLinearEquiv.refl .., rfl⟩)
  have he' : f₀ y = y := he.self_of_nhds
  have hr := hf.near hw
  simp only [id_eq, he'] at hr
  exact ⟨_, hr, hw.index_pair.ev hv⟩

end Scan

def alignedGap (h : Sheet) (s : ℝ → Slot a) (t : ℝ) (x : V 3) : ℝ :=
  h.gap (tx t ((s t).X x))

def projected (h : Sheet) (g : Met) (s : ℝ → Slot a) (t : ℝ) (x : V 3) : V 3 :=
  h.step g t (angle ((s t).X x)) 0

lemma dil_cancel (r : Rates) (t : ℝ) (v : V 3) :
    r.dil t * (r.dil (-t) * v) = v := by
  rw [← mul_assoc, ← r.dil_add, add_neg_cancel, r.dil_zero, one_mul]

section fixed
variable (H : h₀.Matched g₀ P src₀ sink₀ r₀ s₀)
include H

lemma zoomPos_graph (t : ℝ) (y : V 2) :
    let x := r₀.dil t * zoomPos h₀ g₀ r₀ s₀ t y
    alignedGap h₀ s₀ t x = 0 ∧ projected h₀ g₀ s₀ t x = h₀.toA g₀ r₀ s₀ y := by
  dsimp only [zoomPos, alignedGap, projected, comoving, Rates.dilPhase, Slot.back]
  rw [dil_cancel, (H.aligned.good t).ok.X_inv,
    show (ray g₀ 0 _ t).1 = (pRay g₀ 0 _ t).1 from rfl, H.valid.invariant]
  refine ⟨H.valid.gap_pt .., ?_⟩
  rw [H.valid.angle_phase, angle_eq (rad_step ..), H.raw.step_inv _ (H.A_spec y).1]

lemma aligned_per : Function.Periodic (alignedGap h₀ s₀) P := by
  intro t
  funext x
  simp only [alignedGap, H.aligned.periodic t, gap, RadGraph.gap_tx, radGraph,
    Sheet.r, H.period.state_period]

lemma slope_per : Function.Periodic (h₀.gapSlope s₀) P := by
  intro t
  exact congrArg (fun f => deriv (fun z => f (tx z 0)) 0) (H.aligned_per t)

lemma slope_pos (t : ℝ) : 0 < h₀.gapSlope s₀ t := by
  let c := (s₀ t).c
  let q := h₀.pt t (src₀ t)
  let v := tx (0:ℝ) (tx c 0 : V 3)
  have hc : 0 < c := (H.aligned.good t).ok.c_pos
  have hx (z : ℝ) : tx t ((s₀ t).X (tx z 0)) = q + z • v := by
    dsimp only [v,c,q]
    rw [← H.slot_point]
    simp [Slot.pt, Slot.X, ← tx_add, ← tx_smul, mul_comm z]
  have hd : HasFDerivAt h₀.gap (fderiv ℝ h₀.gap q) q :=
    ((H.valid.radGraph_reg.cd_gap_zero trivial (H.valid.gap_pt t (src₀ t))).differentiableAt
      (by decide)).hasFDerivAt
  have he : h₀.gapSlope s₀ t = fderiv ℝ h₀.gap q v := by
    simp only [gapSlope, hx]
    have hh : HasDerivAt (fun z : ℝ => q + z • v) v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    refine (HasFDerivAt.comp_hasDerivAt (l := h₀.gap) (l' := fderiv ℝ h₀.gap q) _ ?_ hh).deriv
    simpa only [zero_smul, add_zero] using hd
  rw [he]
  apply pos_of_mul_pos_right _ (H.facing t (src₀ t)).le
  rw [← H.valid.conormal]
  obtain ⟨b,hb,hr⟩ := exists_rescale (s₀ t).ray
  rw [cov, Bichar.cov, wav, ← H.aligned_phase, hr]
  have dot {n : ℕ} (a b : ℝ) (x y : V n) : tx a x ⬝ᵥ tx b y = a*b + x ⬝ᵥ y := by
    rw [dotProduct, Fin.sum_univ_succ]
    rfl
  simp only [v, dot, mul_zero, zero_add, rescale, Slot.ray, Slot.normal, smul_dotProduct,
    dotProduct_zero, one_mul, add_zero, smul_eq_mul]
  exact mul_pos hb (mul_pos (inv_pos.mpr hc) hc)

end fixed

lemma chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {k : ℝ → E}
    (hf : TendsCAt 1 uf (fun _ => f) k 0) {x y : Hy ℝ} (hx : Near (𝓝 0) x) (hy : Near (𝓝 0) y) :
    ∃ m : Hy E, Near (𝓝 (deriv k 0)) m ∧ Ev (f x - f y = (x-y) • m) := by
  rcases (show Ev (x=y) ∨ Ev (x≠y) from ev_or.mp (.of_forall (Classical.em _))) with he|he
  · exact ⟨_, .const _, he.mono fun h => by rw [h]; simp⟩
  let m : Hy E := (x-y)⁻¹ • (f x - f y)
  have hm : Ev (f x - f y = (x-y) • m) :=
    he.mono fun h => (smul_inv_smul₀ (sub_ne_zero.mpr h) _).symm
  refine ⟨m, Metric.tendsto_nhds.mpr fun ε hε => ?_, hm⟩
  filter_upwards [hf.uf_linear hx hy (half_pos hε), hm, he] with i hh hm hn
  rw [hm, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply,
    ← smul_sub, norm_smul, mul_comm (ε/2)] at hh
  exact (dist_eq_norm ..).trans_lt
    ((le_of_mul_le_mul_left hh (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).trans_lt
      (half_lt_self hε))

namespace Scan
include B

lemma tendsGap {z : V 4} (hz : sp z ≠ 0) :
    TendsCAt 1 uf (fun _ => h.gap) h₀.gap z :=
  ((contDiffAt_rad hz).comp z contDiff_sp.contDiffAt).tendsCAt.sub
    (((RadGraph.cd_base hz).tendsCAt.andThen (B.sheet (RadGraph.base z) (rad_angle _))).post
      contDiffAt_fst)

lemma pt_ne (t : ℝ) : (s₀ t).X 0 ≠ 0 := by
  rw [show (s₀ t).X 0 = (h₀.phase t (src₀ t)).1 from
    congrArg Prod.fst (B.model.aligned_phase t)]
  exact B.model.valid.phase_ne _ _

lemma tendsSlot {t : Hy ℝ} {b} {n : Hy ℤ} (ht : Near (𝓝 b) (t + n • P)) :
    Near (𝓝 (s₀ b)) (s t) :=
  ((B.slots b trivial).near ht).congr (B.target.mono fun ⟨_,_,H⟩ =>
    H.aligned.periodic.zsmul n t)

lemma tendsAligned {t : Hy ℝ} {b} {n : Hy ℤ} (ht : Near (𝓝 b) (t + n • P)) :
    TendsCAt 1 uf (fun _ => alignedGap h s t) (alignedGap h₀ s₀ b) 0 := by
  let u : Hy ℝ := t + n • P
  have ht' : Near (𝓝 b) u := ht
  have hv : TendsCAt 1 uf (fun _ => (s u).X) (s₀ b).X 0 :=
    ((tendsCAt_const ((B.slots b trivial).near ht').tendsto).prodMk contDiffAt_id.tendsCAt).post
      (Slot.cd_X contDiffAt_fst contDiffAt_snd)
  have hh : TendsCAt 1 uf (fun _ => alignedGap h s u) (alignedGap h₀ s₀ b) 0 :=
    (((tendsCAt_const ht'.tendsto).prodMk hv).post (txCLE 3).contDiff.contDiffAt).andThen
      (B.tendsGap (z := tx b ((s₀ b).X 0)) (by rw [sp_tx]; exact B.pt_ne b))
  refine hh.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually B.target] with ⟨i,x⟩ ⟨_,_,H⟩
  exact congrFun (H.aligned_per.zsmul n t) x

lemma tendsLine {t : Hy ℝ} {b} {n : Hy ℤ} (ht : Near (𝓝 b) (t + n • P))
    {y : Hy (V 2)} (hy : Near (𝓝 0) y) :
    TendsCAt 1 uf (fun _ z => alignedGap h s t (tx z y))
      (fun z => alignedGap h₀ s₀ b (tx z 0)) 0 :=
  ((contDiffAt_id.tendsCAt.prodMk (tendsCAt_const hy.tendsto)).post
    (txCLE 2).contDiff.contDiffAt).andThen (show TendsCAt _ _ _ _ (tx 0 0) from
      tx_zero_zero.symm ▸ B.tendsAligned ht)

lemma tendsSlope {t : Hy ℝ} {b} {n : Hy ℤ} (ht : Near (𝓝 b) (t + n • P)) :
    Near (𝓝 (h₀.gapSlope s₀ b)) (h.gapSlope s t) := by
  have hh := (Near.const (0:ℝ)).index_pair.map ((B.tendsLine ht (.const 0)).tendsto_fderiv le_rfl)
  simpa only [fderiv_apply_one_eq_deriv] using! hh.clm_apply (.const 1)

lemma speed : Near (𝓝 r₀.speed) r.speed :=
  B.rates.map_nhds (Rates.contDiff_speed (k:=1)).continuous.continuousAt

lemma dil {t : Hy ℝ} (ht : Near atBot t) : Near (𝓝 0) (r.dil t) :=
  near_pi.mpr fun i =>
    Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_pos (B.model.aligned.valid.speed_pos i)
      (B.speed.apply i).tendsto)

/-- At the same (bounded comoving) angular coordinate, hit a
generator exactly. Subtract its zero gap. -/
lemma zone {t : Hy ℝ} {b} {n : Hy ℤ}
    (ht : Near atBot t) (hb : Near (𝓝 b) (t + n • P))
    {x : Hy (V 3)} (hx : Near (𝓝 0) x)
    {y₀ : V 2} (hy : Near (𝓝 y₀) (sp (r.dil (-t) * x))) :
    ∃ z m : Hy ℝ,
      Near (𝓝 (h₀.zFace g₀ r₀ s₀ y₀)) z ∧ Near (𝓝 (h₀.gapSlope s₀ b)) m ∧
      Ev (alignedGap h s t x = (x 0 - r.dil t 0 * z) * m) ∧
      Near (𝓝 (h₀.toA g₀ r₀ s₀ y₀)) (projected h g s t (tx (r.dil t 0 * z) (sp x))) := by
  obtain ⟨v,hv,he⟩ := B.adjustY ht hy
  let z : Hy ℝ := zoomPos h g r s t v 0
  have hz : Near (𝓝 (h₀.zFace g₀ r₀ s₀ y₀)) z :=
    ((B.tendsZoomPos y₀ ht).near hv).apply 0
  have hq : Ev (alignedGap h s t (tx (r.dil t 0 * z) (sp x)) = 0 ∧
      projected h g s t (tx (r.dil t 0 * z) (sp x)) = h.toA g r s v) := by
    filter_upwards [B.target, he] with i ⟨_,_,H⟩ he
    have hw : sp (r.dil t * zoomPos h g r s t v) = sp x := by
      change sp (r.dil t) * sp (zoomPos h g r s t v) = _
      rw [he]
      exact congrArg sp (dil_cancel r t x)
    rw [← hw, show r.dil t 0 * z = (r.dil t * zoomPos h g r s t v) 0 from rfl, tx_sp]
    exact H.zoomPos_graph t v
  have hw : Near (𝓝 0) (r.dil t 0 * z) := by simpa using ((B.dil ht).apply 0).mul hz
  have hy' : Near (𝓝 0) (sp x) := hx.map_nhds continuous_sp.continuousAt
  obtain ⟨m,hm,hm'⟩ := chord (B.tendsLine hb hy') (hx.apply 0) hw
  refine ⟨z,m,hz,hm,?_, ((B.tendsA y₀).near hv).congr (hq.mono fun h => h.2.symm)⟩
  filter_upwards [hq, hm'] with i hi he
  simpa only [tx_sp, hi.1, sub_zero, smul_eq_mul] using he

lemma dil_back {t : Hy ℝ} {v : Hy (V 3)} {v₀} (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (sp v₀)) (sp (r.dil (-t) * (r.dil t * v))) := by
  refine (hv.map_nhds continuous_sp.continuousAt).congr (.of_forall ?_)
  intro i
  rw [← mul_assoc, ← r.dil_add, neg_add_cancel, r.dil_zero, one_mul]

lemma shrink {t : Hy ℝ} {v : Hy (V 3)} {v₀}
    (ht : Near atBot t) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 0) (r.dil t * v) := by simpa using (B.dil ht).mul hv

lemma rawGap {t : Hy ℝ} {b} {n : Hy ℤ} {v : Hy (V 3)} {v₀}
    (ht : Near atBot t) (hb : Near (𝓝 b) (t + n • P)) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 ((v₀ 0 - h₀.zFace g₀ r₀ s₀ (sp v₀)) * h₀.gapSlope s₀ b))
      (alignedGap h s t (r.dil t * v) / r.dil t 0) := by
  obtain ⟨z,m,hz,hm,he,-⟩ := B.zone ht hb (B.shrink ht hv) (B.dil_back hv)
  refine (((hv.apply 0).sub hz).mul hm).congr (he.mono fun he => ?_)
  rw [he, Pi.mul_apply, ← mul_sub, mul_assoc, mul_div_cancel_left₀ _ (r.dil_pos _ _).ne']

lemma scaled {t : Hy ℝ} {v : Hy (V 3)} {v₀} (ht : Near atBot t) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (v₀ 0 - h₀.zFace g₀ r₀ s₀ (sp v₀))) (h.scaledGap r s t v) := by
  obtain ⟨n,b,hb⟩ := wrap B.model.period.pos t
  have hne := (B.model.slope_pos b).ne'
  have hh := (B.rawGap ht hb hv).div (B.tendsSlope hb) hne
  rw [mul_div_cancel_right₀ _ hne] at hh
  refine hh.congr (.of_forall ?_)
  intro i
  rw [div_div, mul_comm _ (h.gapSlope s t)]
  rfl

lemma graphProjected {t : Hy ℝ} {x : Hy (V 3)} (ht : Near atBot t) (hx : Near (𝓝 0) x)
    {y₀ : V 2} (hy : Near (𝓝 y₀) (sp (r.dil (-t) * x))) (hzero : Ev (alignedGap h s t x = 0)) :
    Near (𝓝 (h₀.toA g₀ r₀ s₀ y₀)) (projected h g s t x) := by
  obtain ⟨n,b,hb⟩ := wrap B.model.period.pos t
  obtain ⟨z,m,-,hm,he,hq⟩ := B.zone ht hb hx hy
  refine hq.congr ?_
  filter_upwards [hm.ev_pos (B.model.slope_pos b), he, hzero] with i hi he hz
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans hz)).resolve_right hi.ne')
  rw [← ha, tx_sp]

lemma ratio {t : Hy ℝ} (ht : Near atBot t) :
    Near (𝓝 0) (r.dil t 0 • sp (r.dil (-t))) := by
  refine near_pi.mpr fun i => ?_
  have hp : 0 < r₀.speed 0 - r₀.speed i.succ := by
    have hv := B.model.aligned.valid
    rw [Rates.speed_zero, Rates.speed_succ, ← hv.κ_mul_α]
    exact sub_pos.mpr (mul_lt_of_lt_one_right hv.κ_pos ((hv.α_small i).trans (by norm_num)))
  have hn : Near (𝓝 0) (Real.exp (t * (r.speed 0 - r.speed i.succ))) :=
    Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_pos hp
      ((B.speed.apply 0).sub (B.speed.apply i.succ)).tendsto)
  refine hn.congr (.of_forall ?_)
  intro j
  simp only [Pi.smul_apply, smul_eq_mul, sp_apply, Rates.dil, ← Real.exp_add, neg_mul,
    mul_add, mul_neg, sub_eq_add_neg]

/-- Find a point with the same Eulerian angle by first
adjusting the radius so that gap is zero. -/
lemma project_late {t : Hy ℝ} {v : Hy (V 3)} {v₀} (ht : Near atBot t) (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (h₀.toA g₀ r₀ s₀ (sp v₀))) (projected h g s t (r.dil t * v)) := by
  obtain ⟨n,b,hb⟩ := wrap B.model.period.pos t
  let x : Hy (V 3) := r.dil t * v
  let q : Hy (V 3) := (s t).X x
  let w : Hy (V 3) := (alignedGap h s t x / r.dil t 0) • angle q
  let D : Hy ℝ := r.dil t 0
  let f : Hy (ℝ → V 3) := fun z => (s t).inv (q - z • w)
  have hs := B.tendsSlot hb
  have hx := B.shrink ht hv
  have hq : Near (𝓝 ((s₀ b).X 0)) q :=
    (hs.prodMk hx).map_nhds
      (Slot.cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  obtain ⟨w₀,hw⟩ : ∃ w₀, Near (𝓝 w₀) w :=
    ⟨_, (B.rawGap ht hb hv).smul (hq.map_nhds
      (contDiffAt_angle (k := 0) (B.pt_ne b)).continuousAt)⟩
  have hf : TendsCAt 1 uf (fun _ => f)
      (fun z => (s₀ b).inv ((s₀ b).X 0 - z • w₀)) 0 :=
    ((tendsCAt_const hs.tendsto).prodMk ((tendsCAt_const hq.tendsto).sub
      (contDiffAt_id.tendsCAt.smul (tendsCAt_const hw.tendsto)))).post
        (Slot.cd_inv contDiffAt_fst contDiffAt_snd (B.model.aligned.good b).ok)
  have hd : Near (𝓝 0) D := (B.dil ht).apply 0
  obtain ⟨m,hm,he⟩ := chord hf hd (.const 0)
  have he' : Ev (f D = x + D • m) := by
    filter_upwards [B.target, he] with i ⟨_,_,H⟩ he
    simp only [f, q, zero_smul, sub_zero, (H.aligned.good t).ok.inv_X] at he
    exact sub_eq_iff_eq_add'.mp he
  have hx' : Near (𝓝 0) (f D) := by
    simpa only [zero_smul, add_zero] using
      (hx.add (hd.smul hm)).congr (he'.mono fun e => e.symm)
  have hy' : Near (𝓝 (sp v₀)) (sp (r.dil (-t) * f D)) := by
    have ha := (B.dil_back (t := t) hv).add
      ((B.ratio ht).mul (hm.map_nhds continuous_sp.continuousAt))
    rw [zero_mul, add_zero] at ha
    refine ha.congr (he'.mono fun he => ?_)
    rw [he, mul_add, sp_add, mul_smul_comm, sp_smul, smul_mul_assoc]
    rfl
  have hc : Ev (alignedGap h s t (f D) = 0 ∧
      projected h g s t (f D) = projected h g s t x) := by
    filter_upwards [B.target] with i ⟨_,_,H⟩
    have heq : (s t).X (f D) = (h.phase t (angle q)).1 := by
      have hg : alignedGap h s t x = rad q - h.r t (angle q) :=
        h.radGraph.gap_tx t q
      rw [show _ = q - D • w from (H.aligned.good t).ok.X_inv _]
      dsimp only [w,D]
      rw [smul_smul, mul_div_cancel₀ _ (r.dil_pos _ _).ne', hg, sub_smul, rad_smul_angle,
        sub_sub_cancel, phase_fst, angle_angle]
    rw [alignedGap, projected, heq, H.valid.angle_phase, angle_angle]
    exact ⟨H.valid.gap_pt t (angle q), rfl⟩
  exact (B.graphProjected ht hx' hy' (hc.mono fun h => h.1)).congr (hc.mono fun h => h.2)

lemma dil_near {t : Hy ℝ} {b} (ht : Near (𝓝 b) t) :
    Near (𝓝 (r₀.dil b)) (r.dil t) :=
  near_pi.mpr fun i => (ht.mul (B.speed.apply i)).tendsto.rexp

lemma bound_test (t u : Hy ℝ) {C : Hy ℝ} (hC : Near atTop C)
    {x : Hy (V 3)} (hx : Near (𝓝 0) x) (hy : Ev (‖sp (r.dil (-u) * x)‖ ≤ 1)) :
    Ev ((alignedGap h s t x ≤ 0 → x 0 ≤ C * r.dil u 0) ∧
      (0 ≤ alignedGap h s t x → -(C * r.dil u 0) ≤ x 0)) := by
  by_cases hu : Near atBot u
  swap
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, Ev (d ≤ u) := by
      contrapose! hu
      exact tendsto_atBot.mpr fun d =>
        (ev_not.mpr (hu d)).mono fun h => (lt_of_not_ge h).le
    have hs := ((hx.apply 0).norm).ev_lt ((B.dil_near (.const d)).apply 0)
      (by simpa using r₀.dil_pos d 0)
    filter_upwards [B.target, hd, hs, near_atTop.mp hC 1] with i ⟨_,_,H⟩ hd hs hC
    have he : |x 0| ≤ C * r.dil u 0 :=
      hs.le.trans <| (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd
        (H.aligned.valid.speed_pos 0).le)).trans
          (le_mul_of_one_le_left (r.dil_pos _ _).le hC)
    exact ⟨fun _ => (abs_le.mp he).2, fun _ => (abs_le.mp he).1⟩
  obtain ⟨w,-,hw⟩ := (isCompact_closedBall (0 : V 2) 1).exists_near
    (x := sp (r.dil (-u) * x)) (hy.mono fun h => by simpa)
  obtain ⟨n,b,hb⟩ := wrap B.model.period.pos (-u+t)
  let δ : Hy ℝ := -u+t+n • P
  have hd : Near (𝓝 b) δ := hb
  have ht : Near atBot (u+δ) := hu.tendsto.atBot_add hd.tendsto
  have hy' : Near (𝓝 (sp (r₀.dil (-b)) * w)) (sp (r.dil (-(u+δ)) * x)) := by
    simp only [neg_add_rev, Rates.dil_add, mul_assoc]
    exact ((B.dil_near hd.neg).map_nhds continuous_sp.continuousAt).mul hw
  obtain ⟨_,b',hb'⟩ := wrap B.model.period.pos (u+δ)
  obtain ⟨z,m,hz,hm,he,-⟩ := B.zone ht hb' hx hy'
  obtain ⟨K,-,hk⟩ := (((B.dil_near hd).apply 0).mul hz).bounded
  filter_upwards [B.target, hm.ev_pos (B.model.slope_pos b'), he, hk, near_atTop.mp hC K]
    with i ⟨_,_,H⟩ hm he hk hc
  have hper : alignedGap h s (u+δ) = alignedGap h s t := by
    simp only [δ, ← add_assoc, add_neg_cancel, zero_add]
    exact H.aligned_per.zsmul n t
  have hbound : |r.dil (u+δ) 0 * z| ≤ C * r.dil u 0 := by
    rw [r.dil_add, Pi.mul_apply, mul_assoc, abs_mul, abs_of_pos (r.dil_pos _ _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hk.le.trans hc) (r.dil_pos _ _).le
  rw [← hper, he, sub_mul, sub_nonpos, sub_nonneg]
  exact ⟨fun h => (le_of_mul_le_mul_right h hm).trans (abs_le.mp hbound).2,
    fun h => (abs_le.mp hbound).1.trans (le_of_mul_le_mul_right h hm)⟩

lemma bound : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ Ev (h.FaceBound r s C δ) := by
  have ha (C : Hy ℝ) (hC : Near atTop C) : Ev (h.FaceBound r s C C⁻¹) :=
    ev_forall.mpr fun t => ev_forall.mpr fun x => ev_forall.mpr fun u =>
      ev_imp.mpr fun hx => ev_imp.mpr fun hy =>
        B.bound_test t u hC (squeeze_zero_norm' hx (hC.map tendsto_inv_atTop_zero)) hy
  obtain ⟨U,hU,he⟩ := exists_set_of_near (fun C => h.FaceBound r s C C⁻¹) ha
  obtain ⟨C,hC,hpos⟩ := ((eventually_mem_set.mpr hU).and (eventually_gt_atTop 0)).exists
  exact ⟨C,hpos,_,inv_pos.mpr hpos,he.mono fun h => h C hC⟩

lemma limit : ZoomLimit h g r s h₀ g₀ sink₀ r₀ s₀ where
  toY := B.tendsY
  toA := B.tendsA
  zFace := B.tendsZ
  gap := B.scaled
  bound := B.bound

end Scan

lemma zoom_result (H : h₀.Matched g₀ P src₀ sink₀ r₀ s₀) :
    h₀.ZoomFacts g₀ P src₀ sink₀ r₀ s₀ where
  ray := H.ray_iff
  angular := H.angular_eq
  sheet hx := (H.sheet_iff hx).mpr
  rad_toA y := (H.A_spec y).1
  toA_ne y := (H.A_spec y).2.1
  toA_toY hx hn := H.A_eq hx hn rfl
  toY_toA y := (H.A_spec y).2.2
  cd_toY := H.cdY
  cd_toA := contDiff_iff_contDiffAt.mpr fun y => (H.scan_fixed.tendsA y).contDiffAt
  cd_zFace := contDiff_iff_contDiffAt.mpr fun y => (H.scan_fixed.tendsZ y).contDiffAt
  toA_zero := H.A_zero
  zFace_zero := by rw [zFace,H.A_zero]; exact congrFun H.com_zero 0
  echo_toA n y := by simpa only [zsmul_eq_mul] using H.echo_A n y
  echo_zFace n y := by simpa only [zsmul_eq_mul] using H.echo_Z n y
  slope_pos := H.slope_pos
  slope_per := H.slope_per
  slope_cont := by
    refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_near.mpr fun t ht => ?_
    exact H.scan_fixed.tendsSlope (n := 0) (by simpa using ht)
  gap _ := tendsto_iff_near.mpr fun _ hv =>
    H.scan_fixed.scaled (hv.map tendsto_fst) (hv.map tendsto_snd)
  project _ := tendsto_iff_near.mpr fun _ hv =>
    H.scan_fixed.project_late (hv.map tendsto_fst) (hv.map tendsto_snd)
  bound := by simpa only [ev_const] using H.scan_fixed.bound

public lemma zoom_provider : ZoomGentleAPI where
  zoom := zoom_result
  zoomLimit H target inside base metric red sheet rates slots := by
    refine Scan.limit (P := _) (src₀ := _) ⟨H,target,sheet,rates,slots,?_,?_⟩
    · intro t x hx
      have hz := inside t x hx
      exact plotAt_dummy (metric _ hz) (base.regular _ hz) (base.eventually_regular _ hz) _
    · intro t
      refine plotAt_dummy (red t) (H.aligned.good t).reg (base.eventually_regular _ ?_) _
      rw [H.slot_point]
      exact inside t _ (H.source.rad t)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.Matched.zoom_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Matched
