module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Helix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI

/-!
# Free Jacobi fields

Proof of the reference component of wave lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
/-!
## Pencils of Jacobi fields

If the field has a trace-free leading term we have smooth defects;
the linearized defect equals the linearized equation with a power
of the defining function removed. A local real criterion, including
at the wall.
-/

section
open Filter Ultra WGeo Years
open scoped Real Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

namespace Quill
open ADS.Cal Collar FG WAction

section

variable {b h j : Rep} {x : V 4}

/-- Local background with smooth interior equation and unit wall normal. -/
structure Paper (b : Rep) (x : V 4) : Prop where
  metric : MetricSide b x
  unit : ∀ᶠ y in hood x, z y = 0 → UnitNormal b y
  order : OrderM 4 (N z b) x

/-- Conditions on the field; its leading term, but no equation. -/
structure Ink (b h : Rep) (x : V 4) : Prop where
  side : SymSide h x
  lead : LeadTF b h x

def nib (b h : Rep) (t : ℝ) : Rep := stripM 4 (N z (b + t • h))

section
variable [Collar.Theory]

lemma interior (hb : MetricSide b x) (hx : 0 < z x) :
    Ext.EE.Spot.IsMetricAt b x := by
  have e := hb.interior
  rw [side_of_pos hx] at e
  exact hood_self e

lemma solves_iff [WAction.Theory] (hb : MetricSide b x) (hx : 0 < z x) (r : Rep) :
    Yard.Solves b r x ↔ N z b x = z x ^ 4 • r x := by
  have hf := WAction.Theory.interior (Fintype.card_fin _) (nice_z x)
    (interior hb hx) hx.ne'
  rw [hf.phys_N, Ext.EE.Spot.ricci_real hf.phys_metric.nice hf.phys_metric.det_ne,
    show z x ^ 4 = z x ^ 2 * z x ^ 2 from pow_add _ 2 2,
    mul_smul, smul_right_inj (pow_ne_zero _ hx.ne')]
  rfl

lemma order_of_cont {r : Rep} (hr : ∀ᶠ y in hood x, z y = 0 → ContinuousAt r y)
    (hh : niceM h x) (n : ℕ) (he : h =ᶠ[side x] fun y => z y ^ n • r y) :
    OrderM n h x := by
  induction n generalizing h with
  | zero => exact .of_nice hh
  | succ n ih =>
    have h1 : OrderM 1 h x := by
      apply orderM_one hh
      filter_upwards [hh.eventually, side_side he, hr] with y hh he hr hy
      have c : ContinuousAt (fun y => z y ^ (n+1) • r y) y :=
        ((nice_real.mp (nice_z y)).continuousAt.pow _).smul (hr hy)
      have e := tendsto_nhds_unique_of_frequently_eq (niceM_real.mp hh).continuousAt c
        (side_frequently hy.ge he)
      simpa [hy] using e
    have hm := ih h1.strip (by
      filter_upwards [he, side_pos] with y he hy
      rw [stripM_of_ne hy.ne', he, pow_one, pow_succ', mul_smul, inv_smul_smul₀ hy.ne'])
    rw [Nat.add_comm]
    exact (hm.mul_powZ 1).congr h1.eqn.symm

lemma order_of_solves [WAction.Theory] {r : Rep} (hb : MetricSide b x)
    (hr : ∀ᶠ y in hood x, z y = 0 → ContinuousAt r y) (hs : ∀ᶠ y in side x, Yard.Solves b r y) :
    OrderM 4 (N z b) x := by
  apply order_of_cont hr (nice_N (nice_z _) hb.nice hb.det_ne)
  filter_upwards [hs, hb.eventually.filter_mono side_le, side_pos] with y hs hb hy
  exact (solves_iff hb hy r).mp hs

end

lemma Paper.eventually (hb : Paper b x) : ∀ᶠ y in hood x, Paper b y := by
  filter_upwards [hb.metric.eventually, eventually_eventually_nhds.mpr hb.unit, hb.order.eventually]
    with y h u o
  exact ⟨h, u, o⟩

lemma Ink.eventually (hh : Ink b h x) : ∀ᶠ y in hood x, Ink b h y := by
  filter_upwards [hh.side.eventually, hh.lead.order.eventually,
    eventually_eventually_nhds.mpr hh.lead.lead] with y h o l
  exact ⟨h, o, l⟩

lemma side_add (hh : SymSide h x) (hj : SymSide j x) : SymSide (h+j) x :=
  ⟨hh.nice.add hj.nice, (hh.symm.and hj.symm).mono fun _ s => s.1.add s.2⟩

variable [Collar.Theory]

lemma Ink.smul (hh : Ink b h x) {a : V 4 → ℝ} (ha : nice a x) :
    Ink b (fun y => a y • h y) x := by
  refine ⟨⟨hh.side.nice.smul ha, hh.side.symm.mono fun _ s => s.smul _⟩,
    hh.lead.order.smul_base ha, ?_⟩
  filter_upwards [hh.lead.order.eventually, hh.lead.lead, ha.eventually] with y h l a hy
  rw [stripM_factor (h.strip.smul a) _, Matrix.smul_mulVec, Ext.EE.pair_smul,
    (l hy).1, (l hy).2]
  · simp
  · exact h.eqn.mono fun _ e => by dsimp only; rw [e, smul_comm]

lemma Ink.scale (hh : Ink b h x) (a : ℝ) : Ink b (a • h) x := hh.smul (nice_const a)

lemma Ink.add (hh : Ink b h x) (hj : Ink b j x) : Ink b (h + j) x := by
  refine ⟨side_add hh.side hj.side, hh.lead.order.add hj.lead.order, ?_⟩
  filter_upwards [hh.lead.order.eventually, hj.lead.order.eventually, hh.lead.lead, hj.lead.lead]
    with y h j l m hy
  rw [stripM_factor (h.strip.add j.strip) _, Matrix.add_mulVec, Ext.EE.pair_add]
  · simp [(l hy), (m hy)]
  · exact (h.eqn.and j.eqn).mono fun _ e => by simp [e, smul_add]

omit [Collar.Theory] in
lemma strip_congrM (hh : niceM h x) (e : h =ᶠ[hood x] j) (n : ℕ) :
    stripM n h x = stripM n j x := by
  ext r s
  exact strip_congr (hh r s) (e.mono fun _ he => congrArg (fun a => a r s) he) n

variable (hb : Paper b x) (hh : Ink b h x)

omit [Collar.Theory] in
lemma stylo_vel : WAction.vel (fun t => b + t • h) 0 = h := by
  funext y
  change dotM (fun t : ℝ => b y + t • h y) 0 = _
  rw [dotM_real (f := fun t : ℝ => b y + t • h y) (niceAtM_real.mpr (.of_contDiff
    (contDiff_const.add (contDiff_id.smul contDiff_const))))]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (h y)).const_add (b y)).deriv

include hb hh

omit [Collar.Theory] in
lemma stylo : niceJointM (fun t => b + t • h) 0 x := by
  apply niceJointM_real.mpr
  have snd : SmoothNear Prod.snd ((0 : ℝ), x) := .of_contDiff contDiff_snd
  filter_upwards [(niceM_real.mp hb.metric.nice).comp snd, (niceM_real.mp hh.side.nice).comp snd]
    with q h j
  exact h.add (contDiffAt_fst.smul j)

lemma stylo_N : niceJointM (fun t => N z (b + t • h)) 0 x :=
  niceJoint_T .ric (nice_z x) (niceJoint.const 0) (stylo hb hh) (by simpa using hb.metric.det_ne)

lemma stylo_metric : ∀ᶠ q in hoodJoint 0 x, MetricSide (b + q.1 • h) q.2 := by
  have hd : Continuous (fun m : Mat 4 4 => m.det) := continuous_id.matrix_det
  have d := hd.continuousAt.comp (niceJointM_real.mp (stylo hb hh)).continuousAt
  have de := d.eventually_ne (show _ ≠ 0 by simpa [Function.uncurry, Function.comp] using hb.metric.det_ne)
  rw [← hoodJoint_real] at de
  filter_upwards [hoodJoint_snd.eventually hb.eventually, hoodJoint_snd.eventually hh.eventually, de]
    with q h j det
  exact ⟨side_add h.metric.toSymSide (j.scale q.1).side, det⟩

variable [FG.Theory]

lemma stylo_nib : niceJointM (nib b h) 0 x := by
  apply niceJoint_stripM (stylo_N hb hh)
  filter_upwards [hoodJoint_snd.eventually hb.eventually, hoodJoint_snd.eventually hh.eventually]
    with q b' h' hz
  have p := h'.scale q.1
  have m : OrderM 4 (N z (b + q.1 • h) - N z b) q.2 :=
    (FG.Theory.lead_order hz b'.metric b'.unit p.side p.lead .ric (nice_const 0)).2
  have e : OrderM 4 (N z (b + q.1 • h)) q.2 := by
    simpa [sub_add_cancel] using m.add b'.order
  exact (show OrderM _ _ (put (q.2 0) (tail q.2)) by rwa [put_tail]).vanish (z_eq_zero.mp hz)

theorem writes [WAction.Theory] : Writes b h (nib b h) x := by
  refine ⟨(niceM_real.mp hb.metric.nice).contDiffAt, niceM_real.mp hh.side.nice,
    (niceJointM_real.mp (stylo_nib hb hh)).contDiffAt,
    fun hz => hh.lead.order.eq_zero hz (by decide), ?_, ?_⟩
  · filter_upwards [hb.eventually, hh.eventually] with y b h hy
    exact ⟨b.metric.isSymm hy, h.side.isSymm hy⟩
  · rw [← hoodJoint_real]
    filter_upwards [stylo_metric hb hh] with q h hq
    rw [solves_iff h hq, nib, stripM_of_ne (show 0 < z q.2 from hq).ne',
      smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (show 0 < z q.2 from hq).ne'), one_smul]

theorem delta_nib : delta (nib b h) x = stripM 4 (dN z b h) x := by
  rw [delta, ← dotM_real (stylo_nib hb hh).time]
  unfold nib
  rw [dotM_stripM (stylo_N hb hh)]
  apply strip_congrM (stylo_N hb hh).diffTime.space
  filter_upwards [hb.eventually, hh.eventually] with y b h
  simpa only [stylo_vel, zero_smul, add_zero] using dotM_N z (stylo b h)
    (by simpa using b.metric.det_ne)

end

/-! ### Conformal changes of variables -/

structure Fold (f : V 4 → V 4) (r : V 4 → ℝ) (x : V 4) : Prop where
  smooth : niceV f x
  det : (Jac f x).det ≠ 0
  gauge : nice r x
  pos : 0 < r x
  eqn : ∀ᶠ y in hood x, z y = r y * z (f y)

variable {f : V 4 → V 4} {r : V 4 → ℝ} {x : V 4} {b h : Rep}

local notation "wrap" => WAction.pull

namespace Fold

lemma eventually (F : Fold f r x) : ∀ᶠ y in hood x, Fold f r y := by
  filter_upwards [F.smooth.eventually, F.gauge.eventually, eventually_eventually_nhds.mpr F.eqn,
    (nice_real.mp F.gauge).continuousAt.eventually (lt_mem_nhds F.pos),
    F.smooth.jac.det.eventually_ne F.det] with y sm g e p d
  exact ⟨sm, d, g, p, e⟩

lemma positive (F : Fold f r x) (hx : 0 < z x) : 0 < z (f x) := by
  rwa [hood_self F.eqn, mul_pos_iff_of_pos_left F.pos] at hx

lemma nonneg (F : Fold f r x) (hx : 0 ≤ z x) : 0 ≤ z (f x) := by
  rwa [hood_self F.eqn, mul_nonneg_iff_of_pos_left F.pos] at hx

lemma tendsto (F : Fold f r x) : Tendsto f (hood x) (hood (f x)) :=
  (niceV_real.mp F.smooth).continuousAt

lemma sym (F : Fold f r x) (hh : SymSide h (f x)) : SymSide (wrap f r h) x := by
  refine ⟨nice_pull F.smooth F.gauge hh.nice, eventually_side.mpr ?_⟩
  filter_upwards [F.eventually, F.tendsto.eventually (eventually_side.mp hh.symm)]
    with y F h hy
  exact pull_symm (h (F.positive hy))

lemma metric (F : Fold f r x) (hb : MetricSide b (f x)) : MetricSide (wrap f r b) x := by
  refine ⟨F.sym hb.toSymSide, ?_⟩
  rw [det_pull, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ F.pos.ne') F.det)) hb.det_ne

lemma ink [FG.Theory] (F : Fold f r x)
    (hb : MetricSide b (f x)) (hh : Ink b h (f x)) :
    Ink (wrap f r b) (wrap f r h) x :=
  ⟨F.sym hh.side,
    FG.Theory.lead_pull F.smooth F.det F.gauge F.pos.ne' F.eqn hb hh.lead⟩

variable [Collar.Theory] [WAction.Theory]

lemma vac (F : Fold f r x) (hx : 0 ≤ z x)
    (hb : MetricSide b (f x)) (hh : SymSide h (f x)) :
    dN z (wrap f r b) (wrap f r h) x = wrap f r (dN z b h) x := by
  have B := F.metric hb
  refine side_eqM
    (nice_dN (nice_z _) B.nice B.det_ne (F.sym hh).nice)
    (nice_pull F.smooth F.gauge (nice_dN (nice_z _) hb.nice hb.det_ne hh.nice)) hx
    (eventually_side.mpr ?_)
  filter_upwards [F.eventually, F.tendsto.eventually hb.eventually,
    F.tendsto.eventually (eventually_side.mp hh.interior)] with y F b h hy
  have hp := F.positive hy
  exact (WAction.Theory.covariant (Fintype.card_fin _) F.smooth F.det F.gauge F.pos.ne'
    (nice_z _) hp.ne' F.eqn (interior b hp) 0 0 0 (by simp)).dT_pull .ric (h hp)

end Fold

lemma Ink.rebase {b' : Rep} (hh : Ink b h x)
    (he : ∀ᶠ y in hood x, z y = 0 → b' y = b y) : Ink b' h x := by
  refine ⟨hh.side, hh.lead.order, ?_⟩
  filter_upwards [hh.lead.lead, he] with y e h hy
  rw [sharpZ, h hy]
  exact e hy

lemma pull_apply (hf : niceV f x) :
    wrap f r h x = r x ^ 2 • SmoothBranching.pull (h (f x)) (jacmat f x) := by
  rw [← Ext.EE.Spot.Jac_real hf]
  rfl

/-! ### Time reversal -/

open Canvas (rev timeFlip)

lemma z_timeFlip : z (timeFlip x) = z x := by
  change defZ _ = defZ _
  simp [defZ]

lemma nice_timeFlip : niceV timeFlip x :=
  fun i => nice_sum (s := Finset.univ) fun j => (nice_const (eta 4 i j)).mul (nice_proj j)

lemma jac_timeFlip : Jac timeFlip x = eta 4 := by
  ext i j
  simp [timeFlip, Jac, Matrix.mulVec, dotProduct,
    D_sum (fun k => (nice_const _).mul (nice_proj k)),
    D_mul (nice_const _) (nice_proj _), D_proj, D_const]

lemma fold_rev : Fold timeFlip (fun _ => 1) x := by
  refine ⟨nice_timeFlip, ?_, nice_const _, zero_lt_one, .of_forall (by simp [z_timeFlip])⟩
  rw [jac_timeFlip, eta, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => by split <;> simp

lemma pull_rev : wrap timeFlip (fun _ => 1) h = rev h := by
  funext y
  rw [pull_apply nice_timeFlip, ← Ext.EE.Spot.Jac_real nice_timeFlip, jac_timeFlip, one_pow, one_smul]
  rfl

lemma rev_bg : rev bg = bg := by
  funext y
  simp only [rev, bg, Canvas.sp_timeFlip, SmoothBranching.pull, eta, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp
  split <;> simp

lemma base_eq : base ℝ = bg := rfl

variable [Collar.Theory]

lemma bg_metric : MetricSide bg x := by
  rw [← base_eq]
  exact side_base

omit [Collar.Theory] in
lemma bg_radial : Radial bg x := by
  rw [← base_eq]
  exact radial_base

variable [FG.Theory]

lemma Ink.rev (hh : Ink bg h (timeFlip x)) : Ink bg (rev h) x := by
  simpa only [pull_rev, rev_bg] using fold_rev.ink bg_metric hh

lemma bg_paper [SmoothBranching.ADS.Cal.Circle ℝ] [CircleLaw ℝ] : Paper bg x := by
  refine ⟨bg_metric, .of_forall fun _ hz => bg_radial.unitNormal hz bg_metric.det_ne, ?_⟩
  rw [← base_eq, show N z (base (F := ℝ) ℝ) = 0 from funext FG.Theory.N_base]
  exact fun _ _ => Order.zero ..

end Quill

end

/-!
## The free fields
-/

open Filter Ultra WGeo Years
open scoped Real Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

open RSec Ward

/-! ### Time shift and inversion criterion -/

private lemma atf_neg (n : V 3) (A : CM 3) : atf n (-A) = -atf n A := by
  simp only [atf, Matrix.transpose_neg, ← neg_add, smul_neg, mul_neg, neg_mul,
    Matrix.trace_neg, neg_div, neg_smul]
  abel

private lemma atf_neg_left (n : V 3) (A : CM 3) : atf (-n) A = atf n A := by
  simp [atf, ATF.tang]

private lemma equator_neg (n : S2) : S3.equator (-n) = -S3.equator n := by
  apply Subtype.ext
  change packQ (-n.1) 0 = -packQ n.1 0
  funext i
  fin_cases i <;> simp [packQ]

theorem stepI_of_stepT [TT.Theory] {a b : GravPair}
    (ha : a.State) (hb : b.State) (h : StepT π a (-b)) : StepI a b := by
  intro t v
  have f : (-b).field = -b.field := by simpa using TT.Theory.field_smul (-1) hb
  have p := TT.Theory.projective (TT.Theory.free_field ha) (t, S3.equator (-v))
  simp only [ESU.shift, ESU.opposite] at p
  rw [equator_neg v, show - -S3.equator v = S3.equator v from Subtype.ext (neg_neg _),
    ← equator_neg v] at p
  have s : a.wall (t+π,v) = (-b).wall (t,v) := congrFun h (t,v)
  simp only [GravPair.wall, TT.trace, f, p, Pi.neg_apply, atf_neg, smul_neg, neg_inj] at s
  simp only [GravPair.wall, TT.trace]
  rw [show (-v).1 = -v.1 from rfl, atf_neg_left v.1]
  exact s

open ADS.Tree (cis)

section
variable [TT.Theory] [SchAPI] [OscAPI]

lemma Tune.stepI_data [Request] [Design] [Moment] (v : Tune) :
    StepI (data v) (data (inv v)) := by
  apply stepI_of_stepT (data_state _) (data_state _)
  simpa only [advance_pi, map_neg] using stepT_data π v

lemma Tone.stepT_data (i : Tone) (s : ℝ) :
    StepT s i.data (cis (i.freq * s) • i.data) := by
  rw [stepT_iff i.state_data (i.state_data.smul _)]
  intro j
  rw [chord_smul, j.chord_data]
  split
  · subst j; rfl
  · rw [mul_zero, mul_zero]

lemma Tone.stepI_data (i : Tone) : StepI i.data ((i.parity : ℂ) • i.data) := by
  apply stepI_of_stepT i.state_data (i.state_data.smul _)
  simpa only [i.cis_pi, neg_smul] using i.stepT_data π

end

/-! ### Pulling complexified perturbations -/

section
variable (a b : CM 4) (f g : Pert) (m n : Mat 4 4) (c : ℂ)

lemma pullBoth_add : pullBoth (a+b) m = pullBoth a m + pullBoth b m := by
  simp [pullBoth, mul_add, add_mul]

lemma pullBoth_smul : pullBoth (c • a) m = c • pullBoth a m := by
  simp [pullBoth]

lemma pullBoth_pullBoth : pullBoth (pullBoth a m) n = pullBoth a (m*n) := by
  have e : (m*n).map Complex.ofReal = m.map Complex.ofReal * n.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  simp [pullBoth, e, ← mul_assoc]

lemma re_pullBoth : (pullBoth a m).map Complex.re = SmoothBranching.pull (a.map Complex.re) m := by
  ext i j
  simp [pullBoth, SmoothBranching.pull, Matrix.mul_apply, Complex.re_sum]

lemma conj_pullBoth : conjugateM (pullBoth a m) = pullBoth (conjugateM a) m := by
  ext i j
  simp [pullBoth, conjugateM, Matrix.mul_apply]

lemma star_eq_conj (ha : a.IsSymm) : star a = conjugateM a := by
  ext i j
  rw [Matrix.star_apply, ha.apply i j]
  rfl

lemma revTime_add : revTime (f+g) = revTime f + revTime g :=
  funext fun _ => pullBoth_add ..

lemma revTime_smul : revTime (c • f) = c • revTime f :=
  funext fun _ => pullBoth_smul ..

lemma hue_revTime : castHue c (revTime f) = Canvas.rev (castHue c f) := by
  funext x
  rw [castHue, revTime, ← pullBoth_smul, re_pullBoth]
  rfl

end

open Canvas (timeFlip)

lemma flip_eq (x) : Yard.flip x = (-eta 4) *ᵥ x := by
  rw [Matrix.neg_mulVec]
  change Yard.flip x = -timeFlip x
  rw [← tx_sp (timeFlip _), Canvas.timeFlip_coord, Canvas.sp_timeFlip, ← tx_neg, neg_neg]
  rfl

lemma border_iso : Collar.border (-1) = -eta 4 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.border, Collar.block, eta, Matrix.diagonal_apply, Matrix.one_apply,
      Collar.put_succ, Ne.symm (Fin.succ_ne_zero _)]

lemma invert_apply (f : Pert) (x) : invert f x = pullBoth (f (Yard.flip x)) (-eta 4) := by
  unfold invert rotate
  rw [border_iso, flip_eq]
  rfl

lemma invert_revTime (f : Pert) : invert (revTime f) = revTime (invert f) := by
  funext x
  rw [invert_apply, revTime, revTime, invert_apply, flip_eq, flip_eq, pullBoth_pullBoth,
    pullBoth_pullBoth, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, neg_mul, mul_neg]

lemma shift_revTime (f : Pert) (x) (t) :
    revTime f (x + tx t 0) = revTime (shiftT (-t) f) x := by
  have e : timeFlip (x + tx t 0) = tx (timeFlip x 0 + -t) (sp (timeFlip x)) := by
    change eta 4 *ᵥ _ = _
    rw [Matrix.mulVec_add]
    change timeFlip x + timeFlip _ = _
    rw [Canvas.timeFlip_tx, ← tx_sp (timeFlip x), tx_zero, sp_tx, ← tx_add, add_zero]
  change pullBoth (f (timeFlip _)) _ = _
  rw [e]
  rfl

def pulled (m : Mat 4 4) : CM 4 →L[ℂ] CM 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => pullBoth a m
      map_add' := fun _ _ => pullBoth_add ..
      map_smul' := fun _ _ => pullBoth_smul .. }

lemma smooth_revTime {f : Pert} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (revTime f) := by
  have ht : ContDiff ℝ ∞ timeFlip := contDiff_iff_contDiffAt.mpr fun _ =>
    (SmoothBranching.ADS.Cal.niceV_real.mp Quill.nice_timeFlip).contDiffAt
  exact ((pulled (eta 4)).restrictScalars ℝ).contDiff.comp (hf.comp ht)

/-! ### Real wave to represent complex phases -/

def bleached (a : GravPair) : GravOsc :=
  ((2 : ℂ)⁻¹ • (a + a.flip)).1

lemma apo_bleached (a : GravPair) : apo (bleached a) = (2 : ℂ)⁻¹ • (a + a.flip) := by
  refine Prod.ext rfl ?_
  simp [apo, bleached, GravPair.flip, add_comm]

lemma state_bleached {a : GravPair} (ha : a.State) : Grav.State (bleached a) :=
  (((ha.add ha.flip).smul _)).pos

lemma ash (a : CM 4) :
    ((2 : ℂ)⁻¹ • (a + conjugateM a)).map Complex.re = a.map Complex.re := by
  ext
  simp [conjugateM]
  ring

section
variable [SecMetric] [SecNorm] [MetricTheory]

open Ward.MetricTheory

lemma med1_flip {a : GravPair} (ha : a.State) (x) :
    med1 a.flip x = conjugateM (med1 a x) := by
  rw [flip1 ha]
  exact star_eq_conj _ ((exact1 ha).symm x)

lemma rl1_bleached {a : GravPair} (ha : a.State) :
    rl1 (bleached a) = ReT (med1 a) := by
  rw [rl1, apo_bleached, smul1 _ (ha.add ha.flip), add1 ha ha.flip]
  funext x
  rw [ReT, Pi.smul_apply, Pi.add_apply, med1_flip ha]
  exact ash _

lemma hue_med1 {a : GravPair} (ha : a.State) (c : ℂ) :
    castHue c (med1 a) = rl1 (bleached (c • a)) := by
  rw [rl1_bleached (ha.smul c), smul1 _ ha]
  rfl

lemma xray_eq_revTime [Request] [Design] [Moment] [OscAPI] (v : Tune) :
    xray v = revTime (med1 (Tune.data v)) := by
  induction v using Tune.induction with
  | zero =>
    have z : med1 0 = 0 := by simpa using smul1 0 GravPair.State.zero
    rw [xray, map_zero, map_zero, z]
    simpa using (revTime_smul 0 0).symm
  | one i =>
    rw [xray_one, Tune.data_one]
    rfl
  | add u v hu hv =>
    rw [map_add, add1 (Tune.data_state _) (Tune.data_state _), revTime_add, ← hu, ← hv]
    exact map_add (Tune.sumMap _) ..
  | smul c u hu =>
    rw [map_smul, smul1 _ (Tune.data_state _), revTime_smul, ← hu]
    exact map_smul (Tune.sumMap _) ..

end

/-! ### Free columns -/

open Quill
open ADS.Cal Collar FG WAction

lemma tube_of_z {x} (hx : 0 ≤ defZ x) : x ∈ tube := by
  rw [defZ, sub_nonneg, sph.factor, le_div_iff₀ (sph.one_add_dot_pos _)] at hx
  change sp x ⬝ᵥ sp x ≤ 1
  linarith only [hx]

variable [Collar.Theory]

lemma real_ink {h} (hh : RealExact h) (x : V 4) : Ink bg h x := by
  have s : niceM h x := niceM_real.mpr (.of_contDiff hh.smooth)
  refine ⟨⟨s, .of_forall hh.symm⟩, ?_⟩
  by_cases hz : z x = 0
  · rw [← put_tail x] at s ⊢
    exact Here.leadTF
      (Here.of_forall fun t w hw => hh.quiet (t,⟨w,hw⟩))
      (Here.of_forall fun t w hw => hh.tf (t,⟨w,hw⟩)) bg_metric
      (Here.of_forall fun _ _ _ => bg_radial) s
  · exact ⟨.of_ne hz s _, ((nice_z x).eventually_ne hz).mono fun _ h e => (h e).elim⟩

variable [FG.Theory] [WAction.Theory]

omit [FG.Theory] [WAction.Theory] in
lemma strip_zero {h : Rep} {x} (hh : niceM h x)
    (hx : 0 ≤ z x) (hv : ∀ᶠ y in side x, h y = 0) (n) : stripM n h x = 0 := by
  have s : niceM (0 : Rep) x := fun _ _ => nice_const 0
  rw [stripM_side hh s hx hv n]
  exact stripM_factor s (.of_forall fun _ => (smul_zero _).symm)

lemma rev_vacuum {h} (hh : RealExact h)
    (hv : ∀ x, 0 ≤ z x → dN z bg h x = 0) {x} (hx : 0 ≤ z x) :
    Writes bg (Canvas.rev h) (nib bg (Canvas.rev h)) x ∧
    delta (nib bg (Canvas.rev h)) x = 0 := by
  have H : Ink bg (Canvas.rev h) x := (real_ink hh _).rev
  refine ⟨writes bg_paper H, ?_⟩
  rw [delta_nib bg_paper H]
  refine strip_zero (nice_dN (nice_z _) bg_metric.nice bg_metric.det_ne H.side.nice) hx ?_ 4
  filter_upwards [side_pos] with y hy
  have e := fold_rev.vac hy.le bg_metric (real_ink hh _).side
  rw [pull_rev, rev_bg, pull_rev, pull_rev] at e
  rw [e, Canvas.rev, hv _ (fold_rev.nonneg hy.le)]
  simp [SmoothBranching.pull]

variable [SecMetric] [SecNorm] [MetricTheory]

lemma freeColumn_med1 {a : GravPair} (ha : a.State) : FreeColumn (revTime (med1 a)) := by
  intro c
  rw [hue_revTime, hue_med1 ha]
  have R := MetricTheory.real_cubic (state_bleached (ha.smul c))
  exact ⟨_, fun _ hx => rev_vacuum R.exact1 (fun _ hy => R.vac1 _ (tube_of_z hy)) hx⟩

open Ward.MetricTheory

theorem referencesProof [OscAPI] [SchAPI] [TT.Theory] : References where
  smooth i _ _ := .of_forall fun _ =>
    (smooth_revTime (exact1 i.state_data).smooth).contDiffAt
  free i := freeColumn_med1 i.state_data
  shift i x _ t := by
    have hi := i.state_data
    rw [Tone.light, shift_revTime, time1 hi (hi.smul _) (i.stepT_data _),
      smul1 _ hi, revTime_smul, Pi.smul_apply]
    simp [modulation, Tree.cis, mul_assoc]
  conj i x _ := by
    rw [Tone.light, Tone.light, Tone.data_flip, revTime, revTime, conj_pullBoth,
      med1_flip i.state_data]
  inv i x _ := by
    have hi := i.state_data
    rw [← invert_apply, Tone.light, invert_revTime, invert1 hi (hi.smul _) i.stepI_data,
      smul1 _ hi, revTime_smul, Pi.smul_apply]
    exact IsScalarTower.algebraMap_smul ℂ i.parity (revTime (med1 i.data) x)
  free_sum v := by
    rw [xray_eq_revTime]
    exact freeColumn_med1 (Tune.data_state v)
  med _ _ _ := by rw [xray_eq_revTime]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.referencesProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
