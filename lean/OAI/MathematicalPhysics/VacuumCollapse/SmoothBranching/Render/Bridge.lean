module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ.DZStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.BridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CutHelpers

/-!
# Density bridge

We pass from physical density to joint density, at a baseline with
adapted gauge block. Fix a twist.

* Approximate the second force target by a cap divergence. For this
  we regularize into strict interior support and use density for
  compact tests, periodizing those as in the station argument.
* Solve the station gauge equation: invert DZ to build a conserved
  target from the first force target and cap field.
* Apply physical density to this conserved field; an adjustment
  in the cap field handles part of the discrepancy. Linearized
  Bianchi ensures that the divergence equation is approximated despite
  this adjustment and the change of metric.
* Regularize the controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set Filter Metric Ultra EAlg EAlg.Weak
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open scoped ModuleShortcut SystemCache

local notation "I" => Fin 2

namespace Cap

open DZ

variable {p m : ℕ} {z : Circle} {α : ℝ} {g : Tensor}

/-! ## Cap density -/

theorem cone_sub : openCone α ⊆ X :=
  fun _ hx => (mem_openCone.mp hx).1

theorem cone_convex (ha : 0 ≤ α) : Convex ℝ (openCone α) := by
  intro x hx y hy a b ha' hb h
  refine lt_of_lt_of_le ?_ (margin_add ha _ _)
  rw [margin_smul ha', margin_smul hb]
  exact convex_Ioi (𝕜 := ℝ) 0 hx hy ha' hb h

theorem cone_witness [Coord.KillingAPI] (ha : 0 ≤ α)
    (hw : Witness α g) (hg : Healthy 2 X g) :
    Coord.NoKilling (fun x => mat (g x)) (openCone α) := by
  obtain ⟨z, r, hr, hb, h⟩ := hw
  refine h.larger isOpen_ball ⟨z, mem_ball_self hr⟩ isOpen_openCone
    (cone_convex ha).isPreconnected ?_
    (fun _ hx => mem_openCone.mpr (hb _ (ball_subset_closedBall hx)))
  exact fun x hx => ⟨mat.contDiff.comp_contDiffAt x (hg.1 x (cone_sub hx)),
    .of_forall fun _ => isSymm_mat _, hg.2 x (cone_sub hx)⟩

private theorem approx_send [Coord.KillingAPI] (ha : 0 ≤ α) (hw : Witness α g)
    (hp : 0 < p) (hl : Loops p g) (hg : Healthy ↑(3*m+16) X g)
    (z : Circle) (j : I) {v : VField} (hv : Test m (openCone α) v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s, Twists p z s ∧ (∀ i, IsCd ∞ (s i)) ∧ (∀ i, Cap α (s i)) ∧
      ∀ i, cdGauge m (divert g (s i) - send p z 3 j v i) ε := by
  let q : Gauge VField := (Gauge.pi fun _ => cdGauge m).pull (send p z 3 j)
  have hq : q.Valid :=
    (Gauge.pi_valid (fun _ => cdGauge_valid _)).pull (map_add _) (map_smul _)
  have hg' : Healthy ↑(3*m+16) (openCone α) g :=
    ⟨fun _ hx => hg.1 _ (cone_sub hx), fun _ hx => hg.2 _ (cone_sub hx)⟩
  obtain ⟨u, hu, e, -⟩ := density isOpen_openCone hg'
    (cone_witness ha hw (hg.lower_nat (show 2 ≤ _ by omega))) hq
    (by
      intro _ _ ht
      obtain ⟨_, hr, h⟩ := send_bound (packet_mono cone_sub ht) hp z 3
      exact ⟨_, fun i => ⟨hr, h i j⟩⟩)
    hv 0 (by simp) he
  have hx := hu.mono cone_sub
  refine ⟨_, send_twist hp hx 2 j,
    isCd_twistSum hp z (enter_ann hx 2 j) (fun i => test_cd (enter_test hx 2 j i)), ?_, ?_⟩
  · refine cap_twistSum (u := enter 2 j u) (fun i => ?_) p z
    intro x h
    have ez := hu.inside.off_eq (x := x) (not_lt_of_ge (margin_neg_iff.mpr h).le)
    rw [enter_eq]
    split
    · rw [wrap_apply, ez, smul_zero]
    · rfl
  · have eq : dOp (conn g) u = D g u :=
      funext fun x => dOp_eq (hu.cd.differentiable (by decide) x)
    intro i
    rw [sendD hp hl (hx.finite 1), eq, ← Pi.sub_apply, ← map_sub]
    exact e.2 i

/-- The cap approximation step; formulated separately to allow variants of cap. -/
def DivDensity (m p : ℕ) (α : ℝ) (g : Tensor) : Prop :=
  ∀ (z : Circle) (f : I → VField), Twists p z f →
    (∀ i, IsCd m (f i)) → (∀ i, Cap α (f i)) →
    ∀ ε > (0 : ℝ), ∃ s, Twists p z s ∧ (∀ i, IsCd ∞ (s i)) ∧ (∀ i, Cap α (s i)) ∧
      ∀ i, cdGauge m (divert g (s i) - f i) ε

theorem divDensity [Coord.KillingAPI] (ha : α ∈ Ioo 0 1) (hw : Witness α g)
    (hp : 0 < p) (hl : Loops p g) (hg : Healthy ↑(3*m+16) X g) :
    DivDensity m p α g := by
  intro z f ht cf hf ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨u, cu, hu, hs, h⟩ := approx_from_tile ha hp cf ht hf he'
  let v i := unwrap 3 (u i)
  have tu (i) : Test ∞ X (u i) := ⟨cu i, inside_iff.mpr (hu i)⟩
  have tv (i) : Test m (openCone α) (v i) := by
    have hi : Inside (openCone α) (u i) := ⟨(tu i).inside.1, hs i⟩
    refine ⟨(unwrap_test 3 ((tu i).finite m)).cd, hi.post ?_⟩
    intro x e
    rw [show v i = unwrap 3 (u i) from rfl, unwrap, e, smul_zero]
  choose s tw cs cap err using fun i => approx_send ha.1.le hw hp hl hg z i (tv i) he'
  refine ⟨_, (tw 0).add (tw 1), fun i => (cs 0 i).add (cs 1 i),
    fun i => (cap 0 i).add (cap 1 i), fun i => ?_⟩
  have w (i) : wrap 3 (v i) = u i := rewrap 3 (test_cd (tu i)).at_zero
  have vadd : enter 3 0 (v 0) + enter 3 1 (v 1) = u := by
    funext j
    rw [Pi.add_apply, enter_eq, enter_eq, w, w]
    fin_cases j <;> simp
  have eadd : send p z 3 0 (v 0) i + send p z 3 1 (v 1) i = twistSum p z u i := by
    rw [← vadd, map_add]
    rfl
  have q := cdGauge_valid (n := 4) (E := V 4) m
  have e := q.add (q.add (err 0 i) (err 1 i)) (h i)
  rw [sub_add_sub_comm, eadd, sub_add_sub_cancel] at e
  rw [Pi.add_apply, (divert_linear g).add ((cs 0 i).of_le (by decide)) ((cs 1 i).of_le (by decide))]
  exact q.mono e (by linarith)

end Cap

open Cap Cap.DZ

namespace Baseline

variable {c : Mode} {p : ℕ} {d : Data} (h : Baseline c p d)
include h

local notation "bottom" => (200 + baseLevel : ℕ)
local notation "mid" => (600 + baseLevel : ℕ)
local notation "top" => (1000000 + baseLevel : ℕ)
local notation "high" => (4 * baseLevel : ℕ)

-- Close level comparisons without exposing the large numeral elsewhere.

local macro "levels" : tactic => `(tactic| (rw [baseLevel_eq]; decide))

theorem g_mem : (cdGauge high).mem d.1.1 :=
  (mem_seedC.mp (mem_dataC.mp h.mem).1).1

theorem cg {k} (hk : k ≤ (high : ℕ∞ω)) : IsCd k d.1.1 :=
  cd_of_mem h.g_mem hk

theorem cb {k} (hk : k ≤ (high : ℕ∞ω)) : IsCd k d.2.2 :=
  cd_of_mem (mem_dataC.mp h.mem).2.2 hk

theorem good_g : Good d.1.1 := h.damped.ma.base.good

theorem reference (ha : d.2.2.Adapted d.1.1) :
    Reference c.α p d.1.1 d.2.2 :=
  ⟨h.loops.fst.fst, h.loops.snd.snd, h.cg (by levels), h.cb (by levels),
    h.good_g, h.pos, ha, Or.inr (h.damped.of_le (by rw [coreLevel_eq]; levels))⟩

theorem cap [Coord.KillingAPI] (hw : CapTest c.α d.1.1) :
    DivDensity bottom p c.α d.1.1 := by
  rcases h.hα with ha|ha
  · have w : Witness c.α d.1.1 := hw.of_proper ha
    exact divDensity ha w h.hp h.loops.fst.fst
      ⟨fun _ hx => (h.cg (by levels)).contDiffAt hx, fun _ hx => det_ne_of_good h.good_g hx⟩
  · intro z f _ cf cap ε he
    refine ⟨0, LoopTwist.zero,fun _ => IsCd.zero,fun _ => Cap.zero,fun i => ?_⟩
    rw [Pi.zero_apply,(divert_linear _).zero,(cap i).eq_zero_full ha (cf i).at_zero,sub_zero]
    exact (cdGauge_valid _).zero_of_nonneg he.le

theorem divert_boundOp [SystemAPI] [TransferAPI] :
    BoundOp (cdGauge (800 + baseLevel)) (cdGauge bottom) (divert d.1.1) := by
  apply ev_const.mp
  apply (SystemAPI.divert_couples (D := 0) (x := (d.1.1, 0)) (y := (d.1.1, 0)) _
    h.climate.base h.climate.base).boundOp (cdGauge_valid _) (.of_forall
      ((cdGauge_drop _).mem h.g_mem))
  · refine .of_forall ⟨cdGauge_valid _, fun _ _ hx hy => (divert_linear _).add
      (cd_of_mem hx (by levels)) (cd_of_mem hy (by levels)), fun _ _ _ => (divert_linear _).smul ..⟩
  all_goals intros; levels

variable {z : Circle}

variable [Tube.API] [HamAPI] [Coord.KillingAPI]

/-- Find the conserved target by correcting with a gauge. -/
theorem target (hr : Reference c.α p d.1.1 d.2.2)
    {f : I → Tensor} (tf : Twists p z f) (cf : ∀ i, IsCd (top + 10) (f i)) :
    ∃ u : I → VField, Twists p z u ∧ (∀ i, IsCd mid (u i)) ∧
      ∃ R : I → Tensor, LoopTwist p z R ∧ (∀ i, IsCd top (R i)) ∧
        (∀ i, divert d.1.1 (R i) = 0) ∧
        ∀ i, R i + gaugeZ d.2.2 (u i) = f i := by
  have cf1 (i) := (cf i).of_le (show 1 ≤ _ by levels)
  obtain ⟨u, tu, cu, eu⟩ := station h.hp hr (n := top + 1) (by levels)
    (h.cb (by levels))
    ((periodD hr.loop_g).twists cf1 tf) (fun i =>
      divert_isCd h.good_g (h.cg (by levels)) ((cf i).of_le (by levels)))
  have tz := (periodZ hr.loop_b).twists (fun i => (cu i).of_le (by levels)) tu
  have cz (i) : IsCd top (gaugeZ d.2.2 (u i)) :=
    gaugeZ_isCd (h.cb (by levels)) (cu i)
  refine ⟨u, tu, fun i => (cu i).of_le (by levels), _, tf.sub tz,
    fun i => ((cf i).of_le (by levels)).sub (cz i), fun i => ?_, fun i => sub_add_cancel ..⟩
  rw [Pi.sub_apply, (divert_linear _).sub (cf1 i) ((cz i).of_le (by levels))]
  rw [eu i |>.symm, dz, WDZ.D_zero, sub_self]

omit h [Tube.API] [HamAPI] [Coord.KillingAPI] in
theorem periodC {b : BlockField} (hb : Loops p b) : PeriodOp 1 p (gaugeC b) where
  at_zero _ := gaugeC_at_zero ..
  congr _ _ _ := gaugeC_congr .rfl
  map_add := (gaugeC_linear b).add
  map_smul a _ := (gaugeC_linear b).smul a _
  comm {f} _ := by
    change gaugeC b (scroll p f) = scroll p (gaugeC b f)
    rw [scroll, scroll, ← gaugeC_dilate (by positivity)]
    exact congrArg (fun b => gaugeC b _) hb.eq.symm

variable [SystemAPI] [TransferAPI] [Gas.StabilityAPI] [Gravity.API] [Gas.Conservation]

/-- Build a finite-regularity control with precise errors in both components. -/
theorem realize (hr : Reference c.α p d.1.1 d.2.2) (hd : PhysicalDense c p d.1)
    {f s : I → Tensor}
    (tf : Twists p z f) (cf : ∀ i, IsCd (top + 10) (f i))
    (ts : Twists p z s) (cs : ∀ i, IsCd ∞ (s i)) (hs : ∀ i, Cap c.α (s i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ y : I → Ctrl, LoopTwist p z y ∧ (∀ i, (ctrlC c mid).mem (y i)) ∧
      ∀ i, ∃ t, cdGauge (800+baseLevel) t ε ∧
        linOp d (y i) = (f i + t, divert d.1.1 (s i) - divert d.1.1 t) := by
  obtain ⟨u, tu, cu, R, tR, cR, hR, e⟩ := h.target hr (tf.add ts)
    (fun i => (cf i).add ((cs i).of_le (by levels)))
  obtain ⟨x, t, tx, hx, tv, hv, hc⟩ := hd z R tR cR hR ε he
  have tstress : Twists p z (fun i => stressLin d.1 (x i)) :=
    h.stressLin_boundOp.twist hx tx (fun i => h.stressLin_scroll (hx i))
  let cap i := s i + (stressLin d.1 (x i) - R i - t i)
  have tcap : Twists p z cap := ts.add ((tstress.sub tR).sub tv)
  have c1 (i) : IsCd (mid+1) (x i).1 :=
    cd_of_mem (mem_seedC.mp (hx i)).1 (by levels)
  let command i := gaugeC d.2.2 (x i).1 - u i
  have tcmd : Twists p z command :=
    ((periodC hr.loop_b).twists (fun i => (c1 i).of_le (by levels)) tx.fst).sub tu
  have ccmd (i) : IsCd mid (command i) :=
    (gaugeC_isCd (h.cb (by levels)) (c1 i)).sub (cu i)
  have cm (i) : IsCd mid (stressLin d.1 (x i)) :=
    cd_of_mem (h.stressLin_boundOp.mem (hx i)) (by levels)
  have ct (i) := CdBall.isCd (hv i)
  have ccap (i) : IsCd mid (cap i) :=
    ((cs i).of_le (by levels)).add
      (((cm i).sub ((cR i).of_le (by levels))).sub ((ct i).of_le (by levels)))
  let y : I → Ctrl := fun i => (x i, cap i, command i)
  refine ⟨y, tx.prod (LoopTwist.prod tcap tcmd), fun i => mem_ctrlC.mpr
    ⟨(seedC_drop (by levels)).mem (hx i),
     ⟨_, (hs i).add (hc i), (tcap.cd_mem h.hp ccap i).choose_spec⟩,
     tcmd.cd_mem h.hp ccmd i⟩,
    fun i => ⟨_, hv i, ?_⟩⟩

  have e' := e i
  rw [Pi.add_apply] at e'
  have drive : driver d (y i) = u i := by
    rw [driver]
    exact sub_sub_cancel _ _
  rw [linOp, drive]
  apply Prod.ext
  · change stressLin d.1 (x i) - (s i + _) + _ = f i + t i
    rw [← (sub_eq_iff_eq_add.mpr e')]
    abel
  · change divert _ (cap i) + divertLin _ (x i).1 _ = _
    have dl := divert_linear d.1.1
    have cw := ((cm i).of_le (show 1 ≤ _ by levels))
    have cr := ((cR i).of_le (show 1 ≤ _ by levels))
    have cj := ((ct i).of_le (show 1 ≤ _ by levels))
    rw [show cap i = s i + _ from rfl,
      dl.add ((cs i).of_le (by decide)) ((cw.sub cr).sub cj),
      dl.sub (cw.sub cr) cj, dl.sub cw cr, hR, sub_zero,
      eq_neg_of_add_eq_zero_left (h.bianchi_lin (hx i))]
    change _ = divert d.1.1 (s i) - _
    abel

theorem finite_joint (hr : Reference c.α p d.1.1 d.2.2) (hd : PhysicalDense c p d.1)
    (hs : DivDensity bottom p c.α d.1.1)
    {f : I → Force} (tf : LoopTwist p z f) (hf : ∀ i m, (forceC c m).mem (f i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ y : I → Ctrl, LoopTwist p z y ∧ (∀ i, (ctrlC c mid).mem (y i)) ∧
      ∀ i, forceC c bottom (linOp d (y i) - f i) ε := by
  have hz (i) := (mem_forceC.mp (hf i bottom)).2.choose_spec
  obtain ⟨s, ts, cs, cap, err⟩ := hs z _ tf.snd (fun i => CdBall.isCd (hz i).2)
    (fun i => (hz i).1) _ (half_pos he)
  obtain ⟨C, hC, b⟩ := h.divert_boundOp.bound
  have hp : 0 < min ε (ε/2/C) := by positivity
  obtain ⟨y, ty, hy, e⟩ := h.realize hr hd tf.fst (fun i =>
    cd_of_mem (mem_forceC.mp (hf i high)).1 (by levels)) ts cs cap hp
  refine ⟨y, ty, hy, fun i => ?_⟩
  have m := h.linOp_boundOp.mem (hy i)
  obtain ⟨t, ht, eq⟩ := e i
  refine ⟨?_, ((mem_forceC.mp m).2.choose_spec.1).sub (hz i).1, ?_⟩
  · rw [eq]
    change CdBall bottom ((f i).1 + t - (f i).1) ε
    rw [add_sub_cancel_left]
    exact CdBall.mono (CdBall.lower ht (by levels)) (min_le_left ..)
  · rw [eq]
    change cdGauge bottom (divert d.1.1 (s i) - divert d.1.1 t - (f i).2) ε
    have hb := b (CdBall.mono ht (min_le_right ..))
    rw [mul_div_cancel₀ _ hC.ne'] at hb
    rw [sub_right_comm, ← add_halves ε]
    exact (cdGauge_valid _).sub (err i) hb

theorem joint (hr : Reference c.α p d.1.1 d.2.2) (hd : PhysicalDense c p d.1)
    (hs : DivDensity bottom p c.α d.1.1)
    (ha : ∀ z, TwistApprox p z (ctrlC c)) :
    JointDense c p d := by
  intro z f tf hf ε he
  obtain ⟨y, ty, hy, e⟩ := h.finite_joint hr hd hs tf hf (half_pos he)
  have op := h.linOp_boundOp
  obtain ⟨C, hC, b⟩ := op.bound
  obtain ⟨x, tx, hx, e'⟩ := (ha z).approx ty hy (div_pos (half_pos he) hC)
  refine ⟨x, tx, hx, fun i => ?_⟩
  have h := op.tgt.add (b (e' i)) (e i)
  rw [op.sub (hx i _) (hy i), sub_add_sub_cancel,
    mul_div_cancel₀ _ hC.ne', add_halves] at h
  exact h

end Baseline

theorem bridge_proved [Tube.API] [HamAPI] [Coord.KillingAPI] [SystemAPI] [TransferAPI]
    [Gas.StabilityAPI] [Gravity.API] [Gas.Conservation] : BridgeAPI where
  jointDense h hw ha hd := h.joint (h.reference ha) hd
    (h.cap hw) (twistApprox_ctrl_cut h.hα h.hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.bridge_proved

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
