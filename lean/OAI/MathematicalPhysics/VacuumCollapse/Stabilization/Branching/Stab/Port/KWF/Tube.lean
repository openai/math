module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Zoom
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# Testing with a tube cutoff

For polar pulse pairing (cf. V.I3–4).

`Tube`: a multiplier suppressing the node axis near launch times.

* `cutLine_tends`: cut lines through a regular launch converge uniformly,
  by a collar estimate.
* `Pin.tube_cost`: even near self-delay zero, cut lines for positive
  delays remain bounded. Use zoom; if the ratio (delay / tube radius)
  stays bounded, just use it as another smooth parameter of the scaled
  line integral. At high ratio, again a collar, now in scaled coordinates.
* `Pin.cone`: near a self receiver, inverse-time bound for tester value
  in a narrow cone around the axis.
* `Vapor`, `Suppresses`: wave commutation errors (specified by tube
  support and scaled bounds) contribute negligibly in testing, including
  self-delay (`Pin.suppresses`). `Vapor.far` uses slice volume and domination;
  `Vapor.terminal` uses bounded distributions after scaling.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Filter Set MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Distr.FastFD

sb_fix_matrix
attribute [local instance] calculus_thm parameters_thm

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}
local notation "X" => V 4
open scoped SmoothBranching.Distr.FastMatrixFD
open SmoothBranching.PDE

/-- Shape of cutoff. -/
structure Tube where
  χ : ℝ → ℝ
  φ : X → ℝ
  test : Test χ univ
  test_ball : Test φ {x | ‖x‖ < 1}
  bound t : χ t ∈ Icc 0 1
  bound_ball x : φ x ∈ Icc 0 1
  one : ∀ᶠ x in 𝓝 0, φ x = 1

variable {g : Met} {a : Node} {x : V 4} {ε : ℝ}

def awry (g : Met) (a : Node) (x : X) := x - spindle g a (x 0)

namespace Tube

variable (D : Tube)

def mask (t : ℝ) (v : X) := 1 - D.χ t * D.φ v

lemma mask_cd : ContDiff ℝ ∞ (Function.uncurry D.mask) :=
  contDiff_const.sub ((D.test.cd.comp contDiff_fst).mul
    (D.test_ball.cd.comp contDiff_snd))

def rho (g : Met) (a : Node) (ε : ℝ) (x : X) :=
  D.mask (x 0) (ε⁻¹ • awry g a x)

lemma mask_bound (t : ℝ) (x : X) : D.mask t x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (D.bound_ball _).1 (D.bound _).2).trans (D.bound_ball _).2),
    sub_le_self _ (mul_nonneg (D.bound _).1 (D.bound_ball _).1)⟩

lemma bound_rho (x : X) : D.rho g a ε x ∈ Icc 0 1 := D.mask_bound _ _

lemma outside (hx : x 0 ∉ tsupport D.χ) : D.rho g a ε =ᶠ[𝓝 x] 1 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hx)] with y h
  rw [rho, mask, h, Pi.zero_apply, zero_mul, sub_zero]
  rfl

lemma region (pos : 0 < ε) (h : D.rho g a ε x ≠ 1) :
    x 0 ∈ tsupport D.χ ∧ ‖awry g a x‖ < ε := by
  have m : D.χ (x 0) * D.φ (ε⁻¹ • awry g a x) ≠ 0 :=
    fun e => h (by rw [rho, mask, e, sub_zero])
  obtain ⟨t, v⟩ := mul_ne_zero_iff.mp m
  have lt : ‖ε⁻¹ • awry g a x‖ < 1 := D.test_ball.support (subset_tsupport _ v)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos pos,
    inv_mul_lt_iff₀ pos, mul_one] at lt
  exact ⟨subset_tsupport _ t, lt⟩

/-- Only require a smooth spindle on the window of the tube. -/
def Fits (g : Met) (a : Node) := ∀ t ∈ tsupport D.χ, Sm (spindle g a) t

variable {D}

lemma Fits.awry_sm (h : D.Fits g a) (hx : x 0 ∈ tsupport D.χ) :
    Sm (awry g a) x :=
  (Arr.id x).sm.sub ((h _ hx).comp (f := fun y : X => y 0)
    (.of_forall fun _ => (contDiff_apply ℝ ℝ 0).contDiffAt))

lemma Fits.sm (h : D.Fits g a) (ε : ℝ) (x : X) :
    Sm (D.rho g a ε) x := by
  by_cases hx : x 0 ∈ tsupport D.χ
  · have f : Sm (fun y : X => (y 0, ε⁻¹ • awry g a y)) x :=
      Sm.prodMk (.of_forall fun _ => (contDiff_apply ℝ ℝ 0).contDiffAt)
        ((Sm.const _).smul (h.awry_sm hx))
    exact (show Sm (Function.uncurry D.mask) _ from
      .of_forall fun _ => D.mask_cd.contDiffAt).comp f
  · exact (Sm.const _).congr (D.outside hx)

def Off (D : Tube) (g : Met) (a : Node) (x : X) : Prop :=
  x 0 ∈ tsupport D.χ → x ≠ spindle g a (x 0)

lemma Fits.away (h : D.Fits g a) (hx : D.Off g a x) :
    ∀ᶠ p in (𝓝[>] 0 ×ˢ 𝓝 x), D.rho g a p.1 p.2 = 1 := by
  by_cases t : x 0 ∈ tsupport D.χ
  · have pos : 0 < ‖awry g a x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx t))
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      (tendsto_fst.mono_right nhdsWithin_le_nhds).eventually_lt
        ((h.awry_sm t).cd.continuousAt.norm.tendsto.comp tendsto_snd) pos] with p hp lt
    exact not_ne_iff.mp fun ne => lt.not_gt (D.region hp ne).2
  · filter_upwards [tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually
      ((isClosed_tsupport _).isOpen_compl.eventually_mem t))] with p hp
    exact (D.outside hp).self_of_nhds

lemma Fits.hide (h : D.Fits g a) (χ : ∀ᶠ t in 𝓝 (x 0), D.χ t = 1)
    (e : x = spindle g a (x 0)) : D.rho g a ε =ᶠ[𝓝 x] 0 := by
  have t := subset_tsupport D.χ (show D.χ (x 0) ≠ 0 by rw [χ.self_of_nhds]; exact one_ne_zero)
  have c : Tendsto (fun y => ε⁻¹ • awry g a y) (𝓝 x) (𝓝 0) := by
    simpa only [Pi.smul_apply, show awry g a x = 0 from sub_eq_zero.mpr e, smul_zero] using!
      (h.awry_sm t).cd.continuousAt.const_smul (ε⁻¹) |>.tendsto
  filter_upwards [(continuous_apply 0).continuousAt.eventually χ, c.eventually D.one] with y i j
  rw [rho, mask, i, j, mul_one, sub_self]; rfl

end Tube

/-! ### Comparing lines with and without cutoff -/
variable {D : Tube} {u : Sq (V 4 → Ten ℝ)} {m : ℝ}
  {r : ℝ → V 4} {w : ℝ → Ten ℝ →L[ℝ] ℝ}

lemma Clear.smooth (h : Clear u x) (wk : Distr.Weak u x) : Distr.Smooth u x :=
  wk.smooth_of_clean (fun _ ne => (h _ ne).clean)

lemma Clear.eventually (h : Clear u x) : ∀ᶠ p in 𝓝 x, Clear u p :=
  eventually_conic (fun _ ne => rf_conic.nhds (h _ ne)) (fun _ _ hx _ ne => rf_conic.scale hx ne)

lemma same_weight {v : ℝ → G →L[ℝ] ℝ} {J} (ms : MeasurableSet J) (h : EqOn w v J) :
    Distr.line J u r w = Distr.line J u r v :=
  congrArg (@sqlim ℝ _ _) (funext fun _ =>
    setIntegral_congr_fun ms fun _ ht => by rw [h ht])

lemma line_value (h : Shoots (Icc 0 m) u r)
    (hw : ∀ t ∈ Icc 0 m, Sm w t) (g : ∀ t ∈ Icc 0 m, Clear u (r t)) :
    Distr.line (Icc 0 m) u r w = ∫ t in Icc 0 m, w t (value u (r t)) := by
  have s := fun t ht => (g t ht).smooth (h.weak _ ht)
  have v : Shoots (Icc 0 m) (value u) r :=
    ⟨isCompact_Icc, h.sm, fun _ ht => (s _ ht).sm_value.weak, fun _ ht _ ne _ =>
      (s _ ht).sm_value.rf ne⟩
  exact (h.line_same v hw (fun _ ht => (s _ ht).same)).trans
    (Conv.const _).sqlim_eq

def Calm (u : Sq (X → G)) (A : ℝ) (x : X) (w : G →L[ℝ] ℝ) :=
  Clear u x ∧ ‖w (value u x)‖ ≤ A

lemma line_small (h : Shoots (Icc 0 m) u r) (hw : ∀ t ∈ Icc 0 m, Sm w t)
    (hm : 0 ≤ m) {A} (g : ∀ t ∈ Icc 0 m, Calm u A (r t) (w t)) :
    ‖Distr.line (Icc 0 m) u r w‖ ≤ A*m := by
  rw [line_value h hw (fun _ ht => (g _ ht).1)]
  simpa [Real.volume_real_Icc_of_le hm] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun t => w t (value u (r t))) isCompact_Icc.measure_lt_top (fun _ ht => (g _ ht).2))

lemma Calm.smul {A} {w : G →L[ℝ] ℝ} (g : Calm u A x w) {d} (h : d ∈ Icc (0:ℝ) 1) :
    Calm u A x (d • w) := by
  refine ⟨g.1, le_trans ?_ g.2⟩
  rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

/-- Collar estimate. -/
lemma collar_cost (h : Shoots (Icc 0 m) u r) (hw : ∀ t ∈ Icc 0 m, Sm w t)
    {v : ℝ → ℝ} (hv : ∀ t ∈ Icc 0 m, Sm v t) (bound : ∀ t, v t ∈ Icc (0:ℝ) 1)
    {d A} (hd : d ∈ Icc 0 m) (ca : ∀ t ∈ Icc 0 d, Calm u A (r t) (w t))
    (end_eq : ∀ t ∈ Icc d m, v t = 1) :
    dist (Distr.line (Icc 0 m) u r (fun t => v t • w t)) (Distr.line (Icc 0 m) u r w) ≤
      2*A*d := by
  have c := (ca d (right_mem_Icc.mpr hd.1)).1
  have hvw := fun t ht => (hv t ht).smul (hw t ht)
  have w₁ := fun t ht => hw t (Icc_subset_Icc_right hd.2 ht)
  have w₂ := fun t ht => hvw t (Icc_subset_Icc_right hd.2 ht)
  have e : EqOn (fun t => v t • w t) w (Icc d m) :=
    fun t ht => by dsimp only; rw [end_eq t ht, one_smul]
  rw [split_line h hvw hd c, split_line h hw hd c, same_weight measurableSet_Icc e,
    dist_add_right, two_mul, add_mul]
  have g := (split_shoots h hd c).1
  exact (dist_le_norm_add_norm ..).trans (add_le_add
    (line_small g w₂ hd.1 (fun _ ht => (ca _ ht).smul (bound _)))
    (line_small g w₁ hd.1 ca))

def cutLine (D : Tube) (g : Met) (a : Node) (m : ℝ) (u : Sq (X → G))
    (r : ℝ → X) (w : ℝ → G →L[ℝ] ℝ) (ε : ℝ) :=
  Distr.line (Icc 0 m) (fun x => D.rho g a ε x • u x) r w

lemma cutLine_eq : cutLine D g a m u r w ε =
    Distr.line (Icc 0 m) u r (fun t => D.rho g a ε (r t) • w t) := by
  simp only [cutLine, Distr.line, map_smul, smul_apply]

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P}
  {C : P → ℝ → V 4} {A : P → ℝ → Ten ℝ →L[ℝ] ℝ}

omit [NormedSpace ℝ P] in
/-- Pick a short collar with property, through any extra parameter. -/
lemma pick_collar {pred : P × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (z, 0), pred p) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 z, ∀ t ∈ Icc 0 d, pred (p, t) := by
  obtain ⟨_, u, _, v, e⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l, r, ⟨l0, r0⟩, s⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  filter_upwards [Ioo_mem_nhdsGT r0] with d hd
  filter_upwards [u] with p hp t ht
  exact @e (p, t) ⟨hp, s (Icc_subset_Ioo l0 hd.2 ht)⟩

lemma Tube.Fits.near (h : D.Fits g a) (hx : D.Off g a x) :
    ∀ᶠ p in 𝓝 (0, x), 0 < p.1 → D.rho g a p.1 p.2 = 1 := by
  obtain ⟨_, hu, _, hv, e⟩ := mem_prod_iff.mp (h.away hx)
  filter_upwards [continuousAt_fst.eventually (mem_nhdsWithin_iff_eventually.mp hu),
    continuousAt_snd.eventually hv] with p k m pos
  exact @e p ⟨k pos, m⟩

/-- Local uniform convergence at a regular launch. -/
lemma cutLine_tends [FiniteDimensional ℝ P] (hm : 0 < m) (h : Shoots (Icc 0 m) u (C z))
    (c : RaySm (Icc 0 m) C z) (w : RaySm (Icc 0 m) A z)
    (b : Clear u (C z 0)) (fits : D.Fits g a) (avoid : ∀ t ∈ Ioc 0 m, D.Off g a (C z t)) :
    Tendsto (fun p => cutLine D g a m u (C p.2) (A p.2) p.1)
      (𝓝[>] 0 ×ˢ 𝓝 z) (𝓝 (Distr.line (Icc 0 m) u (C z) (A z))) := by
  let i := left_mem_Icc.mpr hm.le
  have cv := ((b.smooth (h.weak _ i)).sm_value.comp (f := Function.uncurry C)
    (x := (z, 0)) (c _ i))
  obtain ⟨B, hB⟩ := exists_gt ‖A z 0 (value u (C z 0))‖
  have small : ∀ᶠ p in 𝓝 (z, 0), Calm u B (C p.1 p.2) (A p.1 p.2) :=
    ((c _ i).cd.continuousAt.eventually b.eventually).and
      (((w _ i).clm_apply cv).cd.continuousAt.norm.eventually (ge_mem_nhds hB))
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have tiny : ∀ᶠ d in 𝓝[>] (0:ℝ), 2*B*d < δ/2 :=
    ((continuous_const.mul continuous_id').continuousAt.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨d, ⟨l, r⟩, s, ca⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hm)).and
    (tiny.and (pick_collar small))).exists
  have away : ∀ᶠ p in 𝓝 (0, z), ∀ t ∈ Icc d m, 0 < p.1 → D.rho g a p.1 (C p.2 t) = 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have i' := Icc_subset_Ioc_left l ht
    have ct := (c t (Ioc_subset_Icc_self i')).cd.continuousAt
    exact ((continuousAt_fst (p := (((0:ℝ), z), t))).fst.prodMk (ct.comp_of_eq
      (continuousAt_fst.snd.prodMk continuousAt_snd) rfl)).eventually (fits.near (avoid _ i'))
  rw [nhds_prod_eq] at away
  filter_upwards [away.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl),
    tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually ca,
    tendsto_snd.eventually (h.eventually c), tendsto_snd.eventually (w.eventually isCompact_Icc),
    tendsto_snd.eventually ((h.line_tends c w).contDiffAt.continuousAt.eventually
      (Metric.ball_mem_nhds _ (half_pos hδ)))] with p aw pos calm k g' dline
  rw [cutLine_eq]
  have cost := collar_cost k (fun _ => g'.sm) (fun t ht => (fits.sm p.1 _).comp (k.sm _ ht))
    (fun _ => D.bound_rho _) ⟨l.le, r.le⟩ calm (fun t ht => aw t ht pos)
  exact (dist_triangle ..).trans_lt ((add_lt_add (cost.trans_lt s) dline).trans_eq (add_halves δ))

end

/-! ### In the zoom -/
open Microscope Study

namespace Microscope

variable (M : Microscope)

def atTime (q : Slide) (t : ℝ) := q.2.1.t + M.size q * t

variable (b)
/-- Scaled separation of the outgoing ray from the axis. -/
def sep (q : Slide) (t : ℝ) :=
  arc b (M.outZ q) t - t • tilt b.g q.1 (M.atTime q t) q.2.1.t

/-- Cut fraction on scaled outgoing ray, using the ratio (scale / tube radius)
as an independent parameter. -/
def phase (D : Tube) (q : Slide) (k t : ℝ) :=
  D.mask (M.atTime q t) (k • M.sep b q t)

def partialLine (D : Tube) (q : Slide) (k : ℝ) :=
  Distr.line (Icc 0 M.m) (M.s.W b (M.inZ q)) (M.shot b q)
    (fun t => M.phase b D q k t • M.weight b q t)

variable {b} {q : Slide} {z : Sky} {k : ℝ}

lemma time_cd' : ContDiff ℝ ∞ (Function.uncurry M.atTime) :=
  (time_cd.comp contDiff_fst.snd.fst).add ((M.size_cd.comp contDiff_fst).mul contDiff_snd)

lemma sep₀ (a : Node) (z : Sky) (t) :
    M.sep b (a, z, z) t = t • (velo b z - tilt b.g a z.t z.t) := by
  rw [sep, out₀, arc_base, atTime, size_zero, zero_mul, add_zero, smul_sub]

variable (b)
/-- Local conditions on a slide, including a clear collar [0, d] beyond
which the scaled outgoing ray is separated by at least h. -/
structure Shows (q : Slide) (d h A : ℝ) : Prop extends M.Focus b q where
  width : d ∈ Icc 0 M.m
  pos_h : 0 < h
  sep_sm : RaySm (Icc 0 M.m) (M.sep b) q
  separated : ∀ t ∈ Icc d M.m, h ≤ ‖M.sep b q t‖
  calm : ∀ t ∈ Icc 0 d,
    Calm (M.s.W b (M.inZ q)) A (M.shot b q t) (M.weight b q t)
  chord : ∀ t ∈ Icc 0 M.m,
    spindle b.g q.1 (M.atTime q t) - spindle b.g q.1 q.2.1.t =
      (M.size q * t) • tilt b.g q.1 (M.atTime q t) q.2.1.t

variable {b M} {d h A : ℝ}

namespace Shows

variable (s : M.Shows b q d h A)
include s

lemma phase_sm :
    RaySm (Icc 0 M.m) (fun p : Slide × ℝ => M.phase b D p.1 p.2) (q, k) := by
  intro t ht
  let f := Arr.fst ((q, k), t)
  let j := f.left.prod (Arr.snd _)
  have v := j.trans (.of (s.sep_sm t ht))
  have c := j.trans (Arr.of (.of_forall fun _ => M.time_cd'.contDiffAt))
  have e := Sm.comp (g := Function.uncurry D.mask) (.of_forall fun _ => D.mask_cd.contDiffAt)
    (c.sm.prodMk (f.right.sm.smul v.sm))
  exact e

lemma phase_eq (start : q.2.1.1 = spindle b.g q.1 q.2.1.t)
    (pos : 0 < M.size q) {t} (ht : t ∈ Icc 0 M.m) :
    D.rho b.g q.1 ε (b.path q.2.1 (M.size q * t)) =
      M.phase b D q (M.size q / ε) t := by
  let x := b.path q.2.1 (M.size q * t)
  have τ : x 0 = M.atTime q t := Sky.t_advance
  have sep : M.size q • M.sep b q t = awry b.g q.1 x := by
    rw [Microscope.sep, smul_sub, smul_smul, ← s.chord t ht, ← start, arc,
      ite_eq_right (show (M.outZ q).1 ≠ 0 from pos.ne')]
    change M.size q • ((M.size q)⁻¹ • (x - _)) - _ = _
    rw [smul_inv_smul₀ pos.ne', awry, τ]
    exact sub_sub_sub_cancel_right _ _ _
  change D.mask (x 0) _ = _
  rw [τ, ← sep, smul_smul, phase, inv_mul_eq_div]

variable [WaveSmoothAPI] [FinitePropagation]

lemma partial_sm : Sm (Function.uncurry (M.partialLine b D)) (q, k) := by
  let r (p : Slide × ℝ) := M.shot b p.1
  refine Lamp.line (y := fun p => M.inZ p.1) (r := r) (d := (q, k))
    (w := fun p t => M.phase b D p.1 p.2 t • M.weight b p.1 t)
    s.lamp ((Arr.fst _).trans (.of (.of_forall fun _ => M.in_cd.contDiffAt))).sm ?_ ?_
  · exact fun t ht => (((Arr.fst ((q, k), t)).left.prod (Arr.snd _)).trans
      (.of (s.shot_sm t ht))).sm
  · exact fun t ht => (s.phase_sm t ht).smul
      ((((Arr.fst ((q, k), t)).left.prod (Arr.snd _)).trans (.of (s.weight_sm t ht))).sm)

lemma high_ratio (high : 1/h ≤ k) :
    dist (M.partialLine b D q k) (M.scaled b q) ≤ 2*A*d := by
  refine collar_cost s.lamp.shoots (fun _ => s.weight_sm.sm)
    (v := M.phase b D q k) (fun _ => (s.phase_sm (k := k) (D := D)).sm)
    (fun _ => D.mask_bound _ _) s.width s.calm ?_
  intro t ht
  have nk : 0 ≤ k := (one_div_pos.mpr s.pos_h).le.trans high
  have zero : D.φ (k • M.sep b q t) = 0 := by
    by_contra ne
    have lt : ‖k • M.sep b q t‖ < 1 := D.test_ball.support (subset_tsupport _ ne)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg nk] at lt
    exact lt.not_ge (((div_le_iff₀ s.pos_h).mp high).trans
      (mul_le_mul_of_nonneg_left (s.separated t ht) nk))
  rw [phase, Tube.mask, zero, mul_zero, sub_zero]

lemma cut_eq [Tracks] [Cal.SiteCore] (p : Terrain b)
    (hf : Free b.shell b.O q.2.1 q.2.2)
    (start : q.2.1.1 = spindle b.g q.1 q.2.1.t)
    (recv : q.2.2.1 = spindle b.g q.1 q.2.2.t)
    (fits : D.Fits b.g q.1)
    (trip : Trip b q.2.1 m) (long : M.size q * M.m ≤ m) :
    cutLine D b.g q.1 m (b.testerR q.2.2) (b.path q.2.1) (b.weight q.2.1) ε =
      M.partialLine b D q (M.size q / ε) := by
  rw [cutLine_eq, s.scaled_eq p hf (s.offset_eq start recv) trip long]
  · refine same_weight measurableSet_Icc (fun t ht => ?_)
    have pos : 0 < M.size q := div_pos (sub_pos.mpr hf.earlier.lt) s.pos
    rw [s.phase_eq start pos ht]
    rfl
  · exact fun t ht => ((fits.sm ε _).comp ((p.pathSm trip).sm ht)).smul
      ((p.weightSm trip).sm ht)

end Shows

namespace Pin

variable (pin : Pin b a z) (f : M.Focus b (a, z, z))

include pin

lemma sep_args (t : ℝ) : Arr ((a, z, z), t) (a, a.time, a.time)
    (fun p : Slide × ℝ => (p.1.1, M.atTime p.1 p.2, p.1.2.1.t)) :=
  ⟨.of_forall fun _ => (contDiff_fst.fst.prodMk (M.time_cd'.prodMk
      (time_cd.comp contDiff_fst.snd.fst))).contDiffAt, Prod.ext rfl (Prod.ext
     (show M.atTime (a, z, z) t = _ by rw [atTime, size_zero, zero_mul, add_zero]; exact pin.time)
     pin.time)⟩

lemma chord : ∀ᶠ q in 𝓝 (a, z, z), ∀ t ∈ Icc 0 M.m,
    spindle b.g q.1 (M.atTime q t) - spindle b.g q.1 q.2.1.t =
      (M.size q * t) • tilt b.g q.1 (M.atTime q t) q.2.1.t := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  filter_upwards [(pin.sep_args t).tends.eventually (tilt_sm pin.good).2] with q e
  exact e.trans (congrArg₂ (· • ·) (add_sub_cancel_left _ _) rfl)
variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma sep_sm (M : Microscope) : RaySm (Icc 0 M.m) (M.sep b) (a, z, z) := by
  intro t _
  have g : Arr (a, z, z) (0, z) M.outZ :=
    ⟨.of_forall fun _ => (M.size_cd.prodMk contDiff_snd.fst).contDiffAt, M.out₀ ..⟩
  exact ((((Arr.fst ((a, z, z), t)).trans g).prod (Arr.snd _)).trans
    (.of (p.arc_sm pin.mem _))).sm.sub ((Arr.snd _).sm.smul
      ((pin.sep_args t).trans (.of (tilt_sm pin.good).1)).sm)

lemma separated (M : Microscope) (hd : 0 < d) :
    ∃ h > 0, ∀ᶠ q in 𝓝 (a, z, z), ∀ t ∈ Icc d M.m, h ≤ ‖M.sep b q t‖ := by
  have n : 0 < ‖velo b z - tilt b.g a z.t z.t‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ?_)
    have tim := (tilt_timelike pin.good).1.1
    rw [← pin.center, ← pin.time, ← e] at tim
    exact tim.ne (velo_null p pin.mem)
  refine ⟨_, half_pos (mul_pos hd n), isCompact_Icc.eventually_forall_of_forall_eventually
    fun t ht => (pin.sep_sm p M t (Icc_subset_Icc_left hd.le ht)).cd.continuousAt.norm.eventually
      (le_mem_nhds ?_)⟩
  change _ < ‖M.sep _ _ _‖
  rw [sep₀, norm_smul, Real.norm_eq_abs, abs_of_pos (hd.trans_le ht.1)]
  exact (half_lt_self (mul_pos hd n)).trans_le (mul_le_mul_of_nonneg_right ht.1 n.le)

lemma shows [WaveSmoothAPI] [FinitePropagation] [Propagation] :
    ∃ M : Microscope, ∃ d h A, ∀ᶠ q in 𝓝 (a, z, z), M.Shows b q d h A := by
  obtain ⟨M, u⟩ := pin.focus p
  let q := (a, z, z)
  have f : M.Focus b q := u.self_of_nhds
  have flash : M.s.Flash b (M.inZ q) (M.shot b q 0) := f.lamp.flash f.mpos.le
  obtain ⟨A, hA⟩ := exists_gt ‖M.weight b q 0 (value (M.s.W b (M.inZ q)) (M.shot b q 0))‖
  have i := left_mem_Icc.mpr f.mpos.le
  let j := ((Arr.fst (q, (0:ℝ))).trans
    (Arr.of (.of_forall fun _ => M.in_cd.contDiffAt))).prod (Arr.of (f.shot_sm 0 i))
  have col : ∀ᶠ p in 𝓝 (q, 0),
      Calm (M.s.W b (M.inZ p.1)) A (M.shot b p.1 p.2) (M.weight b p.1 p.2) :=
    ((j.tends.eventually flash.neighborhood).mono fun _ e => e.clear).and
      (((f.weight_sm _ i).clm_apply (j.trans (.of flash.value_sm)).sm).cd.continuousAt.norm.eventually
        (ge_mem_nhds hA))
  obtain ⟨d, hd, ca⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT f.mpos)).and
    (pick_collar col)).exists
  obtain ⟨h, pos, k⟩ := pin.separated p M hd.1
  refine ⟨M, d, h, A, ?_⟩
  filter_upwards [u, (pin.sep_sm p M).eventually isCompact_Icc, k, ca, pin.chord]
    with q uq c e calm chord
  exact ⟨uq, ⟨hd.1.le, hd.2.le⟩, pos, c, e, calm, chord⟩

end Pin

variable [WaveSmoothAPI] [FinitePropagation]

lemma all_ratio (D : Tube) {K : Set Slide} (hc : IsCompact K)
    (s : ∀ q ∈ K, M.Shows b q d h A) :
    ∃ B, ∀ q ∈ K, ∀ k : ℝ, 0 ≤ k → ‖M.partialLine b D q k‖ ≤ B := by
  obtain ⟨l, u⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (M.scaled b) K from
      fun q h => (s q h).scaled_sm.cd.continuousAt.continuousWithinAt)
  obtain ⟨v, w⟩ := (hc.prod (isCompact_Icc (a := 0) (b := 1/h))).exists_bound_of_continuousOn
    (f := Function.uncurry (M.partialLine b D))
    (fun q h => (s _ h.1).partial_sm.cd.continuousAt.continuousWithinAt)
  refine ⟨max v (2*A*d+l), fun q hq k hk => ?_⟩
  rcases le_total k (1/h) with g|g
  · exact le_max_of_le_left (w (q, k) ⟨hq, hk, g⟩)
  · refine le_max_of_le_right ?_
    simpa only [dist_zero_right] using (dist_triangle (M.partialLine b D q k)
      (M.scaled b q) 0).trans (add_le_add ((s _ hq).high_ratio g)
        (by simpa using u q hq))

/-- Uniform bound for tube-cut lines on a patch of near-self interactions.
Tube shape can be chosen after the patch. -/
lemma Pin.tube_cost [Tracks] [Cal.SiteCore] [Propagation]
    (pin : Pin b a z) (p : Terrain b) (mpos : 0 < m) :
    ∃ U ∈ 𝓝 z, ∀ D : Tube, D.Fits b.g a → ∃ B, ∀ x ∈ U, ∀ y ∈ U,
      x.1 = spindle b.g a x.t → y.1 = spindle b.g a y.t →
      Trip b x m → Free b.shell b.O x y → ∀ ε, 0 < ε →
      ‖cutLine D b.g a m (b.testerR y) (b.path x) (b.weight x) ε‖ ≤ B := by
  obtain ⟨M, d, h, A, s⟩ := pin.shows p
  obtain ⟨K, ⟨hK, c⟩, sub⟩ := (compact_basis_nhds _).mem_iff.mp (s.and (M.short_size a z mpos))
  obtain ⟨_, u, _, v, e⟩ := mem_nhds_prod_iff.mp
    ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hK)
  refine ⟨_, inter_mem u v, fun D fits => ?_⟩
  obtain ⟨B, f⟩ := all_ratio D c (fun q h => (sub h).1)
  refine ⟨B, fun x hx y hy start recv trip hf ε pos => ?_⟩
  have k : (a, x, y) ∈ K := @e (x, y) ⟨hx.1, hy.2⟩
  obtain ⟨g, l⟩ := sub k
  apply (congrArg norm (g.cut_eq p hf start recv fits trip l)).trans_le
  exact f _ k _ (div_pos (div_pos (sub_pos.mpr hf.earlier.lt) g.pos) pos).le

end Microscope

/-! ### Value estimate off a short terminal slab -/

variable {y : Zoom}

lemma reverse_transverse (ne : y.1 ≠ 0) (h : Distr.Weak u (reverse y x)) :
    Transverse u (reverse y) x := by
  let z : Zoom := (y.1⁻¹, -(y.1⁻¹ • y.2.1), y.2.2)
  have e : reverse y = focal z := funext fun x => by
    rw [reverse, smul_sub, sub_eq_add_neg, add_comm]
    rfl
  rw [e] at h ⊢
  exact focal_transverse (inv_ne_zero ne) h

lemma pull_value (ne : y.1 ≠ 0)
    {u : Sq (X → G)} {v : X → G}
    (h : lensPull y u =ᵈ[reverse y x] v) (hv : Sm v (reverse y x)) :
    Distr.Smooth u x ∧ value u x = y.1⁻¹ • v (reverse y x) := by
  have s := (reverse_transverse ne (h.weak hv.weak)).pull_same (reverse_transverse ne hv.weak) h
  have t : u =ᵈ[x] (fun x => y.1⁻¹ • v (reverse y x)) := by
    simpa only [Function.comp_apply, lensPull, Pi.smul_apply, frev ne,
      inv_smul_smul₀ ne] using same_mul s (.const y.1⁻¹)
  have g := (Sm.const y.1⁻¹).smul (hv.comp (.of_forall fun _ => (rev_cd y).contDiffAt))
  exact ⟨t.smooth g.smooth, t.value_eq g⟩

section
variable [Tracks] [Cal.SiteCore] [WaveSmoothAPI] [FinitePropagation]

lemma Study.Flash.value_scale (p : Terrain b) {s : Study}
    (f : s.Flash b y (reverse y x)) (hd : 0 < y.1) :
    Distr.Smooth (b.testerR y.2) x ∧
      value (b.testerR y.2) x = y.1⁻¹ • value (s.W b y) (reverse y x) :=
  let i := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  let g := f.clear.smooth (f.shoots.weak 0 i)
  pull_value hd.ne' ((f.bubble.fits.zsame p hd (f.mapsto i)).symm.trans g.same) g.sm_value

namespace Microscope.Pin

attribute [local instance] Node.makeTheory

variable {z : Sky}

/-- Value estimate for detecting any atom in the polar pairing.
Axis receiver, tube point. Need a sufficiently small ratio (tube radius / delay). -/
lemma cone [Propagation] (pin : Pin b a z) (p : Terrain b) :
    ∃ U ∈ 𝓝 z, ∃ I ∈ 𝓝 a.time, ∃ B, ∃ r > 0, ∀ y ∈ U,
      y.1 = spindle b.g a y.t → ∀ x : X, x 0 ∈ I → 0 < y.t - x 0 →
      ‖awry b.g a x‖ ≤ r * (y.t - x 0) →
      Distr.Smooth (b.testerR y) x ∧ ‖value (b.testerR y) x‖ ≤ B / (y.t - x 0) := by
  obtain ⟨M, F⟩ := pin.focus p
  let q₀ := (a, z, z)
  have f : M.Focus b q₀ := F.self_of_nhds
  obtain ⟨H, h⟩ := exists_gt ‖value (M.s.W b (M.inZ q₀)) (M.offset b q₀)‖
  have c : Tendsto (fun p : Slide × X =>
      (M.inZ p.1, M.offset b p.1 + p.2)) (𝓝 (q₀, 0)) (𝓝 (M.inZ q₀, M.offset b q₀)) := by
    have o := ((Arr.fst (q₀, (0:X))).trans (.of (pin.offset_sm M))).sm
    exact ((M.in_cd.continuous.comp continuous_fst).tendsto (q₀, (0:X))).prodMk_nhds (by
      simpa only [add_zero] using o.cd.continuousAt.tendsto.add continuousAt_snd)
  obtain ⟨_, w, _, v, sub⟩ := mem_nhds_prod_iff.mp (c.eventually
    (f.flash.neighborhood.and (f.flash.value_sm.cd.continuousAt.norm.eventually
      (ge_mem_nhds h))))
  let Q (p : Sky × ℝ) := (a, (spindle b.g a p.2, z.2), p.1)
  have q : Tendsto Q (𝓝 (z, a.time)) (𝓝 q₀) := by
    have ht : Arr (z, a.time) z.1 (fun p : Sky × ℝ => spindle b.g a p.2) :=
      pin.center.symm ▸ (((Arr.const a).prod (Arr.snd (z, a.time))).trans (spindle_arr pin.good))
    exact ((Arr.const a).prod ((ht.prod (Arr.const z.2)).prod (Arr.fst _))).tends
  have time : ∀ᶠ t in 𝓝 a.time, spindle b.g a t 0 = t :=
    (pin.good.slice).mono fun _ h => h.stamp_proper
  obtain ⟨_, u, _, i, e⟩ := mem_nhds_prod_iff.mp ((q.eventually (F.and w)).and
    (continuousAt_snd.eventually time))
  obtain ⟨r, pos, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp v
  refine ⟨_, u, _, i, M.c*H, r/M.c, div_pos pos f.pos,
    fun y hy ey x hx d small => ?_⟩
  let q₁ : Slide := Q (y, x 0)
  let k := M.inZ q₁
  obtain ⟨⟨g, w'⟩, et⟩ := @e (y, x 0) ⟨hy, hx⟩
  have et' : q₁.2.1.t = x 0 := et
  have align : focal k (M.offset b q₁) = spindle b.g a (x 0) :=
    g.offset_eq (congrArg (spindle b.g a) et'.symm) ey
  have dk : k.1 = (y.t - x 0)/M.c :=
    congrArg (fun t => (y.t - t)/M.c) et'
  have dp : 0 < k.1 := dk.symm ▸ div_pos d f.pos
  let l := k.1⁻¹ • awry b.g a x
  have eq : M.offset b q₁ + l = reverse k x := by
    suffices x = focal k (M.offset b q₁ + l) from
      (revf dp.ne' _).symm.trans (congrArg _ this.symm)
    unfold focal at align ⊢
    rw [smul_add, ← add_assoc, align]
    rw [show k.1 • l = _ from smul_inv_smul₀ dp.ne' _, awry, add_sub_cancel]
  have n : ‖l‖ ≤ r := by
    unfold l
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos dp, inv_mul_le_iff₀ dp,
      dk, div_mul_eq_mul_div, mul_comm _ r, ← div_mul_eq_mul_div]
    exact small
  have both : M.s.Flash b k (reverse k x) ∧ ‖value (M.s.W b k) (reverse k x)‖ ≤ H :=
    eq ▸ @sub (q₁, l) ⟨w', ball (mem_closedBall_zero_iff.mpr n)⟩
  obtain ⟨sm, ve⟩ := both.1.value_scale p dp
  refine ⟨sm, ?_⟩
  change ‖value (b.testerR k.2) x‖ ≤ _
  rw [ve, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos dp, dk, inv_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left both.2 f.pos.le) d.le

end Microscope.Pin
end

/-! ### A vanishing result for tube errors -/

def fee (e : ℝ) := e^2 * Real.sqrt e

lemma fee_pos (h : 0 < ε) : 0 < fee ε := mul_pos (sq_pos_of_pos h) (Real.sqrt_pos.mpr h)

lemma fee_eq (h : 0 < ε) : ε^3 = Real.sqrt ε * fee ε := by
  rw [fee, mul_comm (ε^2), ← mul_assoc, Real.mul_self_sqrt h.le]
  ring

structure Vapor (K : Set ℝ) (g : Met) (a : Node) (E : ℝ → X → G) : Prop where
  compact : IsCompact K
  test : ∀ᶠ ε in 𝓝[>] 0, Test (E ε) univ
  supp : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ tsupport (E ε), x 0 ∈ K ∧ ‖awry g a x‖ ≤ ε
  bound : ∃ B > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x, fee ε * ‖E ε x‖ ≤ B

/-- The tube test fields vanish against smooth values with inverse-delay
growth, provided support stays at least ε from that time. At the
terminal slab one can instead rescale the test fields; for this we require
smooth bounds at scale ε. -/
def VaporJets (E : ℝ → X → G) : Prop :=
  ∀ ε : Hy ℝ, Near (𝓝[>] 0) ε → ∀ (x : X) (M : ℝ) (q : X),
    CB .base (fun r => fee ε • E ε (x + (M * ε) • r)) q 1

variable {K : Set ℝ} {E : ℝ → V 4 → Ten ℝ}

namespace Vapor

def slice (f : X → ℝ) (t : ℝ) := ∫ y, f (tx t y)

lemma slices {U : X → G} (test : Test U univ)
    (hu : ∀ x ∈ tsupport U, Distr.Smooth u x) :
    let k := slice (fun x => U x ⬝ᵥ value u x)
    Integrable k ∧ dotPair u U = ∫ t, k t := by
  let f (x : X) := U x ⬝ᵥ value u x
  have if' : Integrable f :=
    (test.tsupp.dual.clm_apply (fun x h => (hu x h).sm_value)).integrable
  have i : Integrable (f ∘ txCLE 3) (volume.prod volume) :=
    (tx_volume 3).integrable_comp_of_integrable if'
  refine ⟨i.integral_prod_left, ?_⟩
  rw [dotPair_congr (fun x h => (hu x h).same)
    (fun x h => (hu x h).sm_value.weak) test.tsupp]
  refine (Conv.const (∫ x, f x)).sqlim_eq.trans ?_
  rw [← (tx_volume 3).integral_comp (txCLE 3).toHomeomorph.measurableEmbedding f]
  exact integral_prod _ i

open Real in
def rate (d ε : ℝ) := if ε ≤ d then √ε/d else 0

lemma rate_nn (pos : 0 < ε) (d : ℝ) : 0 ≤ rate d ε := by
  unfold rate
  split
  · exact div_nonneg (Real.sqrt_nonneg _) (pos.le.trans ‹_›)
  · exact le_rfl

lemma tends_rate (d) : Tendsto (rate d) (𝓝[>] 0) (𝓝 0) := by
  rcases le_or_gt d 0 with h|h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε pos
    exact (ite_eq_right (h.trans_lt pos).not_ge).symm
  · have c : Continuous (fun ε => Real.sqrt ε / d) :=
      Real.continuous_sqrt.div_const d
    have t : Tendsto (fun ε => Real.sqrt ε / d) (𝓝[>] 0) (𝓝 0) := by
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with ε he
    exact (ite_eq_left he.2.le).symm

lemma rate_le (d) (pos : 0 < ε) : rate d ε ≤ ‖d ^ (-(1/2):ℝ)‖ := by
  unfold rate
  split
  · rename_i h
    have pd := pos.trans_le h
    apply le_trans _ (le_abs_self _)
    rw [Real.rpow_neg pd.le, ← Real.sqrt_eq_rpow]
    refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) pd.le).trans ?_
    rw [div_le_iff₀ pd, le_inv_mul_iff₀ (Real.sqrt_pos.mpr pd), Real.mul_self_sqrt pd.le]
  · exact norm_nonneg _

lemma rate_majorant (hc : IsCompact K) (s : ℝ) :
    IntegrableOn (fun t => ‖(s-t) ^ (-(1/2):ℝ)‖) K := by
  obtain ⟨a, lo⟩ := hc.bddBelow
  obtain ⟨b, hi⟩ := hc.bddAbove
  have h : IntervalIntegrable (fun t => t ^ (-(1/2):ℝ)) volume (s-a) (s-b) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have k := h.comp_sub_left s
  rw [sub_sub_cancel, sub_sub_cancel] at k
  exact ((intervalIntegrable_iff' (by finiteness)).mp k.norm).mono_set
    (fun _ ht => Icc_subset_uIcc ⟨lo ht, hi ht⟩)

lemma disperse {f : ℝ → ℝ → ℝ} (hc : IsCompact K) {s C : ℝ} (nn : 0 ≤ C)
    (hf : ∀ᶠ ε in 𝓝[>] 0, Integrable (f ε) ∧ Function.support (f ε) ⊆ K ∧
      ∀ t, ‖f ε t‖ ≤ C * rate (s-t) ε) :
    Tendsto (fun ε => ∫ t, f ε t) (𝓝[>] 0) (𝓝 0) := by
  conv_rhs => rw [← show (∫ _ : ℝ, (0:ℝ)) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun t => C * ‖(s-t) ^ (-(1/2):ℝ)‖))
    (hf.mono fun _ h => h.1.aestronglyMeasurable) ?_
    ((integrable_indicator_iff hc.measurableSet).mpr ((rate_majorant hc s).const_mul C))
    (.of_forall fun t => squeeze_zero_norm' (hf.mono fun ε h => h.2.2 t)
      (by simpa using (tends_rate (s-t)).const_mul C))
  filter_upwards [hf, self_mem_nhdsWithin] with ε h pos
  refine .of_forall fun t => ?_
  by_cases m : t ∈ K
  · rw [indicator_of_mem m]
    exact (h.2.2 t).trans (mul_le_mul_of_nonneg_left (rate_le _ pos) nn)
  · rw [indicator_of_notMem m, show f ε t = 0 from
      not_ne_iff.mp (fun ne => m (h.2.1 ne)), norm_zero]

lemma slice_cost {f : X → ℝ} (pos : 0 < ε) (t : ℝ) (c : V 3)
    (supp : ∀ y, f (tx t y) ≠ 0 → ‖y-c‖ ≤ ε)
    {A} (bound : ∀ y, ε^3 * ‖f (tx t y)‖ ≤ A) :
    ‖slice f t‖ ≤ volume.real (Metric.ball (0 : V 3) 1) * A := by
  have e : ∀ y ∉ Metric.closedBall c ε, f (tx t y) = 0 :=
    fun y h => not_ne_iff.mp (fun ne => h (by rw [Metric.mem_closedBall, dist_eq_norm]; exact supp y ne))
  rw [slice, ← setIntegral_eq_integral_of_forall_compl_eq_zero e]
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall c ε).measure_lt_top
    (fun y _ => (le_div_iff₀' (pow_pos pos 3)).mpr (bound y))).trans ?_
  rw [Measure.addHaar_real_closedBall _ _ pos.le,
    show Module.finrank ℝ (V 3) = 3 by simp, ← mul_assoc, div_mul_cancel₀ _ (pow_pos pos 3).ne',
    mul_comm]

variable (v : Vapor K g a E)
include v

lemma far {s B : ℝ} (nn : 0 ≤ B)
    (clear : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ tsupport (E ε),
      Distr.Smooth u x ∧ (value u x = 0 ∨
        (ε ≤ s - x 0 ∧ ‖value u x‖ ≤ B / (s - x 0)))) :
    Tendsto (fun ε => dotPair u (E ε)) (𝓝[>] 0) (𝓝 0) := by
  let f (ε : ℝ) (x : X) := E ε x ⬝ᵥ value u x
  let L := (dotDual (I := SymIx)).toContinuousLinearMap
  obtain ⟨C, pos, bound⟩ := v.bound
  have c : 0 ≤ volume.real (Metric.ball (0 : V 3) 1) * (‖L‖*C*B) := by positivity
  refine (disperse (f := fun ε => slice (f ε)) (s := s) v.compact c ?_).congr' ?_
  case refine_2 =>
    filter_upwards [v.test, clear] with _ h k
    exact (slices h (fun _ hx => (k _ hx).1)).2.symm
  filter_upwards [self_mem_nhdsWithin, v.test, v.supp, clear, bound] with ε ep test sup good price
  have use {x} (ne : f ε x ≠ 0) : x ∈ tsupport (E ε) := subset_tsupport _ (by
    intro h; apply ne; unfold f; rw [h, zero_dotProduct])
  refine ⟨(slices test (fun _ hx => (good _ hx).1)).1, fun t ht => ?_, fun t => ?_⟩
  · by_contra h
    apply ht
    have zero : ∀ y, f ε (tx t y) = 0 :=
      fun y => not_ne_iff.mp (fun ne => h (sup _ (use ne)).1)
    simp [slice, zero]
  · rw [mul_assoc]
    refine slice_cost ep t (sp (spindle g a t)) (fun y ne => ?_) (fun y => ?_)
    · exact (show ‖y - sp (spindle g a t)‖ = ‖sp (awry g a (tx t y))‖ by
        rfl).trans_le ((norm_sp_le _).trans (sup _ (use ne)).2)
    by_cases e : f ε (tx t y) = 0
    · rw [e, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (rate_nn ep _)
    obtain ⟨d, g⟩ : ε ≤ s-t ∧ ‖value u (tx t y)‖ ≤ B / (s-t) :=
      (good _ (use e)).2.resolve_left (fun h => e (by unfold f; rw [h, dotProduct_zero]))
    change ε ^ 3 * ‖L (E ε _) _‖ ≤ _
    change 0 < ε at ep
    refine (mul_le_mul_of_nonneg_left (L.le_opNorm₂ _ _) (by positivity)).trans ?_
    rw [rate, ite_eq_left d, fee_eq ep, mul_assoc (Real.sqrt ε),
      ← mul_assoc (fee ε), mul_left_comm (fee ε)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (price _) (norm_nonneg _)) g (norm_nonneg _) (by positivity))
      (Real.sqrt_nonneg _)).trans ?_
    exact le_of_eq (by ring)

lemma regular_axis (axis : ∀ t ∈ K, Sm (spindle g a) t ∧ Distr.Smooth u (spindle g a t)) :
    Tendsto (fun ε => dotPair u (E ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨T, hi⟩ := v.compact.bddAbove
  let s := T+1
  let cost (t : ℝ) (x : X) := ‖value u x‖*(s-t)
  let arg (p : X × ℝ) := p.1 + spindle g a p.2
  obtain ⟨C, hC⟩ := v.compact.exists_bound_of_continuousOn
    (f := fun t => cost t (spindle g a t)) (fun t ht => by
      obtain ⟨i, w⟩ := axis t ht
      exact (((w.sm_value.comp i).cd.continuousAt.norm).mul
        (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
  let B := |C|+1
  have near : ∀ᶠ x in 𝓝 0, ∀ t ∈ K, Distr.Smooth u (arg (x, t)) ∧ cost t (arg (x, t)) < B := by
    refine v.compact.eventually_forall_of_forall_eventually fun t ht => ?_
    obtain ⟨i, w⟩ := axis t ht
    have d : Tendsto arg (𝓝 (0, t)) (𝓝 (spindle g a t)) := by
      simpa using ((continuousAt_fst (p := ((0:X), t))).tendsto.add
        (i.cd.continuousAt.tendsto.comp continuousAt_snd))
    have b : cost t (spindle g a t) < B :=
      (le_abs_self _).trans_lt ((hC t ht).trans_lt
        ((le_abs_self C).trans_lt (lt_add_one _)))
    exact (d.eventually w.eventually).and
      (((w.sm_value.cd.continuousAt.norm.tendsto.comp d).mul
        (tendsto_const_nhds.sub continuousAt_snd)).eventually (gt_mem_nhds b))
  obtain ⟨d, pos, e⟩ := Metric.eventually_nhds_iff.mp near
  refine v.far (s := s) (B := B) (by unfold B; positivity) ?_
  filter_upwards [v.supp, Ioo_mem_nhdsGT pos, Ioo_mem_nhdsGT zero_lt_one] with ε sup ed e1 x hx
  obtain ⟨t, small⟩ := sup x hx
  have lt : ε < s - x 0 := by unfold s; linarith only [hi t, e1.2]
  have h := e (show dist (awry g a x) 0 < d by rw [dist_zero_right]; exact small.trans_lt ed.2)
    (x 0) t
  rw [show arg (awry g a x, x 0) = x from sub_add_cancel ..] at h
  exact ⟨h.1, .inr ⟨lt.le, (le_div_iff₀ (e1.1.trans lt)).mpr h.2.le⟩⟩

lemma mul {f : ℝ → X → ℝ} (cf : ∀ ε, ContDiff ℝ ∞ (f ε)) (bound : ∀ ε x, ‖f ε x‖ ≤ 1) :
    Vapor K g a (fun ε x => f ε x • E ε x) where
  compact := v.compact
  test := v.test.mono fun _ t => t.smul_left
    (fun _ _ => .of_forall fun _ => (cf _).contDiffAt)
  supp := v.supp.mono fun _ h _ hx => h _ (tsupport_smul_subset_right _ _ hx)
  bound := by
    obtain ⟨B, pos, b⟩ := v.bound
    refine ⟨_, pos, ?_⟩
    filter_upwards [b, self_mem_nhdsWithin] with ε h p x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (bound _ _)) (fee_pos p).le).trans (h x)

end Vapor

lemma focal_pair' [Tracks] [Cal.SiteCore] [WaveSmoothAPI] [FinitePropagation]
    (p : Terrain b) {s : Study} (h : s.Fits b y) (dy : 0 < y.1)
    {f g : X → G} (hf : Test f s.patch) (hg : Test g univ)
    {c : ℝ} (eq : ∀ x, f x = c • g (focal y x)) :
    y.1 ^ 3 * dotPair (s.W b y) f = c * dotPair (b.testerR y.2) g := by
  have wk := (p.testing.R (p.geom.O_recv h.base)).weak
  rw [dotPair_congr (fun _ => h.zsame p dy) (fun _ _ => pullWeak dy.ne' (wk _)) hf]
  exact focal_pair dy wk (hf.mono (subset_univ _)) hg eq

namespace Vapor
open scoped SmoothBranching.Ultra.Grow

variable [Tracks] [Cal.SiteCore] [WaveSmoothAPI] [FinitePropagation] {z : Sky}

lemma terminal (p : Terrain b) (v : Vapor K g a E) (j : VaporJets E)
    {s : Study} (h : s.Bubble b (0, z)) {M : ℝ} (pos : 0 < M)
    {ψ : X → ℝ} (test : Test ψ s.patch) :
    Tendsto (fun ε => dotPair (b.testerR z)
      (fun x => ψ (reverse (M*ε, z) x) • E ε x)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_iff_near.mpr fun ε he => ?_
  have ep : Ev (0 < ε) := he.ev self_mem_nhdsWithin
  have e0 := he.mono nhdsWithin_le_nhds
  let y : Hy Zoom := (M*ε, z)
  have ny : Near (𝓝 (0, z)) y :=
    e0.map (by simpa using (((continuous_const (y := M)).mul continuous_id').prodMk
      (continuous_const (y := z))).tendsto (0:ℝ))
  let f : Hy (X → G) := fun x => ψ x • fee ε • E ε (focal y x)
  have bt : BTest f s.patch := by
    refine (BTest.of_compact test.compact (.of_forall ?_) ?_).mono test.support
    · intro i x hx
      apply subset_tsupport
      intro e
      exact hx (by simp [f, e])
    intro x _
    simpa only [one_mul] using! test.sm.cb.smul (j ε he z.1 M x)
  have cost := DB.dot_btest (fun _ hx => (h.param hx).db ny) bt
  let l : Hy (X → G) := fun x => ψ (reverse y x) • E ε x
  have e : Ev (dotPair (b.testerR z) l =
      M^3 * Real.sqrt ε * dotPair (s.W b y) f) := by
    filter_upwards [ny.ev h, ep, bt.ev, he.ev v.test] with i fits posE tf tl
    have d : 0 < y.1 := mul_pos pos posE
    have tl' : Test l univ :=
      tl.smul_left fun _ _ => .of_forall fun _ => (test.cd.comp (rev_cd y)).contDiffAt
    apply mul_left_cancel₀ (fee_pos posE).ne'
    have cv := focal_pair' p fits d tf tl' (c := fee ε)
      (fun x => by simp only [f, l, revf d.ne', smul_comm (ψ x)])
    change _ = fee ε * dotPair (b.testerR z) l at cv
    rw [← cv]
    rw [show y.1 ^ 3 = M^3 * (Real.sqrt ε * fee ε) from
      by rw [← fee_eq posE, ← mul_pow]]
    ring
  have sq : Near (𝓝 0) (Real.sqrt ε) :=
    e0.map (by simpa using Real.continuous_sqrt.tendsto 0)
  apply near_zero_iff.mpr
  change dotPair (b.testerR z) l ≺ 1
  ugrow [e, cost, near_zero_iff.mp sq]

end Vapor

lemma cutoff01 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {S U : Set P}
    (c : IsCompact S) (h : ∀ x ∈ S, U ∈ 𝓝 x) :
    ∃ ψ : P → ℝ, Test ψ U ∧ (∀ x, ψ x ∈ Icc 0 1) ∧ ∀ x ∈ S, ψ =ᶠ[𝓝 x] 1 := by
  obtain ⟨f, t, e⟩ := exists_cutoff c h
  refine ⟨Real.smoothTransition ∘ f, t.of_map (fun _ g => by simp [g])
    (fun _ _ => (Real.smoothTransition.contDiff.comp t.cd).contDiffAt),
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx => ?_⟩
  filter_upwards [e x hx] with y g using by simp [g]

lemma cutoff_pt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {x : P} {U : Set P} (h : U ∈ 𝓝 x) :
    ∃ ψ : P → ℝ, Test ψ U ∧ (∀ x, ψ x ∈ Icc 0 1) ∧ ψ =ᶠ[𝓝 x] 1 := by
  simpa only [mem_singleton_iff, forall_eq] using
    cutoff01 (isCompact_singleton (x := x)) (fun _ e => (mem_singleton_iff.mp e).symm ▸ h)

namespace Vapor

variable [Tracks] [Cal.SiteCore] [WaveSmoothAPI] [FinitePropagation] {z : Sky}

lemma self (p : Terrain b) (v : Vapor K b.g a E) (j : VaporJets E)
    (hz : z ∈ b.O) (ez : z.1 = spindle b.g a z.t)
    {L : ℝ} (len : 0 ≤ L)
    (lip : ∀ t ∈ K, ‖spindle b.g a t - spindle b.g a z.t‖ ≤ L * |z.t - t|)
    {r B : ℝ} (pos : 0 < r)
    (cone : ∀ x : X, x 0 ∈ K → 0 < z.t - x 0 →
      ‖awry b.g a x‖ ≤ r * (z.t - x 0) →
      Distr.Smooth (b.testerR z) x ∧ ‖value (b.testerR z) x‖ ≤ B / (z.t - x 0)) :
    Tendsto (fun ε => dotPair (b.testerR z) (E ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s, h⟩ : ∃ s : Study, s.Bubble b (0, z) := p.study hz
  obtain ⟨ψ, test, bound, e⟩ := cutoff_pt (Torus.patch_open.mem_nhds h.patch₀)
  obtain ⟨d, hd, g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e.eventuallyEq_nhds
  let C := max 1 (1/r)
  let M := (1 + L*C)/d
  have mc : 1 ≤ C := le_max_left ..
  have mp : 0 < M := by
    have : 0 ≤ C := zero_le_one.trans mc
    unfold M
    positivity
  let R (ε : ℝ) := reverse (M*ε, z)
  let low (ε : ℝ) (x : X) := 1 - ψ (R ε x)
  have sep {ε x} (ep : 0 < ε) (t : x 0 ∈ K) (sm : ‖awry b.g a x‖ ≤ ε)
      (hx : x ∈ tsupport (low ε)) : C*ε < |z.t-x 0| := by
    by_contra! tiny
    have sh : ‖x-z.1‖ ≤ (1+L*C)*ε := by
      rw [ez, add_mul, one_mul, mul_assoc]
      exact (norm_sub_le_norm_sub_add_norm_sub x (spindle b.g a (x 0)) _).trans
        (add_le_add sm ((lip _ t).trans (mul_le_mul_of_nonneg_left tiny len)))
    have ball : R ε x ∈ Metric.closedBall 0 d := by
      rw [mem_closedBall_zero_iff]
      change ‖(M*ε)⁻¹ • (x-z.1)‖ ≤ d
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (mul_pos mp ep),
        inv_mul_le_iff₀ (mul_pos mp ep), mul_right_comm,
        show M*d = 1+L*C from div_mul_cancel₀ _ hd.ne']
      exact sh
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    filter_upwards [(rev_cd _).continuous.continuousAt.eventually (g ball)] with y j
    exact sub_eq_zero.mpr j.symm
  have lo : Vapor K b.g a (fun ε x => low ε x • E ε x) := by
    refine v.mul (fun _ => contDiff_const.sub (test.cd.comp (rev_cd _))) ?_
    intro ε x
    have u := bound (R ε x)
    unfold low
    rw [Real.norm_of_nonneg (sub_nonneg.mpr u.2)]
    exact sub_le_self _ u.1
  have mem := p.geom.O_recv hz
  have far : Tendsto (fun ε => dotPair (b.testerR z) (fun x => low ε x • E ε x))
      (𝓝[>] 0) (𝓝 0) := by
    refine lo.far (s := z.t) (abs_nonneg B) ?_
    filter_upwards [self_mem_nhdsWithin, lo.supp] with ε ep sup x hx
    obtain ⟨t, sm⟩ := sup x hx
    by_cases future : z.t < x 0
    · have ze := p.testing.R_future mem future
      have sm0 : Sm (0 : X → G) x := .const 0
      exact ⟨ze.smooth sm0.smooth, .inl (ze.value_eq sm0)⟩
    have gap := sep ep t sm (tsupport_smul_subset_left _ _ hx)
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp future))] at gap
    have le := (one_mul ε).symm.trans_le
      ((mul_le_mul_of_nonneg_right mc (show 0 < ε from ep).le).trans gap.le)
    have dt := (show 0 < ε from ep).trans_le le
    have k := (max_le_iff.mp ((le_div_iff₀ ep).mpr gap.le)).2
    have we := sm.trans (show ε ≤ r * (z.t - x 0) from by
      simpa [mul_comm] using (div_le_div_iff₀ pos ep).mp k)
    obtain ⟨smooth, hi⟩ := cone x t dt we
    exact ⟨smooth, .inr ⟨le, hi.trans (div_le_div_of_nonneg_right (le_abs_self _) dt.le)⟩⟩
  have cont : ContinuousTest (dotPair (b.testerR z)) univ :=
    (continuousTest_pair (fun _ _ => (p.testing.R mem).weak _)).preclm
      isOpen_univ dotDual.toContinuousLinearMap
  have plus := far.add (v.terminal p j h mp test)
  rw [add_zero] at plus
  refine plus.congr' ?_
  filter_upwards [lo.test, v.test] with ε t t'
  refine ((cont.add t (t'.smul_left (fun _ _ =>
    .of_forall fun _ => (test.cd.comp (rev_cd (M*ε, z))).contDiffAt))).symm).trans
      (congrArg _ (funext fun x => ?_))
  change (1-ψ (R ε x)) • E ε x + ψ (R ε x) • E ε x = E ε x
  rw [sub_smul, one_smul, sub_add_cancel]

end Vapor

def Suppresses (u : Sq (X → G)) (g : Met) (a : Node) (I : Set ℝ) :=
  ∀ ⦃K E⦄, Vapor K g a E → VaporJets E → K ⊆ I →
    Tendsto (fun ε => dotPair u (E ε)) (𝓝[>] 0) (𝓝 0)

lemma Suppresses.mono {I J} (h : Suppresses u g a I) (sub : J ⊆ I) : Suppresses u g a J :=
  fun _ _ v j s => h v j (s.trans sub)

lemma suppresses_smooth {I}
    (axis : ∀ t ∈ I, Sm (spindle g a) t ∧ Distr.Smooth u (spindle g a t)) :
    Suppresses u g a I :=
  fun _ _ v _ sub => v.regular_axis fun _ ht => axis _ (sub ht)

lemma Microscope.Pin.suppresses [Tracks] [Cal.SiteCore] [WaveSmoothAPI]
    [FinitePropagation] [Propagation] {z} (pin : Pin b a z) (p : Terrain b) :
    ∃ I ∈ 𝓝 a.time, ∀ᶠ w in 𝓝 z, w.1 = spindle b.g a w.t →
      Suppresses (b.testerR w) b.g a I := by
  obtain ⟨_, u, _, i, B, r, pos, g⟩ := pin.cone p
  obtain ⟨L, I, h, l⟩ := ((spindle_sm pin.good).cd.of_le (by decide)).exists_lipschitzOnWith
  refine ⟨_, inter_mem i h, ?_⟩
  rw [← pin.time] at h
  filter_upwards [u, time_cd.continuous.continuousAt.eventually h,
    p.zone.isOpen.eventually_mem pin.mem] with w hw t mem ez K E v j sub
  refine v.self p j mem ez L.coe_nonneg ?_ (B := B) pos
    (fun x hx => g _ hw ez x (sub hx).1)
  intro s hs
  rw [← dist_eq_norm, ← Real.dist_eq, dist_comm w.t]
  exact l.dist_le_mul _ (sub hs).2 _ t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
