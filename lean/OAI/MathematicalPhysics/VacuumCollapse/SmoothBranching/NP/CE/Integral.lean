module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Slice
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral inequalities on a normalized slice

Tools for the conormal energy argument. For divergence integrals
we don't need explicit boundary integrals. For example, if a field
points strictly inwards then the map x ↦ x + t F(x) sends the domain
into itself injectively for small positive t. Comparing volumes gives
nonpositivity of the integral. Such maps will also furnish slicing
directions used in a Sobolev estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions

open Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open MeasureTheory

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {s : Set X} {u : Set Y}
  {f : X → Y → ℝ}

lemma slice_cont (hf : ContinuousOn (Function.uncurry f) (s ×ˢ u)) {x} (hx : x ∈ s) :
    ContinuousOn (f x) u :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hx, h⟩)

lemma integrate_cont [MeasureSpace Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]
    (hs : IsCompact s) (hu : IsCompact u)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ u)) :
    ContinuousOn (fun x => ∫ y in u, f x y) s := by
  obtain ⟨C, hC⟩ := (hs.prod hu).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun _ hx => (slice_cont hf hx).aestronglyMeasurable hu.measurableSet)
    (fun _ hx => (ae_restrict_mem hu.measurableSet).mono fun y hy => hC (_, y) ⟨hx, hy⟩)
    (integrableOn_const hu.measure_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem hu.measurableSet] with y hy
  exact hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h, hy⟩)

end

abbrev Space := V 3

def detJ (F : Space → Space) (x : Space) := (jacmat F x).det

lemma detJ_eq (F x) : (fderiv ℝ F x).det = detJ F x := by
  rw [← matCL_jacmat]
  exact LinearMap.det_toLin' _

lemma cont_detJ {F : Space → Space} {x} (h : ContDiffAt ℝ 1 F x) : ContinuousAt (detJ F) x :=
  ((h.jacmat (r := 0) (by simp)).matrix_det).continuousAt

structure Transport (s u : Set Space) (F : Space → Space) : Prop where
  cd (x) : x ∈ s → ContDiffAt ℝ 1 F x
  inj : InjOn F s
  maps : MapsTo F s u

lemma Transport.le {s u : Set Space} {F : Space → Space} {g : Space → ℝ}
    (h : Transport s u F) (hs : MeasurableSet s)
    (hg : IntegrableOn g u) (hn : ∀ x ∈ u, 0 ≤ g x) (hu : MeasurableSet u) :
    ∫ x in s, |detJ F x| * g (F x) ≤ ∫ x in u, g x := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs (fun x hx =>
    ((h.cd x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt) h.inj g
  simp only [detJ_eq, smul_eq_mul] at he
  rw [← he]
  exact setIntegral_mono_set hg ((ae_restrict_mem hu).mono hn)
    (Eventually.of_forall (fun _ hx => h.maps.image_subset hx))

def div (F : Space → Space) (x : Space) := (jacmat F x).trace

lemma div_eq {F : Space → Space} {x} (h : DifferentiableAt ℝ F x) :
    div F x = ∑ i, pd i (fun y => F y i) x := by
  simp only [div, pd_apply h]
  rfl

lemma cont_div {F : Space → Space} {x} (h : ContDiffAt ℝ 1 F x) : ContinuousAt (div F) x :=
  (h.jacmat (r := 0) (by simp)).continuousAt.matrix_trace

def step (F : Space → Space) (t : ℝ) (v x : Space) := x + t • (F x + v)

lemma jac_step {F : Space → Space} {x} (h : DifferentiableAt ℝ F x) (t v) :
    jacmat (step F t v) x = 1 + t • jacmat F x := by
  rw [← jacmat_id (z := x)]
  ext i j
  change pd j ((id : Space → Space) + t • (fun y => F y + v)) x i = pd j id x i + t • pd j F x i
  rw [pd_add differentiableAt_id ((h.add_const v).const_smul t), pd_const_smul, pd_add_const]
  rfl

def det₂ (M : Mat 3 3) := (1 + M).det - 1 - M.trace - M.det

lemma det_expand (M : Mat 3 3) (t : ℝ) :
    (1 + t • M).det = 1 + t * (M.trace + t * det₂ M + t^2 * M.det) := by
  simp [det₂, Matrix.det_fin_three, Matrix.trace_fin_three]
  ring

namespace Chamber

structure Field (c : Chamber) (F : Space → Space) : Prop where
  cd (x) : x ∈ c.Ω → ContDiffAt ℝ 1 F x

structure Inward (c : Chamber) (F : Space → Space) : Prop extends Field c F where
  outer (x) : rad x = c.high → x ⬝ᵥ F x < 0
  inner (x) : rad x = c.low → 0 < x ⬝ᵥ F x

variable {c : Chamber} {F : Space → Space}

namespace Field

lemma diff (h : Field c F) {x} (hx : x ∈ c.Ω) : DifferentiableAt ℝ F x :=
  (h.cd x hx).differentiableAt one_ne_zero

lemma div_cont (h : Field c F) : ContinuousOn (div F) c.Ω :=
  fun _ hx => (cont_div (h.cd _ hx)).continuousWithinAt

lemma eventually_inj (h : Field c F) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, InjOn (step F t v) c.Ω := by
  have hl : LocallyLipschitzOn c.Ω F := by
    intro x hx
    obtain ⟨K, t, ht, hl⟩ := (h.cd x hx).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact c.compact
  have e : ∀ᶠ t in 𝓝 (0:ℝ), ‖t‖ * (K:ℝ) < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
  filter_upwards [e] with t ht v x hx y hy he
  by_contra hn
  have hxy : x - y = t • (F y - F x) := by
    rw [← add_sub_add_right_eq_sub (F y) (F x) v, smul_sub, sub_eq_sub_iff_add_eq_add]
    exact he.trans (add_comm ..)
  apply lt_irrefl (dist y x)
  calc
    _ = ‖t‖ * dist (F y) (F x) := by rw [dist_comm, dist_eq_norm, hxy, norm_smul, dist_eq_norm]
    _ ≤ ‖t‖ * (K * dist y x) := by gcongr; exact hK.dist_le_mul y hy x hx
    _ < _ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (dist_pos.mpr (Ne.symm hn)) ht

lemma eventually_det (h : Field c F) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v x, x ∈ c.Ω → 1/2 < detJ (step F t v) x := by
  refine eventually_iff_near.mpr fun t ht => ev_forall.mpr fun v =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨_, hy, hn⟩ := c.compact.exists_near hx
  have hj := hn.map_nhds ((h.cd _ hy).jacmat (r := 0) (by simp)).continuousAt
  have hd := ((Near.const 1).add (ht.smul hj)).map_nhds continuousAt_id.matrix_det
  filter_upwards [hx, (Near.const (1/2)).ev_lt hd (by norm_num)] with _ hx hd
  rwa [detJ, jac_step (h.diff hx)]

end Field

lemma rad_sq_step (x w : Space) (t : ℝ) :
    rad (x + t • w)^2 = rad x ^ 2 + t * (2 * (x ⬝ᵥ w) + t * rad w ^ 2) := by
  simp only [rad_sq, add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm w x]; ring

namespace Inward

lemma maps (h : Inward c F) {t : Hy ℝ} {x v : Hy Space}
    (nt : Near (𝓝 0) t) (nv : Near (𝓝 0) v) (ht : Ev (0 ≤ t)) (hx : Ev (x ∈ c.Ω)) :
    Ev (step F t v x ∈ c.Ω) := by
  obtain ⟨y, hy, hn⟩ := c.compact.exists_near hx
  have hw : Near (𝓝 (F y)) (F x + v) := by
    simpa using (hn.map_nhds (h.cd _ hy).continuousAt).add nv
  have hr : Near (𝓝 (rad y)) (rad (step F t v x)) := by
    simpa [step] using (hn.add (nt.smul hw)).map_nhds continuous_rad.continuousAt
  let q : Hy ℝ := 2 * (x ⬝ᵥ (F x + v)) + t * rad (F x + v)^2
  have nq : Near (𝓝 (2 * (y ⬝ᵥ F y))) q := by
    simpa only [zero_mul, add_zero] using ((Near.const 2).mul ((hn.prodMk hw).map_nhds
      (continuousAt_fst.dotProduct continuousAt_snd))).add
      (nt.mul ((hw.map_nhds continuous_rad.continuousAt).pow 2))
  change Ev (_ ≤ _ ∧ _ ≤ _)
  rw [ev_and]
  constructor
  · rcases hy.1.lt_or_eq with hy | hy
    · exact ((Near.const _).ev_lt hr hy).mono fun h => h.le
    filter_upwards [hx, ht, nq.ev_pos (mul_pos (by norm_num) (h.inner _ hy.symm))]
      with _ hx ht hq
    refine hx.1.trans (le_of_sq_le_sq ?_ (rad_nonneg _))
    rw [step, rad_sq_step]
    exact le_add_of_nonneg_right (mul_nonneg ht hq.le)
  · rcases hy.2.lt_or_eq with hy | hy
    · exact (hr.ev_lt (Near.const _) hy).mono fun h => h.le
    have neg := nq.ev_lt (Near.const 0) (mul_neg_of_pos_of_neg (by norm_num) (h.outer _ hy))
    filter_upwards [hx, ht, neg] with _ hx ht hq
    refine le_trans ?_ hx.2
    refine le_of_sq_le_sq ?_ (rad_nonneg _)
    rw [step, rad_sq_step]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hq.le)

lemma moves (h : Inward c F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖v‖ ≤ δ → ∀ t ∈ Icc 0 δ,
      Transport c.Ω c.Ω (step F t v) ∧ ∀ x ∈ c.Ω, 1/2 < detJ (step F t v) x := by
  have e : ∀ᶠ p : ℝ × Space in 𝓝 (0, 0), 0 ≤ p.1 →
      Transport c.Ω c.Ω (step F p.1 p.2) ∧ ∀ x ∈ c.Ω, 1/2 < detJ (step F p.1 p.2) x := by
    refine eventually_iff_near.mpr fun p np => ev_imp.mpr fun ht => ?_
    have hm : Ev (∀ x, x ∈ c.Ω → step F p.1 p.2 x ∈ c.Ω) :=
      ev_forall.mpr fun _ => ev_imp.mpr (h.maps np.fst np.snd ht)
    filter_upwards [hm, np.fst.ev h.toField.eventually_inj, np.fst.ev h.toField.eventually_det]
      with _ hm hi hd
    exact ⟨⟨fun _ hx => contDiffAt_id.add
      ((contDiffAt_const (c := p.1)).smul ((h.cd _ hx).add (contDiffAt_const (c := p.2)))),
      hi _, fun {x} => hm x⟩, hd _⟩
  obtain ⟨δ, hδ, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
  refine ⟨δ, hδ, fun v hv t ht => @he (t, v) ?_ ht.1⟩
  simpa [Prod.dist_eq, abs_of_nonneg ht.1, hv] using ht.2

lemma integral_div (h : Inward c F) : ∫ x in c.Ω, div F x ≤ 0 := by
  obtain ⟨δ, hδ, hm⟩ := h.moves
  let g (t : ℝ) x := div F x + t * det₂ (jacmat F x) + t ^ 2 * detJ F x
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 δ ×ˢ c.Ω) := by
    intro p hp
    have hj := ((h.cd _ hp.2).jacmat (r := 0) (by simp)).continuousAt.comp
      (continuousAt_snd (p := p))
    have h₂ := (((continuousAt_const (y := 1)).add hj).matrix_det.sub
      (continuousAt_const (y := 1))).sub hj.matrix_trace |>.sub hj.matrix_det
    exact ((hj.matrix_trace.add (continuousAt_fst.mul h₂)).add
      ((continuousAt_fst.pow 2).mul hj.matrix_det)).continuousWithinAt
  have hl := integrate_cont isCompact_Icc c.compact hg _ (left_mem_Icc.mpr hδ.le)
  have eq : g 0 = div F := by ext; simp [g]
  rw [← eq]
  apply le_of_tendsto (hl.tendsto.mono_left (nhdsWithin_le_of_mem
    (Icc_mem_nhdsGT hδ)))
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  obtain ⟨hm, hd⟩ := hm 0 (by simpa using hδ.le) t (Ioc_subset_Icc_self ht)
  have hi : IntegrableOn (fun _ => (1 : ℝ)) c.Ω := integrableOn_const c.compact.measure_lt_top.ne
  have hl := hm.le c.meas hi (fun _ _ => zero_le_one) c.meas
  have he : EqOn (fun x => |detJ (step F t 0) x| * 1) (fun x => 1 + t * g t x) c.Ω := by
    intro x hx
    dsimp only
    rw [mul_one, abs_of_pos ((by norm_num : (0:ℝ)<1/2).trans (hd x hx)), detJ,
      jac_step (h.toField.diff hx), det_expand]
    rfl
  have hi' := (slice_cont hg (Ioc_subset_Icc_self ht)).integrableOn_compact
    (μ := volume) c.compact
  rw [setIntegral_congr_fun c.meas he, integral_add hi (hi'.const_mul t),
    integral_const_mul, add_le_iff_nonpos_right] at hl
  exact nonpos_of_mul_nonpos_right hl ht.1

end Inward

/-- Inward field with normalized radial flux on both boundaries. -/
def push : Chamber → Space → Space
  | .vertex, x => -x
  | .tail a, x =>
    ((1 - 2 * ((rad x - (tail a).low) / ((tail a).high - (tail a).low))) / (rad x)^2) • x

lemma field_push (c : Chamber) : Field c c.push := by
  constructor
  intro x hx
  cases c with
  | vertex => exact contDiffAt_id.neg
  | tail a =>
    have hr := tail_nonzero hx
    have hd := contDiffAt_rad (k := 1) hr
    have hf := (contDiffAt_const (c := 1)).sub ((contDiffAt_const (c := 2)).mul
      ((hd.sub (contDiffAt_const (c := (tail a).low))).div_const ((tail a).high - (tail a).low)))
    exact (hf.div (hd.pow 2) (pow_ne_zero _ (rad_pos_iff.mpr hr).ne')).smul contDiffAt_id

lemma outer_push (hc : c.Valid) {x} (hx : rad x = c.high) : x ⬝ᵥ c.push x = -1 := by
  cases c with
  | vertex => rw [push, dotProduct_neg, ← rad_sq, hx, high, one_pow]
  | tail a =>
    rw [push, dotProduct_smul, smul_eq_mul, ← rad_sq, hx,
      div_self (sub_ne_zero.mpr hc.low_high.ne'),
      div_mul_cancel₀ _ (pow_ne_zero _ hc.high_pos.ne')]
    norm_num

lemma inner_push {x} (hx : rad x = c.low) : x ⬝ᵥ c.push x = 1 := by
  cases c with
  | vertex => rw [low] at hx; linarith [rad_nonneg x]
  | tail a =>
    rw [push, dotProduct_smul, smul_eq_mul, ← rad_sq, hx,
      div_mul_cancel₀ _ (pow_ne_zero _ (low_ne _))]
    simp

lemma inward_push (hc : c.Valid) : Inward c c.push where
  toField := c.field_push
  outer x hx := by rw [outer_push hc hx]; norm_num
  inner x hx := by rw [inner_push hx]; norm_num

def area (c : Chamber) := -(∫ x in c.Ω, div c.push x)

lemma area_nonneg (hc : c.Valid) : 0 ≤ c.area :=
  neg_nonneg.mpr (inward_push hc).integral_div

/-- Divergence bound from boundary flux bounds (using `x` or `-x`
as the outward normal). -/
lemma Field.flux (hc : c.Valid) (hf : Field c F) {B : ℝ}
    (outer : ∀ x, rad x = c.high → x ⬝ᵥ F x ≤ B)
    (inner : ∀ x, rad x = c.low → -(x ⬝ᵥ F x) ≤ B) :
    ∫ x in c.Ω, div F x ≤ B * c.area := by
  have lt : Tendsto (fun b => b) (𝓝[>] B) (𝓝 B) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (lt.mul_const c.area) ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : B < b)
  have h : Inward c (F + b • c.push) := by
    refine ⟨⟨fun x hx => (hf.cd x hx).add
      ((contDiffAt_const (c := b)).smul (c.field_push.cd x hx))⟩, ?_, ?_⟩
    · intro x hx
      rw [Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul, outer_push hc hx, smul_eq_mul]
      linarith [outer x hx]
    · intro x hx
      rw [Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul, inner_push hx, smul_eq_mul]
      linarith [inner x hx]
  have he : EqOn (div (F + b • c.push)) (fun x => div F x + b * div c.push x) c.Ω := by
    intro x hx
    have hj : jacmat (F + b • c.push) x = jacmat F x + b • jacmat c.push x := by
      ext i j
      change pd j (F + b • c.push) x i = _
      rw [pd_add (hf.diff hx) ((c.field_push.diff hx).const_smul b), pd_const_smul]
      rfl
    simp [div, hj]
  have hi := h.integral_div
  rw [setIntegral_congr_fun c.meas he, integral_add
    (hf.div_cont.integrableOn_compact c.compact)
    ((c.field_push.div_cont.integrableOn_compact c.compact).const_mul b), integral_const_mul] at hi
  rw [area, mul_neg]
  linarith

end Chamber

lemma div_smul {F : Space → Space} {g : Space → ℝ} {x}
    (h : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ g x) :
    div (fun y => g y • F y) x = g x * div F x + fderiv ℝ g x (F x) := by
  change div (g • F) _ = _
  rw [div_eq (hg.smul h), div_eq h, ← grad_dot, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pd i (fun y => g y * F y i) _ = _
  rw [pd_fun_mul hg (differentiableAt_pi.mp h i), grad]
  ring

lemma div_id (x) : div (fun y => y) x = 3 := by
  change (jacmat id x).trace = 3
  rw [jacmat_id, Matrix.trace_one]
  norm_num

namespace Chamber

/-- A field with positive divergence and no outward flux except on
the characteristic wall. -/
def anchor : Chamber → Space → Space
  | .vertex, x => x
  | .tail a, x => (1 - (tail a).high ^ 3 / rad x ^ 3) • x

lemma field_anchor (c : Chamber) : Field c c.anchor := by
  constructor
  intro x hx
  cases c with
  | vertex => exact contDiffAt_id
  | tail a =>
    have h := tail_nonzero hx
    have hd := (contDiffAt_const (c := (tail a).high ^ 3)).div ((contDiffAt_rad (k := 1) h).pow 3)
      (pow_ne_zero _ (rad_pos_iff.mpr h).ne')
    exact ((contDiffAt_const (c := 1)).sub hd).smul contDiffAt_id

variable {c : Chamber}

lemma div_anchor {x} (hx : x ∈ c.Ω) : div c.anchor x = 3 := by
  cases c with
  | vertex => exact div_id x
  | tail a =>
    let K := (tail a).high ^ 3
    let g (r : ℝ) := 1 - K / r ^ 3
    have h := tail_nonzero hx
    have hn := (rad_pos_iff.mpr h).ne'
    have hd := (hasDerivAt_const (rad x) (1:ℝ)).sub
      ((hasDerivAt_const _ K).div (hasDerivAt_pow 3 _) (pow_ne_zero _ hn))
    have hr := (contDiffAt_rad (k := 1) h).differentiableAt one_ne_zero
    have hd' : HasDerivAt g _ (rad x) := hd
    change div (fun y => (g ∘ rad) y • y) x = _
    rw [div_smul (F := fun y => y) differentiableAt_id (hd'.differentiableAt.comp x hr), div_id,
      (hd'.hasFDerivAt.comp x hr.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ← grad_dot (φ := rad), grad_rad h, dir_dot]
    simp [g]
    field_simp
    ring

lemma anchor_side (hc : c.Valid) {x} (hx : rad x = c.high ∨ rad x = c.low)
    (hne : rad x ≠ c.rim) : c.anchor x = 0 := by
  cases c with
  | vertex =>
    rcases hx with hx | hx
    · contradiction
    · rw [low] at hx; linarith [rad_nonneg x]
  | tail a =>
    have hx := hx.resolve_right hne
    rw [anchor, hx, div_self (pow_ne_zero _ hc.high_pos.ne'), sub_self, zero_smul]

lemma poincare (hc : c.Valid) {f : Space → ℝ}
    (hf : ∀ x ∈ c.Ω, ContDiffAt ℝ 1 f x)
    {B : ℝ} (hb : 0 ≤ B) (ht : ∀ x, rad x = c.rim → f x ^ 2 * |x ⬝ᵥ c.anchor x| ≤ B) :
    ∫ x in c.Ω, f x ^ 2 ≤ B * c.area + ∫ x in c.Ω, (fderiv ℝ f x (c.anchor x)) ^ 2 := by
  let F x := f x ^ 2 • c.anchor x
  have hF : Field c F :=
    ⟨fun x hx => ((hf x hx).pow 2).smul (c.field_anchor.cd x hx)⟩
  have hi x (hx : rad x = c.high ∨ rad x = c.low) : |x ⬝ᵥ F x| ≤ B := by
    unfold F
    by_cases he : rad x = c.rim
    · rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact ht x he
    · simpa [anchor_side hc hx he]
  have hflux := hF.flux hc (fun x hx => (le_abs_self _).trans (hi x (.inl hx)))
    (fun x hx => (neg_le_abs _).trans (hi x (.inr hx)))
  have hg : ContinuousOn (fun x => (fderiv ℝ f x (c.anchor x)) ^ 2) c.Ω :=
    fun x hx => (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
      (c.field_anchor.diff hx).continuousAt).pow 2 |>.continuousWithinAt
  have hf' : ContinuousOn (fun x => f x ^ 2) c.Ω :=
    fun x hx => ((hf x hx).continuousAt.pow _).continuousWithinAt
  have hs := integral_add (hF.div_cont.integrableOn_compact c.compact (μ := volume))
    (hg.integrableOn_compact c.compact)
  refine le_trans ?_ (hs.le.trans (by gcongr))
  refine setIntegral_mono_on (hf'.integrableOn_compact c.compact)
    ((hF.div_cont.add hg).integrableOn_compact c.compact) c.meas ?_
  intro x hx
  have hd := (hf x hx).differentiableAt one_ne_zero
  unfold F
  rw [div_smul (g := fun x => f x ^ 2) (c.field_anchor.diff hx) (hd.pow 2),
    div_anchor hx, fderiv_fun_pow _ hd]
  simp
  nlinarith [sq_nonneg (f x + fderiv ℝ f x (c.anchor x))]

end Chamber

/-! ## Compact integral estimates in the ultrapower -/

lemma lower {a b c : Hy ℝ} (h : b ≲ c) (ha : Ev (0 ≤ a)) (hab : Ev (a ≤ b)) : a ≲ c :=
  (Bound.of_le ha hab).trans h

lemma coeff {a b c : Hy ℝ} (ha : a ≲ 1) (hb : b ≲ c) : a * b ≲ c := by
  simpa using ha.mul hb

section

variable {X : Type} [MetricSpace X] [MeasureSpace X]

/-- Internal nonnegative continuous function with integral bounded up to
a constant. -/
structure Mass (K : Set X) (s : Hy ℝ) (f : Hy (X → ℝ)) : Prop where
  compact : IsCompact K
  cont : Ev (ContinuousOn f K)
  pos : Ev (∀ x ∈ K, 0 ≤ f x)
  total : (∫ x in K, f x) ≲ s

namespace Mass

variable {K : Set X} {s t : Hy ℝ} {f g : Hy (X → ℝ)}

lemma congr (hf : Mass K s f) (he : Ev (g = f)) : Mass K s g := by
  refine ⟨hf.compact, ?_, ?_, (Bound.of_ev_eq ?_).trans hf.total⟩
  · filter_upwards [he, hf.cont] with _ h hc; rwa [h]
  · filter_upwards [he, hf.pos] with _ h hp; rwa [h]
  · filter_upwards [he] with _ h; rw [h]

lemma mono (hf : Mass K s f) (h : s ≲ t) : Mass K t f :=
  ⟨hf.compact, hf.cont, hf.pos, hf.total.trans h⟩

lemma const {a : Hy ℝ} (hK : IsCompact K) (ha : Ev (0 ≤ a)) (h : a ≲ s) :
    Mass K s (fun _ => a) := by
  refine ⟨hK, .of_forall continuousOn_const, ha.mono fun ha _ _ => ha, ?_⟩
  simp only [setIntegral_const, smul_eq_mul]
  exact h.const_mul _

lemma zero (hK : IsCompact K) : Mass K s (fun _ => 0) :=
  const hK (.of_forall le_rfl) .zero

lemma mul_left {a : Hy ℝ} (hf : Mass K s f) (ha : Ev (0 ≤ a)) (h : a ≲ t) :
    Mass K (t * s) (fun x => a * f x) := by
  refine ⟨hf.compact, hf.cont.mono fun hc => continuousOn_const.mul hc, ?_, ?_⟩
  · filter_upwards [ha, hf.pos] with _ ha hf x hx using mul_nonneg ha (hf x hx)
  · simp only [integral_const_mul]
    exact h.mul hf.total

variable [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]

lemma int (hf : Mass K s f) : Ev (IntegrableOn f K) :=
  hf.cont.mono fun h => h.integrableOn_compact hf.compact

lemma add (hf : Mass K s f) (hg : Mass K s g) : Mass K s (fun x => f x + g x) := by
  refine ⟨hf.compact, ?_, ?_, (Bound.of_ev_eq ?_).trans (hf.total.add hg.total)⟩
  · filter_upwards [hf.cont, hg.cont] with _ hf hg using hf.add hg
  · filter_upwards [hf.pos, hg.pos] with _ hf hg x hx using add_nonneg (hf x hx) (hg x hx)
  · filter_upwards [hf.int, hg.int] with _ hf hg using integral_add hf hg

lemma sum {ι : Type} (T : Finset ι) {f : Hy (ι → X → ℝ)}
    (hK : IsCompact K) (hf : ∀ i, Mass K s (f i)) :
    Mass K s (fun x => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hK
  | @insert i T hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

lemma bound (hf : Mass K s f) (hc : Ev (ContinuousOn g K))
    (h : ∀ x : Hy X, Ev (x ∈ K) → g x ≲ f x) :
    (∫ x in K, g x) ≲ s := by
  obtain ⟨C, -, he⟩ := uniformizeBound (· ∈ K) g f h
  refine (Bound.of_abs_le ?_).trans (hf.total.const_mul C)
  filter_upwards [he, hc, hf.int, hf.pos] with _ he hc hi hp
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (le_abs_self _))
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hc.abs.integrableOn_compact hf.compact) (hi.const_mul C)
    hf.compact.measurableSet (fun x hx => by simpa [abs_of_nonneg (hp x hx)] using he x hx)

lemma control (hf : Mass K s f) (hc : Ev (ContinuousOn g K)) (hp : Ev (∀ x ∈ K, 0 ≤ g x))
    (h : ∀ x : Hy X, Ev (x ∈ K) → g x ≲ f x) :
    Mass K s g :=
  ⟨hf.compact, hc, hp, hf.bound hc h⟩

lemma uniform (hK : IsCompact K) (hc : Ev (ContinuousOn g K)) (hp : Ev (∀ x ∈ K, 0 ≤ g x))
    (h : ∀ x : Hy X, Ev (x ∈ K) → g x ≲ s) : Mass K s g :=
  (const hK (.of_forall (abs_nonneg _)) ((Bound.refl s).abs)).control hc hp
    (fun x hx => (h x hx).trans (abs_same _).2)

end Mass
end

section

variable {X Y : Type}
  [MetricSpace X] [MeasureSpace X] [BorelSpace X] [ProperSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]
  [MetricSpace Y] [MeasureSpace Y] [BorelSpace Y] [ProperSpace Y]
  [IsFiniteMeasureOnCompacts (volume : Measure Y)]
  {K : Set X} {L : Set Y}

lemma swap (hK : IsCompact K) (hL : IsCompact L)
    {f : X → Y → ℝ} (hf : ContinuousOn (Function.uncurry f) (K ×ˢ L)) :
    ∫ x in K, ∫ y in L, f x y = ∫ y in L, ∫ x in K, f x y := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact (hK.prod hL)

lemma Mass.integrate {s : Hy ℝ} {f : Hy (X → Y → ℝ)}
    (hK : IsCompact K) (hL : IsCompact L)
    (hc : Ev (ContinuousOn (Function.uncurry f) (K ×ˢ L)))
    (hp : Ev (∀ x ∈ K, ∀ y ∈ L, 0 ≤ f x y))
    (h : ∀ y : Hy Y, Ev (y ∈ L) → (∫ x in K, f x y) ≲ s) :
    Mass K s (fun x => ∫ y in L, f x y) := by
  have ht : Mass L s (fun y => ∫ x in K, f x y) := .uniform hL
    (hc.mono fun h => integrate_cont hL hK (h.comp
      (continuousOn_snd.prodMk continuousOn_fst) (fun _ hx => ⟨hx.2, hx.1⟩)))
    (hp.mono fun h y hy => setIntegral_nonneg hK.measurableSet (fun x hx => h x hx y hy)) h
  exact ⟨hK, hc.mono (integrate_cont hK hL),
    hp.mono (fun h x hx => setIntegral_nonneg hL.measurableSet (h x hx)),
    (Bound.of_ev_eq (hc.mono fun h => swap hK hL h)).trans ht.total⟩

end

section
variable {X : Type} [MetricSpace X] [MeasureSpace X] [BorelSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)] {K : Set X}

lemma sq_mean (hK : IsCompact K) {f : Hy (X → ℝ)} (hf : Ev (ContinuousOn f K)) :
    (∫ x in K, f x)^2 ≲ (∫ x in K, f x ^ 2) := by
  let M := volume.real K
  let C := M+1
  refine lower ((Bound.refl _).const_mul (C^2)) (.of_forall (sq_nonneg _)) ?_
  filter_upwards [hf] with _ hf
  let z := ∫ x in K, f x
  have h : 0 ≤ ∫ x in K, C^2 * f x ^ 2 - (2*C*z) * f x + z^2 :=
    integral_nonneg (fun x => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (C*f x-z)])
  have hi := hf.integrableOn_compact (μ := volume) hK
  have hi' : IntegrableOn (fun x => C^2 * f x ^ 2) K := ((hf.pow 2).integrableOn_compact (μ := volume) hK).const_mul (C^2)
  have hi'' : IntegrableOn (fun x => C^2 * f x ^ 2 - 2*C*z*f x) K :=
    hi'.sub (hi.const_mul (2*C*z))
  rw [integral_add hi'' (integrableOn_const hK.measure_lt_top.ne),
    integral_sub hi' (hi.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul] at h
  change 0 ≤ _ - (2*C*z)*z + M*z^2 at h
  change z^2 ≤ _
  have hm : 0 ≤ M := measureReal_nonneg
  dsimp only [C] at h ⊢
  nlinarith [mul_nonneg hm (sq_nonneg z)]

lemma fourth_mean (hK : IsCompact K) {f : Hy (X → ℝ)} (hf : Ev (ContinuousOn f K)) :
    (∫ x in K, f x)^4 ≲ (∫ x in K, f x ^ 4) := by
  simpa only [← pow_mul] using
    ((sq_mean hK hf).pow 2).trans (sq_mean hK (hf.mono fun h => h.pow 2))

end

section
variable {K L : Set Space} {F : Hy (Space → Space)}
  {s : Hy ℝ} {g : Hy (Space → ℝ)}

lemma Mass.jacobian (hg : Mass L s g) (hK : IsCompact K)
    (hF : Ev (Transport K L F)) : Mass K s (fun x => |detJ F x| * g (F x)) := by
  have hp : Ev (∀ x ∈ K, 0 ≤ |detJ F x| * g (F x)) := by
    filter_upwards [hF, hg.pos] with _ hF hp x hx
    exact mul_nonneg (abs_nonneg _) (hp _ (hF.maps hx))
  refine ⟨hK, ?_, hp, lower hg.total (hp.mono fun h => setIntegral_nonneg hK.measurableSet h) ?_⟩
  · filter_upwards [hF, hg.cont] with _ hF hc
    have h : ContinuousOn (detJ F) K := fun x hx => (cont_detJ (hF.cd x hx)).continuousWithinAt
    exact h.abs.mul (hc.comp (fun x hx => (hF.cd x hx).continuousAt.continuousWithinAt) hF.maps)
  · filter_upwards [hF, hg.int, hg.pos] with _ hF hi hp
    exact hF.le hK.measurableSet hi hp hg.compact.measurableSet

lemma Mass.pull (hg : Mass L s g) (hK : IsCompact K)
    (hF : Ev (Transport K L F))
    (hd : ∀ x : Hy Space, Ev (x ∈ K) → 1 ≲ detJ F x) :
    Mass K s (fun x => g (F x)) := by
  refine (hg.jacobian hK hF).control ?_ ?_ ?_
  · filter_upwards [hF, hg.cont] with _ hF hc
    exact hc.comp (fun x hx => (hF.cd x hx).continuousAt.continuousWithinAt) hF.maps
  · filter_upwards [hF, hg.pos] with _ hF hp x hx using hp _ (hF.maps hx)
  · intro x hx
    simpa only [one_mul] using
      ((hd x hx).trans (abs_same _).2).mul (Bound.refl (g (F x)))

end

/-! ## Sobolev inequalities by averaging in a beam

Starting from any x, average in a ball of available velocities. In FTC
use path parameter to the fourth power. L² control on the gradient
then gives an L⁴ bound via Jensen, since we can pay two powers pointwise
after averaging in velocity (the Jacobian loss `t^(-12)` canceled by
four factors `t^3`), two by integrating also in x.
-/

structure Beam (c : Chamber) where
  δ : ℝ
  pos : 0 < δ
  good : ∀ v, ‖v‖ ≤ δ → ∀ t ∈ Icc 0 δ,
    Transport c.Ω c.Ω (step c.push t v) ∧ ∀ x ∈ c.Ω, 1/2 < detJ (step c.push t v) x

variable {c : Chamber}

lemma Chamber.Valid.beam (hc : c.Valid) : Nonempty (Beam c) := by
  obtain ⟨δ, hδ, h⟩ := (Chamber.inward_push hc).moves
  exact ⟨δ, hδ, h⟩

namespace Beam

def T : Set ℝ := Icc 0 1

lemma compact_T : IsCompact T := isCompact_Icc

lemma one : 1 ∈ T := right_mem_Icc.mpr zero_le_one

variable (b : Beam c)

def K := Metric.closedBall (0 : Space) b.δ

lemma compact : IsCompact b.K := isCompact_closedBall ..

lemma vol : 0 < volume.real b.K :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ b.pos).ne' b.compact.measure_lt_top.ne

def path (x : Space) (t : ℝ) (v : Space) := step c.push (b.δ * t^4) v x

def speed (x v : Space) := (4*b.δ) • (c.push x + v)

def D (f : Space → ℝ) (x : Space) (t : ℝ) (v : Space) :=
  fderiv ℝ f (b.path x t v) (b.speed x v)

def avg (f : Space → ℝ) (x : Space) := ∫ v in b.K, f (b.path x 1 v)

def slope (f : Space → ℝ) (x : Space) (t : ℝ) := t^3 * ∫ v in b.K, b.D f x t v

section
variable {x v : Space} {t : ℝ}

lemma move (ht : t ∈ T) (hv : v ∈ b.K) :
    Transport c.Ω c.Ω (fun x => b.path x t v) ∧
    ∀ x ∈ c.Ω, 1/2 < detJ (fun x => b.path x t v) x :=
  b.good _ (by simpa [K] using hv) _ ⟨mul_nonneg b.pos.le (by positivity),
    mul_le_of_le_one_right b.pos.le (pow_le_one₀ ht.1 ht.2)⟩

lemma mem (hx : x ∈ c.Ω) (ht : t ∈ T) (hv : v ∈ b.K) : b.path x t v ∈ c.Ω :=
  (b.move ht hv).1.maps hx

lemma det (x t v) : detJ (b.path x t) v = b.δ ^ 3 * t ^ 12 := by
  have hj : jacmat (b.path x t) v = (b.δ * t^4) • (1 : Mat 3 3) := by
    rw [← jacmat_id (z := v)]
    ext i j
    change pd j (fun v => x + ((b.δ * t^4) • (fun v => c.push x + v)) v) v i = _
    rw [pd_const_add, pd_const_smul, pd_const_add]; rfl
  rw [detJ, hj, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; ring

lemma transport (hx : x ∈ c.Ω) (ht : t ∈ T) (hn : t ≠ 0) :
    Transport b.K c.Ω (b.path x t) where
  cd _ _ := contDiffAt_const.add ((contDiffAt_const (c := b.δ * t^4)).smul
    ((contDiffAt_const (c := c.push x)).add contDiffAt_id))
  inj := fun _ _ _ _ h => add_left_cancel (smul_right_injective _ (mul_ne_zero b.pos.ne'
    (pow_ne_zero _ hn)) (add_left_cancel h))
  maps := fun _ => b.mem hx ht

def Domain := (c.Ω ×ˢ T) ×ˢ b.K

lemma path_cont :
    ContinuousOn (fun p => b.path p.1.1 p.1.2 p.2) b.Domain := by
  intro p hp
  exact (continuousAt_fst.fst.add ((continuousAt_const.mul (continuousAt_fst.snd.pow 4)).smul
    (((c.field_push.diff hp.1.1).continuousAt.comp (f := fun z => z.1.1) (x := p) continuousAt_fst.fst).add
      continuousAt_snd))).continuousWithinAt

lemma speed_cont :
    ContinuousOn (fun p => b.speed p.1 p.2) (c.Ω ×ˢ b.K) :=
  fun _ hp => ((continuousAt_const (y := 4*b.δ)).smul
    (((c.field_push.diff hp.1).continuousAt.comp continuousAt_fst).add
      continuousAt_snd)).continuousWithinAt

lemma compose {f : Space → ℝ} (hf : ContinuousOn f c.Ω) :
    ContinuousOn (fun p => f (b.path p.1.1 p.1.2 p.2)) b.Domain :=
  hf.comp b.path_cont (fun _ hp => b.mem hp.1.1 hp.1.2 hp.2)

variable {f : Space → ℝ} (hf : ∀ x ∈ c.Ω, ContDiffAt ℝ 1 f x)

include hf

lemma D_cont : ContinuousOn (fun p => b.D f p.1.1 p.1.2 p.2) b.Domain :=
  have hd : ContinuousOn (fderiv ℝ f) c.Ω :=
    fun _ hx => ((hf _ hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hc : ContinuousOn (fun p => (p.1.1, p.2)) b.Domain :=
    continuousOn_fst.fst.prodMk continuousOn_snd
  have hs := b.speed_cont.comp hc (fun _ hp => ⟨hp.1.1, hp.2⟩)
  have hu := (hd.comp b.path_cont (fun _ hp => b.mem hp.1.1 hp.1.2 hp.2)).clm_apply hs
  hu

lemma slope_cont : ContinuousOn (Function.uncurry (b.slope f)) (c.Ω ×ˢ T) :=
  (continuousOn_snd.pow 3).mul (integrate_cont (c.compact.prod compact_T) b.compact (b.D_cont hf))

lemma ftc (hx : x ∈ c.Ω) :
    volume.real b.K * f x = b.avg f x - ∫ t in T, b.slope f x t := by
  let g v t := t ^ 3 * b.D f x t v
  have ht : ContinuousOn (fun p => ((x, p.2), p.1)) (b.K ×ˢ T) :=
    (continuousOn_const.prodMk continuousOn_snd).prodMk continuousOn_fst
  have hr := (b.D_cont hf).comp ht (fun _ hp => ⟨⟨hx, hp.2⟩, hp.1⟩)
  have hc : ContinuousOn (Function.uncurry g) (b.K ×ˢ T) := (continuousOn_snd.pow 3).mul hr
  have hd v (hv : v ∈ b.K) t (ht : t ∈ T) :
      HasDerivAt (fun r => f (b.path x r v)) (g v t) t := by
    have hp : HasDerivAt (fun r => b.path x r v) (t ^ 3 • b.speed x v) t := by
      rw [speed, smul_smul, show t^3 * (4 * b.δ) = b.δ * ((4:ℕ) * t^(4-1)) by norm_num; ring]
      exact (((hasDerivAt_pow 4 t).const_mul b.δ).smul_const (c.push x + v)).const_add x
    have h := ((hf _ (b.mem hx ht hv)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp
    rw [map_smul] at h; exact h
  have he : EqOn (fun v => ∫ t in T, g v t) (fun v => f (b.path x 1 v) - f x) b.K := by
    intro v hv
    have hi : IntervalIntegrable (g v) volume 0 1 := (slice_cont hc hv).intervalIntegrable_of_Icc
      zero_le_one
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd v hv t
      (by simpa [T, uIcc_of_le] using ht)) hi
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
    simpa [T, path, step] using h
  have hc' : ContinuousOn (fun v => f (b.path x 1 v)) b.K :=
    slice_cont (x := (x, (1:ℝ))) (f := fun (p : Space × ℝ) v => f (b.path p.1 p.2 v))
      (b.compose (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt))
      (show (x, 1) ∈ c.Ω ×ˢ T from ⟨hx, one⟩)
  have h := swap b.compact compact_T hc
  rw [setIntegral_congr_fun b.compact.measurableSet he, integral_sub
      (hc'.integrableOn_compact b.compact) (integrableOn_const b.compact.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul] at h
  simp only [g, integral_const_mul] at h
  unfold avg slope
  rw [← h, sub_sub_cancel]

end

section
variable {s : Hy ℝ} {g : Hy (Space → ℝ)} {t : Hy ℝ} {x v : Hy Space}

lemma speed_bound (hx : Ev (x ∈ c.Ω)) (hv : Ev (v ∈ b.K)) :
    ‖b.speed x v‖ ≲ 1 := by
  obtain ⟨_, hx₀, nx⟩ := c.compact.exists_near hx
  obtain ⟨_, _, nv⟩ := b.compact.exists_near hv
  have h := (Near.const (4*b.δ)).smul
    ((nx.map_nhds (c.field_push.diff hx₀).continuousAt).add nv)
  exact h.boundOne_norm

/-- L¹ bound by integrating in the starting point. -/
lemma by_position (hg : Mass c.Ω s g) (ht : Ev (t ∈ T)) (hv : Ev (v ∈ b.K)) :
    Mass c.Ω s (fun x => g (b.path x t v)) := by
  refine hg.pull c.compact ?_ (fun x hx => ?_)
  · filter_upwards [ht, hv] with _ ht hv using (b.move ht hv).1
  · apply Bound.of_at 2
    filter_upwards [ht, hv, hx] with _ ht hv hx
    have hd := (b.move ht hv).2 _ hx
    rw [abs_one]
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

/-- Integrating in velocity; with a loss for small path parameter. -/
lemma by_velocity (hg : Mass c.Ω s g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    t ^ 12 * (∫ v in b.K, g (b.path x t v)) ≲ s := by
  by_cases hz : Ev (t ≠ 0)
  · have hF : Ev (Transport b.K c.Ω (b.path x t)) := by
      filter_upwards [hx, ht, hz] with _ hx ht hz using b.transport hx ht hz
    refine (Bound.of_ev_eq ?_).trans (((hg.jacobian b.compact hF).total).const_mul (b.δ ^ 3)⁻¹)
    apply Ev.of_forall
    simp only [det, abs_of_nonneg (mul_nonneg (pow_nonneg b.pos.le 3)
      (show (0:ℝ) ≤ _ ^ 12 by positivity)), integral_const_mul]
    intro
    rw [mul_assoc (b.δ^3), inv_mul_cancel_left₀ (pow_ne_zero _ b.pos.ne')]
  · rw [← ev_not] at hz
    refine (Bound.of_ev_eq ?_).trans .zero
    filter_upwards [hz] with _ hz
    simp [not_not.mp hz]

end
end Beam

/-- L² bound on the field and an L^p bound on its derivatives via
a common majorant. -/
structure W (c : Chamber) (p : ℕ) (s : Hy ℝ) (f g : Hy (Space → ℝ)) : Prop where
  valid : c.Valid
  cd : Ev (∀ x ∈ c.Ω, ContDiffAt ℝ 1 f x)
  mass : Mass c.Ω (s ^ 2) (fun x => f x ^ 2)
  grad : Mass c.Ω (s ^ p) g
  rule {x v : Hy Space} : Ev (x ∈ c.Ω) → ‖v‖ ≲ 1 → (fderiv ℝ f x v)^p ≲ g x

namespace W
open Beam
variable {s : Hy ℝ} {p : ℕ} {f g : Hy (Space → ℝ)} {t : Hy ℝ} {x : Hy Space}

lemma avg_sq (h : W c p s f g) (b : Beam c) (hx : Ev (x ∈ c.Ω)) :
    b.avg f x ^ 2 ≲ s ^ 2 := by
  unfold avg
  refine (sq_mean b.compact ?_).trans ?_
  · filter_upwards [h.cd, hx] with _ hf hx
    exact (show ContinuousOn f c.Ω from fun _ hx =>
      (hf _ hx).continuousAt.continuousWithinAt).comp
      (fun v hv => ((b.transport hx Beam.one one_ne_zero).cd v hv).continuousAt.continuousWithinAt)
      (fun _ => b.mem hx Beam.one)
  simpa using b.by_velocity h.mass hx (.of_forall Beam.one)

variable (b : Beam c)

def window (g : Space → ℝ) (x : Space) (t : ℝ) := ∫ v in b.K, g (b.path x t v)

lemma window_cont (h : W c p s f g) :
    Ev (ContinuousOn (Function.uncurry (window b g)) (c.Ω ×ˢ T)) :=
  h.grad.cont.mono fun hg => integrate_cont (c.compact.prod compact_T) b.compact (b.compose hg)

lemma vel_cont {u : ((Space × ℝ) × Space) → ℝ} (hu : ContinuousOn u b.Domain)
    {x : Space} {r : ℝ} (hx : x ∈ c.Ω) (hr : r ∈ T) :
    ContinuousOn (fun v => u ((x, r), v)) b.K :=
  hu.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hv => ⟨⟨hx, hr⟩, hv⟩)

lemma source (h : W c p s f g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    Mass b.K (window b g x t) (fun v => g (b.path x t v)) := by
  refine ⟨b.compact, ?_, ?_, .rfl⟩
  · filter_upwards [h.grad.cont, hx, ht] with _ hg hx ht
    have a := vel_cont b (b.compose hg) hx ht
    exact a
  · filter_upwards [h.grad.pos, hx, ht] with _ hg hx ht v hv using hg _ (b.mem hx ht hv)

lemma D_cont (h : W c p s f g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    Ev (ContinuousOn (b.D f x t) b.K) := by
  filter_upwards [h.cd, hx, ht] with _ hf hx ht
  have a := vel_cont b (b.D_cont hf) hx ht
  exact a

lemma D_pow (h : W c p s f g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    (∫ v in b.K, (b.D f x t v)^p) ≲ window b g x t := by
  refine (h.source b hx ht).bound ((h.D_cont b hx ht).mono fun hc => hc.pow _) (fun v hv => ?_)
  exact h.rule (x := b.path x t v) (by
    filter_upwards [hx, ht, hv] with _ hx ht hv using b.mem hx ht hv)
    (b.speed_bound hx hv)

lemma slope_L4 (h : W c 2 s f g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    b.slope f x t ^ 4 ≲ s ^ 2 * window b g x t := by
  have hd := (sq_mean b.compact (h.D_cont b hx ht)).trans (h.D_pow b hx ht)
  have hw : t ^ 12 * window b g x t ≲ s ^ 2 := b.by_velocity h.grad hx ht
  unfold Beam.slope
  simp only [mul_pow, ← pow_mul]
  have hd' : (∫ v in b.K, b.D f x t v) ^ 4 ≲ window b g x t * window b g x t := by
    simpa only [← pow_add] using hd.mul hd
  refine (Bound.rfl.mul hd').trans ?_
  simp only [← mul_assoc]
  exact hw.mul .rfl

lemma slope_sup (h : W c 4 s f g) (hx : Ev (x ∈ c.Ω)) (ht : Ev (t ∈ T)) :
    b.slope f x t ^ 4 ≲ s ^ 4 := by
  have hd := (fourth_mean b.compact (h.D_cont b hx ht)).trans (h.D_pow b hx ht)
  unfold Beam.slope
  simp only [mul_pow, ← pow_mul]
  exact (Bound.rfl.mul hd).trans (b.by_velocity h.grad hx ht)

end W

lemma of_sq {x y : Hy ℝ} (h : x^2 ≲ y^2) : x ≲ y := by
  by_contra hn
  exact ((show y ≺ x from hn).mul hn) (by simpa [sq] using h)

lemma of_fourth {x y : Hy ℝ} (h : x^4 ≲ y^4) : x ≲ y :=
  of_sq (of_sq (by simpa only [← pow_mul]))

lemma pow_bound_sub {a b w : Hy ℝ} {n : ℕ} (ha : a ^ n ≲ w) (hb : b ^ n ≲ w) :
    (a-b) ^ n ≲ w := by
  rcases bound_total a b with h | h
  · exact ((h.sub .rfl).pow n).trans hb
  · exact (((Bound.refl a).sub h).pow n).trans ha

namespace W
open Beam

variable (b : Beam c) {s : Hy ℝ} {p : ℕ} {f g : Hy (Space → ℝ)} {x : Hy Space}

lemma point (h : W c p s f g) (hx : Ev (x ∈ c.Ω)) {a : Hy ℝ} (hs : s^4 ≲ a)
    (hb : (∫ t in T, b.slope f x t ^ 4) ≲ a) :
    f x ^ 4 ≲ a := by
  have h₁ := ((of_sq (h.avg_sq b hx)).pow 4).trans hs
  have hc : Ev (ContinuousOn (b.slope f x) T) := by
    filter_upwards [h.cd, hx] with _ hf hx
    exact slice_cont (b.slope_cont hf) hx
  have h₂ := (fourth_mean compact_T hc).trans hb
  have hp := pow_bound_sub h₁ h₂
  refine (Bound.of_ev_eq ?_).trans (hp.const_mul ((volume.real b.K)⁻¹^4))
  filter_upwards [h.cd, hx] with _ hf hx
  rw [← mul_pow, ← b.ftc hf hx, inv_mul_cancel_left₀ b.vol.ne']

lemma window_mass (h : W c 2 s f g) {t : Hy ℝ} (ht : Ev (t ∈ T)) :
    Mass c.Ω (s^2) (fun x => window b g x t) := by
  refine Mass.integrate (f := fun x v => g (b.path x t v)) c.compact b.compact ?_ ?_
    (fun _ hv => (b.by_position h.grad ht hv).total)
  · filter_upwards [h.grad.cont, ht] with _ hg ht
    have hc : ContinuousOn (fun p => ((p.1, t), p.2)) (c.Ω ×ˢ b.K) :=
      (continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd
    have hc' := (b.compose hg).comp hc (fun _ hp => ⟨⟨hp.1, ht⟩, hp.2⟩)
    exact hc'
  · filter_upwards [h.grad.pos, ht] with _ hg ht x hx v hv using hg _ (b.mem hx ht hv)

lemma fourth (h : W c 2 s f g) : Mass c.Ω (s^4) (fun x => f x ^4) := by
  obtain ⟨b⟩ := h.valid.beam
  have m : Mass c.Ω (s^4) (fun x => ∫ t in T, b.slope f x t ^ 4) := by
    have hc : Ev (ContinuousOn (Function.uncurry (b.slope f)) (c.Ω ×ˢ T)) :=
      h.cd.mono fun hf => b.slope_cont hf
    refine Mass.integrate c.compact compact_T (hc.mono fun hf => hf.pow _)
      (.of_forall (fun _ _ _ _ => by positivity)) (fun t ht => ?_)
    have mw := (h.window_mass b ht).mul_left (.of_forall (sq_nonneg _)) (.refl (s^2))
    simp only [← pow_add] at mw
    refine mw.bound ?_ (fun _ hx => h.slope_L4 b hx ht)
    filter_upwards [hc, ht] with _ hc ht
    have hc' := hc.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
      (show MapsTo _ c.Ω _ from (fun _ hx => ⟨hx, ht⟩))
    exact hc'.pow _
  have hs : Ev (0 ≤ s ^ 4) := .of_forall (by intro; positivity)
  refine ((Mass.const c.compact hs .rfl).add m).control
    (h.cd.mono fun hf _ hx => ((hf _ hx).continuousAt.pow _).continuousWithinAt)
    (.of_forall (fun _ _ => by positivity)) (fun x hx => ?_)
  have hp := (ev_and.mpr ⟨m.pos, hx⟩).mono fun h => h.1 x h.2
  exact h.point b hx (.of_le hs (hp.mono fun h => le_add_of_nonneg_right h))
    (.of_le hp (hs.mono fun h => le_add_of_nonneg_left h))

lemma sup (h : W c 4 s f g) (hx : Ev (x ∈ c.Ω)) : f x ≲ s := by
  obtain ⟨b⟩ := h.valid.beam
  have hc : Ev (ContinuousOn (b.slope f x) T) := by
    filter_upwards [h.cd, hx] with _ hf hx
    exact slice_cont (b.slope_cont hf) hx
  exact of_fourth (h.point b hx .rfl
    ((Mass.const compact_T (.of_forall (by intro; positivity)) (.refl (s^4))).bound
      (hc.mono fun hf => hf.pow _) (fun _ ht => h.slope_sup b hx ht)))

end W

lemma pow_bound_add {a b w : Hy ℝ} {n : ℕ} (ha : a ^ n ≲ w) (hb : b ^ n ≲ w) :
    (a+b) ^ n ≲ w := by
  rcases bound_total a b with h | h
  · exact ((h.add .rfl).pow n).trans hb
  · exact (((Bound.refl a).add h).pow n).trans ha

lemma pow_bound_sum {ι : Type} {n : ℕ} (hn : n ≠ 0) (t : Finset ι)
    {f : Hy (ι → ℝ)} {w : Hy ℝ} (h : ∀ i, f i ^ n ≲ w) :
    (∑ i ∈ t, f i)^n ≲ w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_pow hn]; exact Bound.zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]; exact pow_bound_add (h i) ih

lemma one_term {ι : Type} [Fintype ι] {f : Hy (ι → ℝ)} (hf : Ev (∀ i, 0 ≤ f i)) (i) :
    f i ≲ ∑ j, f j :=
  Bound.of_le (hf.mono fun h => h i)
    (hf.mono fun h => Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))

/-! ## Lower derivatives from top translations -/

open Chamber

structure Trace (c : Chamber) (s : Hy ℝ) (f : Hy (V 4 → ℝ)) : Prop where
  valid : c.Valid
  cd : Ev (∀ y ∈ c.U, ContDiffAt ℝ ∞ f y)
  bound (x : Hy Space) : Ev (rad x = c.rim) → f (c.X x) ≲ s

def Lp (c : Chamber) (p : ℕ) (s : Hy ℝ) (f : Hy (V 4 → ℝ)) : Prop :=
  Mass c.Ω (s^p) (fun x => f (c.X x)^p)

namespace Trace
variable {s : Hy ℝ} {f : Hy (V 4 → ℝ)} {x v : Hy Space}

def G (c : Chamber) (f : V 4 → ℝ) (p : ℕ) (x : Space) :=
  ∑ i, pd i f (c.X x) ^ p

lemma mass_G {p} (hm : ∀ i, Lp c p s (pd i f)) : Mass c.Ω (s^p) (G c f p) :=
  Mass.sum _ c.compact hm

lemma cd' (hf : Trace c s f) : Ev (∀ x ∈ c.Ω, ContDiffAt ℝ 1 (f ∘ c.X) x) :=
  hf.cd.mono fun h _ hx => ((h _ ((X_mem hf.valid).mpr hx)).comp _ (cd_X hx)).of_le (by simp)

lemma deriv (hf : Trace c s f) (hx : Ev (x ∈ c.Ω)) (hv : ‖v‖ ≲ 1)
    {p : ℕ} (hp : Even p) (hn : p ≠ 0) :
    fderiv ℝ (f ∘ c.X) x v ^ p ≲ G c f p x := by
  obtain ⟨_, hx₀, nx⟩ := c.compact.exists_near hx
  obtain ⟨v₀, nv⟩ := hv.shadowOne_norm
  have nr := (nx.map_nhds ((cd_X hx₀).continuousAt_fderiv (by simp))).clm_apply nv
  have he : Ev (fderiv ℝ (f ∘ c.X) x v ^ p =
      (∑ i, (fderiv ℝ c.X x v) i * pd i f (c.X x))^p) := by
    filter_upwards [hf.cd, hx] with _ h hx
    rw [fderiv_comp x ((h _ ((X_mem hf.valid).mpr hx)).differentiableAt (by simp)) (diff_X hx),
      ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pd]
    rfl
  refine (Bound.of_ev_eq he).trans (pow_bound_sum hn _ (fun i => ?_))
  simp only [mul_pow, G]
  exact coeff (by simpa using (nr.apply i).boundOne.pow p)
    (one_term (f := fun j => pd j f (c.X x)^p) (.of_forall (fun _ => hp.pow_nonneg _)) i)

lemma wall (hf : Trace c s f) : ∃ C : ℝ, 0 < C ∧
    Ev (∀ x, rad x = c.rim → (f (c.X x))^2 * |x ⬝ᵥ c.anchor x| ≤ C * s^2) := by
  have h (x : Hy Space) (hx : Ev (rad x = c.rim)) :
      (f (c.X x))^2 * |x ⬝ᵥ c.anchor x| ≲ s^2 := by
    have hx' : Ev (x ∈ c.Ω) := by
      filter_upwards [hx] with _ hx
      rw [Ω, mem_preimage, hx]
      exact hf.valid.rim_mem
    obtain ⟨_, hx₀, nx⟩ := c.compact.exists_near hx'
    have nr := nx.map_nhds
      (continuousAt_id.dotProduct (c.field_anchor.diff hx₀).continuousAt)
    simpa only [mul_one] using ((hf.bound x hx).pow 2).mul (show (x ⬝ᵥ c.anchor x) ≲ 1 from nr.boundOne).abs
  obtain ⟨C, hC, he⟩ := uniformizeBound (fun x => rad x = c.rim)
    (fun x => f (c.X x)^2 * |x ⬝ᵥ c.anchor x|) (fun _ => s^2) h
  refine ⟨C, hC, he.mono fun h x hx => ?_⟩
  exact (le_abs_self _).trans (by simpa only [abs_pow, sq_abs] using h x hx)

lemma lower_two (hf : Trace c s f) (hm : ∀ i, Lp c 2 s (pd i f)) : Lp c 2 s f := by
  have hs : (∫ x in c.Ω, fderiv ℝ (f ∘ c.X) x (c.anchor x) ^ 2) ≲ s^2 := by
    refine (mass_G hm).bound ?_ (fun x hx => hf.deriv hx ?_ even_two (by decide))
    · filter_upwards [hf.cd'] with _ hf x hx
      exact ((((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
        (c.field_anchor.diff hx).continuousAt).pow _).continuousWithinAt
    · obtain ⟨_, hx₀, nx⟩ := c.compact.exists_near hx
      exact (nx.map_nhds (c.field_anchor.diff hx₀).continuousAt).boundOne_norm
  obtain ⟨C, hC, he⟩ := hf.wall
  have hw : C * s^2 * c.area ≲ s^2 := by
    simpa only [mul_one] using ((Bound.refl (s^2)).const_mul C).mul (Bound.const c.area)
  refine ⟨c.compact, hf.cd'.mono fun h x hx => ((h x hx).continuousAt.pow _).continuousWithinAt,
    .of_forall (fun _ _ => sq_nonneg _), lower (hw.add hs) (.of_forall
      (integral_nonneg (fun _ => sq_nonneg _))) ?_⟩
  filter_upwards [hf.cd', he] with _ h he using poincare hf.valid h (by positivity) he

lemma sob (hf : Trace c s f) (hm : Lp c 2 s f)
    {p : ℕ} (hp : Even p) (hn : p ≠ 0) (hd : ∀ i, Lp c p s (pd i f)) :
    W c p s (f ∘ c.X) (G c f p) :=
  ⟨hf.valid, hf.cd', hm, mass_G hd, fun hx hv => hf.deriv hx hv hp hn⟩

end Trace

/-! ## Constructing frequencies -/

/-- L⁴ budget for frequency. -/
def Cheap (c : Chamber) (p : Frequency) :=
  Mass c.Ω 1 (fun x => p.D (c.X x) ^ 4)

/-- The bound on the top translations that will be obtained from energy. -/
def Top (s : Scale) (r : Hy Run) (k : ℕ) : Prop :=
  ∀ (w : List Gen), w.length ≤ k → ∀ (i : Slot) (l : List I), l.length = 3 →
    Lp s.c 2 (s.s i) (pds l (word w (compSlot r.u i)))

namespace Batch
variable {s : Scale} {r : Hy Run} {k : ℕ}

lemma trace_low (h : Batch s r) (i w) {l : List I} (hl : l.length ≤ 2) :
    Trace s.c (s.s i) (pds l (word w (compSlot r.u i))) where
  valid := h.valid
  cd := h.good.mono fun hr y hy =>
    cd_pds (cd_word (cd_slot (hr.smooth y (hr.mem hy)).1 i) w) l
  bound x hx := by
    have hy : Ev (s.c.X x ∈ s.c.U) := by
      filter_upwards [hx] with _ hx
      rw [X_mem h.valid, Ω, mem_preimage, hx]; exact h.valid.rim_mem
    exact (h.word_edge hy (hx.mono fun h => edge_X_zero.mpr h) i w hl).trans
      ((s.force_cost i).trans (s.cost_s i))

variable (h : Batch s r) (ht : Top s r k)
include h ht

lemma two (i : Slot) {w : List Gen} (hw : w.length ≤ k)
    {l : List I} (hl : l.length ≤ 3) :
    Lp s.c 2 (s.s i) (pds l (word w (compSlot r.u i))) := by
  induction hn : 3 - l.length generalizing l with
  | zero => exact ht w hw i l (by omega)
  | succ n ih =>
    apply (h.trace_low i w (by omega)).lower_two
    intro j
    simp only [← pds_cons]
    apply ih <;> simp only [List.length_cons] <;> omega

lemma four (i : Slot) {w : List Gen} (hw : w.length ≤ k)
    {l : List I} (hl : l.length ≤ 2) :
    Lp s.c 4 (s.s i) (pds l (word w (compSlot r.u i))) :=
  ((h.trace_low i w hl).sob (h.two ht i hw (by omega)) even_two (by decide)
    (fun j => by simp only [← pds_cons]; exact h.two ht i hw (Nat.succ_le_succ hl))).fourth

lemma point {y : Hy (V 4)} (hy : Ev (y ∈ s.c.U)) (i : Slot) {w : List Gen} (hw : w.length ≤ k)
    {l : List I} (hl : l.length ≤ 1) :
    pds l (word w (compSlot r.u i)) y ≲ s.s i := by
  have hh := ((h.trace_low i w (l := l) (by omega)).sob
    (h.two ht i hw (by omega)) (by decide : Even (4:ℕ)) (by decide)
    (fun j => by simp only [← pds_cons]; exact h.four ht i hw (Nat.succ_le_succ hl))).sup
      (x := sp y) (hy.mono (fun h' => sp_mem h.valid h'))
  exact (Bound.of_ev_eq (hy.mono fun hy => by rw [Function.comp_apply, X_sp hy])).trans hh

end Batch

def Words (k : ℕ) := {w : List Gen // w.length ≤ k}

instance (k : ℕ) : Fintype (Words k) := (List.finite_length_le Gen k).fintype

lemma majorize {ι : Type} [Fintype ι] {f : Hy (ι → V 4 → ℝ)}
    (hf : ∀ i, Mass c.Ω 1 (fun x => f i (c.X x)))
    (hp : Ev (∀ i y, 0 ≤ f i y)) :
    ∃ p, Cheap c p ∧ Ev (∀ i y, f i y ≤ p.D y ^ 4) := by
  let g : Hy (V 4 → ℝ) := fun y => 1 + ∑ i, f i y
  have hg : Ev (∀ y, 1 ≤ g y) :=
    hp.mono fun h y => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h i y)
  let p : Frequency :=
    ⟨fun y => Real.sqrt (Real.sqrt (g y)), hg.mono fun h y =>
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (h y))⟩
  have he : Ev (∀ y, p.D y ^ 4 = g y) := by
    filter_upwards [hg] with _ h y
    rw [show p.D y = Real.sqrt (Real.sqrt (g y)) from rfl, show 4=2*2 from rfl, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ((h y).trans' zero_le_one)]
  refine ⟨p, ?_, ?_⟩
  · have m : Mass c.Ω 1 (fun x => g (c.X x)) :=
      (Mass.const c.compact (.of_forall zero_le_one) .rfl).add
        (Mass.sum _ (f := fun i x => f i (c.X x)) c.compact hf)
    exact m.congr (he.mono fun h => funext (fun x => h _))
  · filter_upwards [hp, he] with _ hp he i y
    rw [he]
    exact (Finset.single_le_sum (f := fun j => f j y) (fun j _ => hp j y)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

lemma normalized_mass {s : Hy ℝ} {p : ℕ} {f : Hy (V 4 → ℝ)}
    (hs : Ev (0 < s)) (hf : Lp c p s f) :
    Mass c.Ω 1 (fun x => (s^p)⁻¹ * f (c.X x)^p) := by
  have hn : Ev (0 < s ^ p) := hs.mono fun h => pow_pos h p
  exact ((Mass.mul_left hf (hn.mono fun h => (inv_pos.mpr h).le) .rfl)).mono
    (.of_ev_eq (hn.mono fun h => inv_mul_cancel₀ h.ne'))

lemma unnormalize {s a b : Hy ℝ} (hs : Ev (0 < s)) (ha : Ev (0 ≤ a))
    (h : Ev (s⁻¹ * a ≤ b)) : a ≲ s * b := by
  refine (Bound.of_ev_eq ?_).trans ((Bound.refl s).mul
    (Bound.of_le ?_ h))
  · exact hs.mono fun h => (mul_inv_cancel_left₀ h.ne' _).symm
  · filter_upwards [hs, ha] with _ hs ha using mul_nonneg (inv_pos.mpr hs).le ha

namespace Batch
variable {s : Scale} {r : Hy Run} {k : ℕ}

lemma positive (h : Batch s r) (i) : Ev (0 < s.s i) := by
  filter_upwards [s.pos, h.amp] with _ hd hH using mul_pos hH (Real.rpow_pos_of_pos hd _)

/-- L² control of third translations on the slice yields all
the pointwise bounds with common frequency. -/
theorem frequency (h : Batch s r) (ht : Top s r k) :
    ∃ p, Cheap s.c p ∧ Controlled s r k p := by
  let L := {l : List I // l.length ≤ 3}
  let : Fintype L := (List.finite_length_le I 3).fintype
  let pow (l : List I) := if l.length ≤ 2 then 4 else 2
  let f : Hy (Slot × Words k × L → V 4 → ℝ) :=
    fun (i, w, l) y => (s.s i ^ pow l.val)⁻¹ *
      pds l.val (word w.val (compSlot r.u i)) y ^ pow l.val
  have hp : Ev (∀ t y, 0 ≤ f t y) := by
    refine Ev.of_forall ?_
    rintro _ ⟨i, w, l⟩ y
    dsimp only [f, pow]
    split <;> positivity
  have hm : ∀ t, Mass s.c.Ω 1 (fun x => f t (s.c.X x)) := by
    rintro ⟨i, w, l⟩
    refine normalized_mass (h.positive i)
      (p := pow l.val) (f := pds l.val (word w.val (compSlot r.u i))) ?_
    by_cases hl : l.val.length ≤ 2
    · simpa only [pow, ite_eq_left hl] using h.four ht i w.property hl
    · simpa only [pow, ite_eq_right hl] using h.two ht i w.property l.property
  obtain ⟨p, cheap, he⟩ := majorize (f := f) hm hp
  refine ⟨p, cheap, fun y hy i => ⟨Sm.of_inf ?_, ?_⟩⟩
  · filter_upwards [h.good, hy] with _ hh hy using cd_slot (hh.smooth y (hh.mem hy)).1 i
  · intro w l hw hl
    simp only [Real.norm_eq_abs]
    let a : Hy ℝ := pds l (word w (compSlot r.u i)) y
    change |a| ≲ s.s i * p.D y ^ (l.length-1)
    by_cases h₁ : l.length ≤ 1
    · simpa only [Nat.sub_eq_zero_of_le h₁, pow_zero, mul_one] using (h.point ht hy i hw h₁).abs
    have he' : Ev ((s.s i ^ pow l)⁻¹ * a ^ pow l ≤ p.D y ^ 4) :=
      he.mono fun he => he (i, ⟨w, hw⟩, ⟨l, hl⟩) y
    apply Bound.abs
    by_cases h₂ : l.length ≤ 2
    · apply of_fourth
      simp only [show l.length-1=1 by omega, pow_one, mul_pow]
      simp only [pow, ite_eq_left h₂] at he'
      exact unnormalize ((h.positive i).mono fun hi => pow_pos hi _)
        (.of_forall (by intro; positivity)) he'
    · apply of_sq
      simp only [show l.length-1=2 by omega, mul_pow, ← pow_mul]
      simp only [pow, ite_eq_right h₂] at he'
      exact unnormalize ((h.positive i).mono fun hi => pow_pos hi _)
        (.of_forall (by intro; positivity)) he'

end Batch

lemma Controlled.top {s : Scale} {r : Hy Run} {k : ℕ} {p : Frequency}
    (h : Controlled s r k p) (hb : Batch s r) (hc : Cheap s.c p) :
    Top s r k := by
  intro w hw i l hl
  have hm := Mass.mul_left hc (.of_forall (sq_nonneg _)) (.refl ((s.s i)^2))
  simp only [mul_one] at hm
  refine hm.control ?_ (.of_forall (fun _ _ => sq_nonneg _)) ?_
  · filter_upwards [hb.good] with _ hr x hx
    have hu := (hr.smooth _ (hr.mem ((X_mem hb.valid).mpr hx))).1
    exact (((cd_pds (cd_word (cd_slot hu i) w) l).continuousAt.comp (cont_X hx)).pow
      2).continuousWithinAt
  · intro x hx
    have ht := (h (s.c.X x) (hx.mono fun hx => (X_mem hb.valid).mpr hx) i).bound w l hw hl.le
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, hl, Frequency.pitch]
      using ht.pow 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE
