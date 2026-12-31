module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Squash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Erasure as an evolution

We work here with physical metrics, on a narrow annular slab.
We set up the PDE on the opened coordinates; solve assuming some
positivity and that the solution exists for sufficient time. (This
will follow from the limit system.) Prove support properties; get
back a vacuum metric with some regions unchanged.

We also give the smooth limit system, and a criterion based on
convergence of coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealLinear

open _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open _root_.Set _root_.Matrix PDE.Dust

/-! ## Profiles and barriers -/

def crop (v : ℝ) : ℝ :=
  Real.smoothTransition (v + 3) * Real.smoothTransition (3 - v)

lemma crop_smooth : ContDiff ℝ ∞ crop :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma crop_nonneg (v) : 0 ≤ crop v :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma crop_le (v) : crop v ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

lemma crop_one {v} (hv : |v| ≤ 2) : crop v = 1 := by
  rw [crop, Real.smoothTransition.one_of_one_le (by rlinear [hv]), one_mul]
  exact Real.smoothTransition.one_of_one_le (by rlinear [hv])

lemma crop_zero {v} (hv : 3 ≤ |v|) : crop v = 0 := by
  rw [crop, mul_eq_zero]
  have : v + 3 ≤ 0 ∨ 3 - v ≤ 0 := by rlinear [hv]
  exact this.imp Real.smoothTransition.zero_of_nonpos Real.smoothTransition.zero_of_nonpos

def band (v : ℝ) : ℝ := crop (200 * v)
def rise (v : ℝ) : ℝ := Real.smoothTransition (10 * v - 7)

lemma band_smooth : ContDiff ℝ ∞ band :=
  crop_smooth.comp (contDiff_const.mul contDiff_id)

lemma band_one {v} (hv : |v| ≤ 0.01) : band v = 1 := crop_one (by rlinear [hv])

lemma band_zero {v} (hv : 0.02 ≤ |v|) : band v = 0 := crop_zero (by rlinear [hv])

lemma rise_smooth : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma rise_zero {v} (hv : v ≤ 0.7) : rise v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rlinear [hv])

lemma rise_one {v} (hv : 0.8 ≤ v) : rise v = 1 :=
  Real.smoothTransition.one_of_one_le (by rlinear [hv])

def gate (y : X) := crop (front y / 10)

variable {y : X}

lemma gate_nonneg (y) : 0 ≤ gate y := crop_nonneg _
lemma gate_le (y) : gate y ≤ 1 := crop_le _
lemma gate_one (hy : |front y| ≤ 20) : gate y = 1 := crop_one (by rlinear [hy])
lemma gate_zero (hy : 30 ≤ |front y|) : gate y = 0 := crop_zero (by rlinear [hy])

lemma gate_far (hy : 200 ≤ ‖sp y‖) : gate y = 0 :=
  gate_zero (by unfold front χ; rlinear [hy, norm_le_rad (sp y)])

lemma front_gt {s : ℝ} (hy : s < |front y|) : ∀ᶠ z in 𝓝 y, s ≤ |front z| :=
  continuous_front.abs.continuousAt.eventually (le_mem_nhds hy)

lemma gate_smooth : ContDiff ℝ ∞ gate := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : 0 < χ y
  · exact crop_smooth.comp_contDiffAt y ((smooth_front hy).div_const 10)
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  exact (front_gt (by rw [front]; rlinear [hy])).mono fun _ h => gate_zero h

def soft (v : ℝ) := v * crop (v / 20)
def flex (y : X) := soft (front y)

lemma soft_smooth : ContDiff ℝ ∞ soft :=
  contDiff_id.mul (crop_smooth.comp (contDiff_id.div_const 20))

lemma flex_zero (hy : ¬0 < χ y) : flex =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [front_gt (show 60 < |front y| by rw [front]; rlinear [hy])] with z hz
  rw [flex, soft, crop_zero (by rlinear [hz]), mul_zero]

lemma flex_eq (hy : |front y| ≤ 40) : flex y = front y := by
  rw [flex, soft, crop_one (by rlinear [hy]), mul_one]

lemma flex_smooth : ContDiff ℝ ∞ flex := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : 0 < χ y
  · exact soft_smooth.comp_contDiffAt y (smooth_front hy)
  exact contDiffAt_const.congr_of_eventuallyEq (flex_zero hy)

lemma grad_front (hy : 0 < χ y) : grad front y = axis y := by
  unfold front
  simp only [sub_eq_add_neg]
  rw [grad_add ((smooth_χ hy).differentiableAt (by simp)) (differentiableAt_const _), grad_const,
    add_zero, grad_χ hy]

lemma grad_flex (hy : |front y| < 40) : grad flex y = axis y := by
  refine (grad_congr ?_).trans (grad_front (by unfold front at hy; rlinear [hy]))
  exact (continuous_front.abs.continuousAt.eventually (ge_mem_nhds hy)).mono fun _ hz => flex_eq hz

lemma grad_flex_t (y) : grad flex y 0 = 0 := by
  by_cases hy : 0 < χ y
  · unfold flex
    rw [grad_comp (soft_smooth.differentiable (by simp) _)
      ((smooth_front hy).differentiableAt (by simp)), grad_front hy]
    simp only [axis_0, map_zero]
  rw [grad_congr (flex_zero hy), grad_const]
  rfl

def barrier (ε : ℝ) (y : X) := (2 : ℝ) • y 0 + ((-3.4 : ℝ) + ε • flex y)

lemma smooth_barrier (ε) : ContDiff ℝ ∞ (barrier ε) :=
  ((contDiff_pi.mp contDiff_id 0).const_smul _).add (contDiff_const.add (flex_smooth.const_smul _))

lemma grad_barrier (ε y) : grad (barrier ε) y = (2 : ℝ) • clk + ε • grad flex y := by
  have d := (flex_smooth.differentiable (by simp) y).const_smul ε
  unfold barrier
  rw [grad_add, grad_add, grad_const, grad_const_smul, grad_clock, grad_const_smul, zero_add]
  · exact differentiableAt_const _
  · exact d
  · exact (diff_clock y).const_smul (2 : ℝ)
  · exact (differentiableAt_const _).add d

lemma grad_barrier_t (ε y) : grad (barrier ε) y 0 = 2 := by
  rw [grad_barrier, Pi.add_apply, Pi.smul_apply, clk_0, smul_eq_mul, mul_one, Pi.smul_apply,
    grad_flex_t, smul_zero, add_zero]

def T₀ := Ioo (-2 : ℝ) 4
def T := Ioo (-1 : ℝ) 3

lemma T_sub : T ⊆ T₀ := by intro t; unfold T T₀; rlinear
lemma two_T : 2 ∈ T := by unfold T; rlinear

/-! ## Working on a fixed compact set -/

lemma shell_compact {S : Set X} (hc : IsClosed S) (C : ℝ)
    (hb : ∀ x ∈ S, |x 0| ≤ C ∧ χ x ≤ C) : IsCompact S := by
  refine (isCompact_closedBall (0 : X) C).of_isClosed_subset hc fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  nth_rw 1 [← tx_sp x]
  rw [norm_tx, Real.norm_eq_abs, max_le_iff]
  exact ⟨(hb x hx).1, (norm_le_rad _).trans (hb x hx).2⟩

def shell : Set X := {y | |y 0| ≤ 4 ∧ |front y| ≤ 30}

def core : Set (X × State) := shell ×ˢ {v | ‖v‖ ≤ 1}

lemma core_compact : IsCompact core := by
  refine (shell_compact ((isClosed_le (continuous_apply _).abs continuous_const).inter
    (isClosed_le continuous_front.abs continuous_const)) 200 ?_).prod ?_
  · rintro y ⟨h₁, h₂⟩
    change |y 0| ≤ 4 at h₁
    change |χ y - 100| ≤ 30 at h₂
    rlinear [h₁, h₂]
  · exact (isCompact_closedBall (0 : State) 1).of_isClosed_subset
      (isClosed_le continuous_norm continuous_const) (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx)

lemma shell_box : shell ⊆ ringBox := by
  intro y
  unfold shell ringBox
  rlinear

lemma shell_or_off (hy : y 0 ∈ T₀) : y ∈ shell ∨ 30 < |front y| := by
  unfold shell
  unfold T₀ at hy
  rlinear [hy]

variable {z : X × State}

lemma core_or_off (hz : z ∈ domain T₀) : z ∈ core ∨ 30 < |front z.1| :=
  (shell_or_off hz.1).imp (fun hy => ⟨hy, hz.2.le⟩) id

def flux (y : X) (A : I → Big) (ε : ℝ) (v : State) : ℝ :=
  grad (barrier ε) y ⬝ᵥ fun i => v ⬝ᵥ A i *ᵥ v

def Strong (y : X) (A : I → Big) : Prop :=
  ∀ ε, |ε| ≤ 1 → ∀ v, v ≠ 0 → 0 < flux y A ε v

lemma Strong.pos {A} (hs : Strong y A) (v : State) (hv : v ≠ 0) :
    0 < v ⬝ᵥ A 0 *ᵥ v := by
  have h := hs 0 (by rlinear) v hv
  rw [flux, grad_barrier, zero_smul, add_zero, smul_dotProduct, clk_dot, smul_eq_mul] at h
  rlinear [h]

lemma Strong.sign {A ε s} (hs : Strong y A) (he : |ε| ≤ 1) (hp : 0 ≤ s) :
    Sign s (barrier ε) y A := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  exact mul_nonneg hp (hs ε he v hv).le

lemma flux_continuous :
    Continuous (fun p : (X × (I → Big)) × (ℝ × State) =>
      flux p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hc : Continuous (grad flex) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have : ContDiffAt ℝ ∞ (grad flex) y := flex_smooth.contDiffAt.grad (by decide)
    exact this.continuousAt
  simp only [flux, grad_barrier]
  exact (continuous_const.add
    (continuous_snd.fst.smul (hc.comp continuous_fst.fst))).dotProduct
    (continuous_pi fun i => continuous_snd.snd.dotProduct
      (((continuous_apply i).comp continuous_fst.snd).matrix_mulVec continuous_snd.snd))

lemma flux_smul (y A ε) (c : ℝ) (v : State) :
    flux y A ε (c • v) = c * (c * flux y A ε v) := by
  simp only [flux, mulVec_smul, smul_dotProduct, dotProduct_smul]
  change (_ : X) ⬝ᵥ c • c • (fun i => v ⬝ᵥ A i *ᵥ v) = _
  rw [dotProduct_smul, dotProduct_smul]
  rfl

lemma Strong.near {A} (hs : Strong y A) :
    ∀ᶠ z in 𝓝 (y, A), Strong z.1 z.2 := by
  have h : ∀ᶠ z in 𝓝 (y, A), ∀ t ∈ Icc (-1) 1 ×ˢ Metric.sphere 0 1,
      0 < flux z.1 z.2 t.1 t.2 := by
    refine (isCompact_Icc.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually ?_
    rintro ⟨ε, v⟩ ⟨he, hv⟩
    apply flux_continuous.continuousAt.eventually
    refine lt_mem_nhds (hs ε (abs_le.mpr he) v ?_)
    rintro rfl
    simp at hv
  filter_upwards [h] with z hz
  intro ε he v hv
  have hp := norm_pos_iff.mpr hv
  have ev : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : State) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  rw [← smul_inv_smul₀ hp.ne' v, flux_smul]
  exact mul_pos hp (mul_pos hp (hz (ε, _) ⟨abs_le.mp he, ev⟩))

def idle (i : I) : Big := clk i • (1 : Big)

lemma idle_symm (i) : (idle i).IsSymm :=
  isSymm_one.smul _

lemma idle_zero (i) (hi : i ≠ 0) : idle i = 0 := by
  simp [idle, clk, Energy.unit, hi]

lemma state_dot_nonneg (v : State) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma state_dot_pos {v : State} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma idle_dot (i) (v : State) :
    v ⬝ᵥ idle i *ᵥ v = (v ⬝ᵥ v) * clk i := by
  rw [idle, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

lemma idle_strong (y) : Strong y idle := by
  intro ε _ v hv
  simp only [flux, idle_dot]
  change 0 < _ ⬝ᵥ (v ⬝ᵥ v) • clk
  rw [dotProduct_smul, dot_clk, grad_barrier_t, smul_eq_mul]
  exact mul_pos (state_dot_pos hv) (by rlinear)

def gated (L : Law Index) : Law Index where
  A z := gate z.1 • L.A z + (1 - gate z.1) • idle
  f z := gate z.1 • L.f z

lemma Strong.blend {A B} (ha : Strong y A) (hb : Strong y B)
    {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : Strong y (r • A + (1 - r) • B) := by
  intro ε he v hv
  have h : 0 < r * flux y A ε v + (1 - r) * flux y B ε v := by
    rcases h₀.eq_or_lt with e|h
    · simpa [← e] using hb ε he v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h (ha ε he v hv))
        (mul_nonneg (sub_nonneg.mpr h₁) (hb ε he v hv).le)
  simp only [flux, Pi.add_apply, Pi.smul_apply, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul]
  change 0 < _ ⬝ᵥ (r • (fun i => v ⬝ᵥ A i *ᵥ v) + (1 - r) • (fun i => v ⬝ᵥ B i *ᵥ v))
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact h

lemma gated_full (L) (hz : gate z.1 = 1) :
    (gated L).A z = L.A z ∧ (gated L).f z = L.f z := by simp [gated, hz]

lemma gated_off (L) (hz : gate z.1 = 0) :
    (gated L).A z = idle ∧ (gated L).f z = 0 := by simp [gated, hz]

variable {α : Type}

structure Converges (l : Filter α) (L : α → Law Index) (L₀ : Law Index) : Prop where
  principal : TendsCOn ∞ l (fun i => (L i).A) L₀.A core
  source : TendsCOn ∞ l (fun i => (L i).f) L₀.f core

variable {l : Filter α} {L : α → Law Index} {L₀ : Law Index}

lemma Converges.gate_at (h : Converges l L L₀) (hz : z ∈ domain T₀) :
    TendsCAt ∞ l (fun i => (gated (L i)).A) (gated L₀).A z ∧
    TendsCAt ∞ l (fun i => (gated (L i)).f) (gated L₀).f z := by
  rcases core_or_off hz with hc|ho
  · have g : TendsCAt ∞ l (fun _ z => gate z.1) (fun z => gate z.1) z :=
      (gate_smooth.comp contDiff_fst).contDiffAt.tendsCAt
    exact ⟨(g.smul (h.principal z hc)).add ((tendsCAt_fixed.sub g).smul tendsCAt_fixed),
      g.smul (h.source z hc)⟩
  · have e : ∀ᶠ t in 𝓝 z, gate t.1 = 0 :=
      continuous_fst.continuousAt.eventually ((front_gt ho).mono fun _ ht => gate_zero ht)
    exact ⟨tendsCAt_fixed.congr
        ((tendsto_snd.eventually e).mono fun _ ht => (gated_off _ ht).1.symm)
        (e.mono fun _ ht => (gated_off _ ht).1.symm),
      tendsCAt_fixed.congr
        ((tendsto_snd.eventually e).mono fun _ ht => (gated_off _ ht).2.symm)
        (e.mono fun _ ht => (gated_off _ ht).2.symm)⟩

/-- Conditions tested on the compact core of the ungated system. -/
structure Clean (L : Law Index) : Prop where
  principal : ∀ z ∈ core, ContDiffAt ℝ ∞ L.A z
  source : ∀ z ∈ core, ContDiffAt ℝ ∞ L.f z
  sym : ∀ z ∈ core, ∀ i, (L.A z i).IsSymm

structure Positive (L : Law Index) : Prop extends Clean L where
  strong : ∀ z ∈ core, Strong z.1 (L.A z)

lemma Clean.stationary (h : Clean L₀) (l : Filter α) :
    Converges l (fun _ => L₀) L₀ where
  principal z hz := (h.principal z hz).tendsCAt
  source z hz := (h.source z hz).tendsCAt

lemma Positive.on_domain (h : Positive L₀) (hz : z ∈ domain T₀) :
    Strong z.1 ((gated L₀).A z) := by
  rcases core_or_off hz with hc|ho
  · exact (h.strong z hc).blend (idle_strong _) (gate_nonneg _) (gate_le _)
  · rw [(gated_off _ (gate_zero ho.le)).1]
    exact idle_strong _

lemma Positive.good (h : Positive L₀) : Good (gated L₀) T₀ 200 where
  smooth_A _ hz := ((h.stationary (⊥ : Filter Unit)).gate_at hz).1.contDiffAt.contDiffWithinAt
  smooth_f _ hz := ((h.stationary (⊥ : Filter Unit)).gate_at hz).2.contDiffAt.contDiffWithinAt
  sym z hz i := by
    rcases core_or_off hz with hc|ho
    · exact ((h.sym z hc i).smul (gate z.1)).add ((idle_symm i).smul (1 - gate z.1))
    · rw [(gated_off _ (gate_zero ho.le)).1]; exact idle_symm _
  pos _ hz := (h.on_domain hz).pos
  far z _ hz := by
    rw [(gated_off _ (gate_far hz)).1]
    exact ⟨(gated_off _ (gate_far hz)).2, idle_zero⟩

lemma Converges.positive (h : Converges l L L₀) (hp : Positive L₀)
    (hc : ∀ᶠ i in l, Clean (L i)) : ∀ᶠ i in l, Positive (L i) := by
  have s : ∀ᶠ i in l, ∀ z ∈ core, Strong z.1 ((L i).A z) :=
    core_compact.eventually_all fun z hz =>
      (tendsto_snd.fst_nhds.prodMk_nhds (h.principal z hz).tendsto).eventually
        (hp.strong z hz).near
  exact (hc.and s).mono fun _ h => ⟨h.1, h.2⟩

def evolution (L : Law Index) : X → State :=
  Classical.epsilon (Sol (gated L) T 200 2)

structure Success (L : Law Index) : Prop extends Positive L where
  sol : Sol (gated L) T 200 2 (evolution L)

lemma Success.good_T (h : Success L₀) : Good (gated L₀) T 200 :=
  h.good.mono T_sub

lemma domain_sub : domain (ι := Index) T ⊆ domain T₀ :=
  fun _ hz => ⟨T_sub hz.1, hz.2⟩

lemma Converges.evolution_tends [PDE.Dust.API] (h : Converges l L L₀)
    (hp : Positive L₀) {u} (hu : Sol (gated L₀) T 200 2 u)
    (hs : ∀ᶠ i in l, Success (L i)) :
    TendsCOn ∞ l (fun i => evolution (L i)) u (PDE.slab T) :=
  hu.tends isOpen_Ioo ordConnected_Ioo two_T (hp.good.mono T_sub)
    (hs.mono fun _ hi => hi.good_T) (fun _ hz => (h.gate_at (domain_sub hz)).1)
    (fun _ hz => (h.gate_at (domain_sub hz)).2) (hs.mono fun _ hi => hi.sol)

lemma Converges.success [PDE.Dust.API] (h : Converges l L L₀)
    (hp : Positive L₀) {u} (hu : Sol (gated L₀) T₀ 200 2 u)
    (hc : ∀ᶠ i in l, Clean (L i)) : ∀ᶠ i in l, Success (L i) := by
  have e := h.positive hp hc
  have hi : Icc (-1) 3 ⊆ T₀ := by intro t; unfold T₀; rlinear
  obtain ⟨v, _, hv⟩ := PDE.Dust.API.solve isOpen_Ioo hi two_T hp.good hu
    (e.mono fun _ hi => hi.good) (fun _ hz => (h.gate_at hz).1)
    (fun _ hz => (h.gate_at hz).2)
  exact (e.and hv).mono fun i h => ⟨h.1, Classical.epsilon_spec ⟨v i, h.2⟩⟩

/-! ## The limit system

In the limit each component (in an adapted basis) is stationary
or transported along the radial direction.
-/

def line (y : X) : M4 := vecMulVec (axis y) (axis y)
def projector (y : X) : Big := blocks (0, line y, 1)

lemma projector_symm (y) : (projector y).IsSymm :=
  blocks_symm _ (by ext; exact mul_comm ..)

lemma projector_smooth (hy : 0 < χ y) : ContDiffAt ℝ ∞ projector y := by
  have a := contDiffAt_pi.mp (smooth_axis hy)
  have c : ContDiffAt ℝ ∞ line y :=
    contDiffAt_matrix.mpr fun i j => (a i).mul (a j)
  exact blocks.contDiff.comp_contDiffAt y
    (contDiffAt_const.prodMk (c.prodMk contDiffAt_const))

lemma line_mul (y) (v : X) : line y *ᵥ v = (axis y ⬝ᵥ v) • axis y := by
  rw [line, vecMulVec_mulVec]
  exact funext fun _ => mul_comm ..

lemma projector_idem (hy : 0 < χ y) (v) :
    projector y *ᵥ (projector y *ᵥ v) = projector y *ᵥ v := by
  unfold projector
  apply state_ext
  · intro q
    simp only [blocks_p, zero_mul]
  · intro q
    simp only [blocks_z, line_mul, dotProduct_smul, axis_unit hy, smul_eq_mul, mul_one]
  · simp only [blocks_l, one_mul]

lemma projector_bounds (hy : 0 < χ y) (v) :
    v ⬝ᵥ projector y *ᵥ v ∈ Icc 0 (v ⬝ᵥ v) := by
  have e : (projector y *ᵥ v) ⬝ᵥ (projector y *ᵥ v) = v ⬝ᵥ projector y *ᵥ v := by
    have h := vecMul_transpose (projector y) v
    rw [(projector_symm y).eq] at h
    nth_rw 1 [← h]
    rw [← dotProduct_mulVec, projector_idem hy]
  refine ⟨e ▸ state_dot_nonneg _, ?_⟩
  have h := state_dot_nonneg (v - projector y *ᵥ v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e, dotProduct_comm (projector y *ᵥ v) v] at h
  rlinear [h]

def model : Law Index where
  A z i := idle i + axis z.1 i • projector z.1
  f _ := 0

lemma model_time (z) : model.A z 0 = 1 := by
  simp only [model, idle, clk_0, one_smul, axis_0, zero_smul, add_zero]

lemma model_space (z) (j : Fin 3) :
    model.A z j.succ = n z.1 j • projector z.1 := by
  simp only [model, idle_zero _ (Fin.succ_ne_zero j), axis_succ, zero_add]

lemma model_dot (z v) :
    (fun i => v ⬝ᵥ model.A z i *ᵥ v) =
      (v ⬝ᵥ v) • clk + (v ⬝ᵥ projector z.1 *ᵥ v) • axis z.1 := by
  funext i
  simp only [model, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, idle_dot,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (axis _ _)]

lemma model_positive : Positive model where
  principal z hz := by
    have hy := ringBox_pos (shell_box hz.1)
    exact contDiffAt_pi.mpr fun i => contDiffAt_const.add
      (((contDiffAt_pi.mp (smooth_axis hy) i).comp z (f := Prod.fst) contDiffAt_fst).smul
        ((projector_smooth hy).comp z (f := Prod.fst) contDiffAt_fst))
  source _ _ := contDiffAt_const
  sym z _ i := (idle_symm i).add ((projector_symm _).smul (axis z.1 i))
  strong z hz := by
    have hy := ringBox_pos (shell_box hz.1)
    intro ε he v hv
    rw [flux, model_dot, dotProduct_add, dotProduct_smul, dot_clk, grad_barrier_t,
      dotProduct_smul, grad_barrier, grad_flex (by rlinear [hz.1.2]), add_dotProduct,
      smul_dotProduct, clk_dot, axis_0, smul_zero, zero_add, smul_dotProduct,
      axis_unit hy, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    obtain ⟨a, b⟩ := projector_bounds hy v
    rlinear [mul_le_mul_of_nonneg_left (abs_le.mp he).1 a, b, state_dot_pos hv]

lemma model_sol : Sol (gated model) T₀ 200 2 (fun _ => 0) :=
  Sol.zero fun _ _ => smul_zero _

lemma Converges.to_model [PDE.Dust.API] (h : Converges l L model)
    (hc : ∀ᶠ i in l, Clean (L i)) :
    (∀ᶠ i in l, Success (L i)) ∧
    TendsCOn ∞ l (fun i => evolution (L i)) (fun _ => 0) (PDE.slab T) :=
  have hs := h.success model_positive model_sol hc
  ⟨hs, h.evolution_tends model_positive (model_sol.mono T_sub) hs⟩

/-! ## A program in physical space -/

structure Program where
  flat : X → M4
  pulse : X → M4
  knob : ℝ
  k : ℝ

variable [Request] [Design] [Moment]

def R : ℝ := d ^ (S 505 : ℝ)
def amp : ℝ := m / R ^ 2
def load : ℝ := m / (R * r1 ^ 2)

lemma R_pos : 0 < R := Real.rpow_pos_of_pos d_pos _
lemma amp_pos : 0 < amp := div_pos m_pos (pow_pos R_pos _)
lemma load_pos : 0 < load := div_pos m_pos (mul_pos R_pos (pow_pos r1_pos _))

def κ (x : X) := rise (τ x)

lemma smooth_κ : ContDiff ℝ ∞ κ := rise_smooth.comp smooth_τ

variable {x : X}

lemma κ_lo (hx : τ x < 0.7) : κ x = 0 ∧ grad κ x = 0 := by
  have e : κ =ᶠ[𝓝 x] (fun _ => 0) :=
    (smooth_τ.continuous.continuousAt.eventually (ge_mem_nhds hx)).mono fun _ h => rise_zero h
  exact ⟨e.self_of_nhds, (grad_congr e).trans (grad_const ..)⟩

lemma κ_hi (hx : 0.8 < τ x) : κ x = 1 ∧ grad κ x = 0 := by
  have e : κ =ᶠ[𝓝 x] (fun _ => 1) :=
    (smooth_τ.continuous.continuousAt.eventually (le_mem_nhds hx)).mono fun _ h => rise_one h
  exact ⟨e.self_of_nhds, (grad_congr e).trans (grad_const ..)⟩

def Fresh (G : X → M4) : Prop :=
  ∀ x ∈ wide, Regular G x ∧ stress G x = 0

lemma Fresh.regular {G} (h : Fresh G) (hx : x ∈ wide) : Regular G x :=
  (h x hx).1

lemma Fresh.calm {G} (h : Fresh G) (hx : x ∈ wide) : stress G =ᶠ[𝓝 x] (fun _ => 0) :=
  (wide_open.eventually_mem hx).mono fun x hx => (h x hx).2

omit [Request] [Design] [Moment] in
lemma stress_congr {g G : X → M4} (e : g =ᶠ[𝓝 x] G) : stress g x = stress G x := by
  rw [stress, stress, grad_congr (e.eventually_nhds.mono fun _ h => grad_congr h),
    grad_congr e, e.self_of_nhds]

namespace Program

variable (p : Program)

def factor (x : X) := 1 - (1 - p.knob) * band (ret x)

def blend (x : X) := p.flat x + p.factor x • (p.pulse x - p.flat x)

def rig : Setup where
  B := p.blend
  ψ := forward p.k
  a := amp
  δ := h
  s := weight p.k
  Y := Y p.k
  D := coframe p.k
  b := load
  κ := κ
  e := ray
  dual := dual
  gap := Δ p.k

def raw : Law Index where
  A z := p.rig.A (back p.k z.1) z.2
  f z := p.rig.f (back p.k z.1) z.2

def state : X → State := evolution p.raw

def out : X → M4 := p.rig.G p.state

lemma out_apply (x) :
    p.out x = p.blend x + amp • increment (p.state (forward p.k x)) := rfl

lemma align (hx : p.knob = 1 ∨ 0.02 ≤ |ret x|) : p.blend x = p.pulse x := by
  have : p.factor x = 1 := by
    rcases hx with h|h
    · simp [factor, h]
    · simp [factor, band_zero h]
  rw [blend, this, one_smul, add_sub_cancel]

lemma align_germ (hx : p.knob = 1 ∨ 0.02 < |ret x|) :
    p.blend =ᶠ[𝓝 x] p.pulse := by
  rcases hx with h|h
  · exact Eventually.of_forall fun _ => align _ (.inl h)
  exact (continuous_ret.abs.continuousAt.eventually (le_mem_nhds h)).mono
    fun _ h => align _ (.inr h)

structure Seeds : Prop where
  flat : Fresh p.flat
  pulse : Fresh p.pulse
  spaced : Spaced
  small : h < 0.5

structure Prepared : Prop extends p.Seeds where
  sliced : ∀ x ∈ wide, ∀ v, ‖v‖ ≤ 2 → Sliced (p.rig.val x v)

structure Runs : Prop extends p.Prepared where
  success : Success p.raw

variable {p}

lemma Seeds.symm (h : p.Seeds) (hx : x ∈ wide) : (p.blend x).IsSymm :=
  have a := (h.flat.regular hx).isSymm
  a.add (((h.pulse.regular hx).isSymm.sub a).smul (p.factor x))

lemma Seeds.val_symm (h : p.Seeds) (hx : x ∈ wide) (v) : (p.rig.val x v).IsSymm :=
  p.rig.val_symm (h.symm hx) v

lemma Prepared.slice (h : p.Prepared) (hx : x ∈ wide) : Sliced (p.blend x) :=
  (congrArg Sliced p.rig.val_zero).mp (h.sliced x hx 0 (by simp))

/-! ## Continuous variation -/

structure Motion (l : Filter α) (i₀ : α) (w : α → Program) : Prop where
  flat : TendsCOn ∞ l (fun i => (w i).flat) (w i₀).flat wide
  pulse : TendsCOn ∞ l (fun i => (w i).pulse) (w i₀).pulse wide
  knob : Tendsto (fun i => (w i).knob) l (𝓝 (w i₀).knob)
  k : Tendsto (fun i => (w i).k) l (𝓝 (w i₀).k)

lemma Seeds.motion (h : p.Seeds) : Motion ⊥ () (fun _ => p) where
  flat _ hx := (h.flat.regular hx).contDiffAt.tendsCAt
  pulse _ hx := (h.pulse.regular hx).contDiffAt.tendsCAt
  knob := tendsto_const_nhds
  k := tendsto_const_nhds

variable {i₀ : α} {w : α → Program}

lemma Motion.blend (m : Motion l i₀ w) (hg : Spaced) (hx : x ∈ wide) :
    Moves ⟨l, i₀, x⟩ (fun i => (w i).blend) := by
  have b := band_smooth.comp_contDiffAt x (smooth_ret (wide_pos hg hx))
  have c : Moves ⟨l, i₀, x⟩ (fun i => (w i).factor) :=
    (Moves.const _).sub (((Moves.const _).sub (Moves.param m.knob)).mul (Moves.fixed b))
  exact (m.flat x hx).add (c.tends.smul ((m.pulse x hx).sub (m.flat x hx)))

lemma Seeds.smooth (h : p.Seeds) (hx : x ∈ wide) : ContDiffAt ℝ ∞ p.blend x :=
  (h.motion.blend h.spaced hx).smooth

lemma Prepared.regular (h : p.Prepared) (hx : x ∈ wide) : Regular p.blend x where
  contDiffAt := h.smooth hx
  eventually_isSymm := (wide_open.eventually_mem hx).mono fun _ hy => h.symm hy
  det_ne := (h.slice hx).det_ne

lemma Motion.moving (m : Motion l i₀ w) (hg : (w i₀).Prepared) (hx : x ∈ wide) :
    Setup.Moving ⟨l, i₀, x⟩ (fun i => (w i).rig) :=
  have hy := wide_pos hg.spaced hx
  have a : Moves ⟨l, i₀, x⟩ (fun i y => ((w i).k, y)) :=
    (Moves.param m.k).pair (Moves.fixed contDiffAt_id)
  have f := a.post (smooth_forward _ hy)
  have u := a.post (smooth_Y _ hy)
  have d := a.post (smooth_coframe _ hy)
  have g := a.post (smooth_Δ _ hy)
  { metric := m.blend hg.spaced hx
    coords := f
    mul := u
    coframe := d
    cutoff := Moves.fixed smooth_κ.contDiffAt
    dust := fun j => Moves.fixed (smooth_ray hy j)
    smooth_dual := Moves.fixed (smooth_dual hy)
    gap := g
    scale := g.mul (Moves.const _)
    a := Moves.const _
    b := Moves.const _
    δ := Moves.const _
    sound := {
      regular := hg.regular hx
      coords := f.smooth
      mul := u.smooth
      coframe := d.smooth
      cutoff := smooth_κ.contDiffAt
      dust := smooth_ray hy
      smooth_dual := smooth_dual hy
      basis := ray_dual x
      a_ne := amp_pos.ne'
      δ_ne := h_pos.ne'
      b_ne := load_pos.ne'
      s_ne := (weight_pos ..).ne'
      gap_ne := (Δ_pos ..).ne' } }

lemma Motion.raw_move (m : Motion l i₀ w) (hg : (w i₀).Prepared) (hz : z.1 ∈ ringBox)
    (hv : ‖z.2‖ ≤ 2) :
    Moves ⟨l, i₀, z⟩ (fun i => (w i).raw.A) ∧
    Moves ⟨l, i₀, z⟩ (fun i => (w i).raw.f) := by
  have hx := back_wide hg.spaced (w i₀).k hz
  have d : Setup.MovingAt ⟨l, i₀, z⟩ (fun i => (w i).rig)
      (fun i t => back (w i).k t.1) (fun _ t => t.2) := {
    point := ((Moves.param m.k).pair (Moves.fixed contDiffAt_fst)).post
      (smooth_back _ (ringBox_pos hz))
    state := Moves.fixed contDiffAt_snd
    data := m.moving hg hx
    det := (hg.sliced _ hx _ hv).det_ne
  }
  exact ⟨d.principal_move, d.source_move⟩

lemma Motion.converges (m : Motion l i₀ w) (hg : (w i₀).Prepared) :
    Converges l (fun i => (w i).raw) (w i₀).raw where
  principal _ hz := (m.raw_move hg (shell_box hz.1) (le_trans hz.2 (by rlinear))).1.tends
  source _ hz := (m.raw_move hg (shell_box hz.1) (le_trans hz.2 (by rlinear))).2.tends

lemma Prepared.smooth_raw (h : p.Prepared) (hz : z.1 ∈ ringBox) (hv : ‖z.2‖ ≤ 2) :
    ContDiffAt ℝ ∞ p.raw.A z ∧ ContDiffAt ℝ ∞ p.raw.f z :=
  have d := h.motion.raw_move h hz hv
  ⟨d.1.smooth, d.2.smooth⟩

lemma Prepared.clean (h : p.Prepared) : Clean p.raw where
  principal _ hz := (h.smooth_raw (shell_box hz.1) (le_trans hz.2 (by rlinear))).1
  source _ hz := (h.smooth_raw (shell_box hz.1) (le_trans hz.2 (by rlinear))).2
  sym _ hz := p.rig.symm_A (h.symm (back_wide h.spaced _ (shell_box hz.1))) _

lemma Motion.state [PDE.Dust.API] (m : Motion l i₀ w) (hg : (w i₀).Runs)
    (hs : ∀ᶠ i in l, (w i).Runs) :
    TendsCOn ∞ l (fun i => (w i).state) (w i₀).state (PDE.slab T) :=
  (m.converges hg.toPrepared).evolution_tends hg.success.toPositive hg.success.sol
    (hs.mono fun _ hi => hi.success)

lemma Motion.out [PDE.Dust.API] (m : Motion l i₀ w) (hg : (w i₀).Runs)
    (hs : ∀ᶠ i in l, (w i).Runs) (hx : x ∈ wide) (ht : forward (w i₀).k x 0 ∈ T) :
    TendsCAt ∞ l (fun i => (w i).out) (w i₀).out x :=
  have d := m.moving hg.toPrepared hx
  have u : Moves ⟨l, i₀, x⟩ (fun i y => (w i).state (forward (w i).k y)) :=
    d.coords.tends.andThen (m.state hg hs _ ht)
  (d.metric.add (d.a.smul (u.via increment))).tends

/-! ## Support of the evolution -/

lemma Seeds.calm (h : p.Seeds) (hx : x ∈ wide) (he : p.knob = 1 ∨ 0.02 < |ret x|) :
    stress p.blend x = 0 ∧ grad (stress p.blend) x = 0 := by
  have e : stress p.blend =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(p.align_germ he).eventually_nhds, h.pulse.calm hx] with y e hy
    exact (stress_congr e).trans hy
  exact ⟨e.self_of_nhds, (grad_congr e).trans (grad_const ..)⟩

lemma Seeds.dry (h : p.Seeds) (hy : y 0 ∈ T)
    (he : p.knob = 1 ∨ 3.4 < 2 * y 0 + |front y|) :
    (gated p.raw).f (y, 0) = 0 := by
  rcases shell_or_off (T_sub hy) with hc|ho
  · have hx := back_wide h.spaced p.k (shell_box hc)
    have a := links_box h.spaced p.k (shell_box hc)
    have s : (p.knob = 1 ∨ 0.02 < |ret (back p.k y)|) ∨ 0.8 < τ (back p.k y) := by
      rlinear [he, a.close, a.close_time]
    have z : p.raw.f (y, 0) = 0 :=
      p.rig.f_zero (s.imp (h.calm hx) κ_hi)
    simp only [gated, z, smul_zero]
  · exact (gated_off (z := (y, 0)) p.raw (gate_zero ho.le)).2

lemma Runs.same [PDE.Dust.API] (h : p.Runs) (he : p.knob = 1) (hy : y 0 ∈ T) :
    p.state y = 0 :=
  API.unique isOpen_Ioo ordConnected_Ioo two_T h.success.good_T h.success.sol
    (Sol.zero fun _ hy => h.dry hy (.inl he)) hy

omit [Request] [Design] [Moment] in
lemma barrier_hit {ε : ℝ} (he : |ε| ≤ 1) (hb : 0 < barrier ε y) :
    3.4 < 2 * y 0 + |front y| := by
  have h : ε * flex y ≤ |front y| := by
    apply (le_abs_self _).trans
    rw [abs_mul, flex, soft, abs_mul, abs_of_nonneg (crop_nonneg _)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (crop_nonneg _)) he).trans
      (mul_le_of_le_one_right (abs_nonneg _) (crop_le _))
  simp only [barrier, smul_eq_mul] at hb
  rlinear [hb, h]

lemma Runs.vanish_aux [PDE.Dust.API] (h : p.Runs)
    (ht : y 0 ∈ Icc (-0.5) 2)
    {ε : ℝ} (he : |ε| ≤ 1) (hb : 0 < barrier ε y) :
    p.state y = 0 := by
  have i : uIcc (-0.5) 2 ⊆ T := by
    rw [uIcc_of_le (by rlinear)]
    intro s; unfold T; rlinear
  refine API.support isOpen_Ioo i h.success.good_T h.success.sol
    (fun _ _ => (smooth_barrier ε).contDiffAt.of_le (by decide)) ?_
    (fun _ hz hp => h.dry (i hz) (.inr (barrier_hit he hp))) y (Icc_subset_uIcc ht) hb
  exact fun z hz _ => (h.success.on_domain (z := (z, _))
    ⟨T_sub (i hz), h.success.sol.small z (i hz)⟩).sign
    he (by rlinear)

lemma Runs.vanish [PDE.Dust.API] (h : p.Runs)
    (ht : y 0 ∈ Icc (-0.5) 2) (hr : |front y| ≤ 20)
    (he : 3.4 < 2 * y 0 + |front y|) :
    p.state y = 0 := by
  have a : 0 < barrier 1 y ∨ 0 < barrier (-1) y := by
    simp only [barrier, flex_eq (show |front y| ≤ 40 by rlinear [hr]), smul_eq_mul]
    rlinear [he]
  exact a.elim (h.vanish_aux ht (by rlinear)) (h.vanish_aux ht (by rlinear))

end Program

/-! ## The physical recovery slab -/

def site : Set X :=
  {x | τ x ∈ Icc (-0.05) 0.9 ∧ |ρ x| ≤ 10}

def neighborhood : Set X :=
  {x | τ x ∈ Ioo (-0.1) 0.95 ∧ |ρ x| < 11}

lemma site_sub : site ⊆ neighborhood := by intro x; unfold site neighborhood; rlinear

lemma neighborhood_open : IsOpen neighborhood :=
  (isOpen_Ioo.preimage smooth_τ.continuous).inter
    (isOpen_lt continuous_ρ.abs continuous_const)

lemma neighborhood_wide : neighborhood ⊆ wide := by
  intro x
  unfold neighborhood wide ret
  rlinear

lemma site_wide : site ⊆ wide := site_sub.trans neighborhood_wide

lemma le_plus {w z} : w ≤ plus z ↔ offset w ≤ z := by
  rw [← offset_strict.le_iff_le, offset_plus]

lemma plus_le {w z} : plus z ≤ w ↔ z ≤ offset w := by
  rw [← offset_strict.le_iff_le, offset_plus]

lemma plus_lt {w z} : plus z < w ↔ z < offset w := by
  rw [← offset_strict.lt_iff_lt, offset_plus]

lemma lt_plus {w z} : w < plus z ↔ offset w < z := by
  rw [← offset_strict.lt_iff_lt, offset_plus]

lemma site_compact : IsCompact site := by
  apply shell_compact ((isClosed_Icc.preimage smooth_τ.continuous).inter
    (isClosed_le continuous_ρ.abs continuous_const)) (max (-(plus (-10))) (plus 10))
  intro x hx
  change x ∈ site at hx
  have a : plus (-10) ≤ x 0 := plus_le.mpr (show -10 ≤ τ x by rlinear [hx.1])
  have b : x 0 ≤ plus 10 := le_plus.mpr (show τ x ≤ 10 by rlinear [hx.1])
  have c : χ x ≤ plus 10 := le_plus.mpr (show ρ x ≤ 10 by rlinear [hx.2])
  rlinear [a, b, c]

lemma forward_zone (hg : Spaced) (k) (hx : x ∈ neighborhood) :
    forward k x 0 ∈ Icc (-0.5) 2 ∧ |front (forward k x)| ≤ 20 := by
  have a := links_wide hg k (neighborhood_wide hx)
  rlinear (expand := [neighborhood, ret]) [a.close_time, a.close, hx]

lemma forward_T (hg : Spaced) (k) (hx : x ∈ neighborhood) :
    forward k x 0 ∈ T := by
  unfold T
  rlinear [(forward_zone hg k hx).1]

namespace Program.Runs

variable {p : Program} (h : p.Runs)
include h

lemma sol : Sol (gated p.raw) T 200 2 p.state := h.success.sol

lemma small_state (hx : x ∈ neighborhood) : ‖p.rig.here p.state x‖ < 1 :=
  h.sol.small _ (forward_T h.spaced p.k hx)

lemma sliced_out (hx : x ∈ neighborhood) : Sliced (p.out x) :=
  h.sliced x (neighborhood_wide hx) _ ((h.small_state hx).le.trans (by rlinear))

lemma solved (hx : x ∈ neighborhood) : p.rig.Solved p.state x := by
  have a := links_wide h.spaced p.k (neighborhood_wide hx)
  let y := forward p.k x
  have ht := forward_T h.spaced p.k hx
  have hg : gate y = 1 := gate_one (forward_zone h.spaced p.k hx).2
  have ea (v) : (gated p.raw).A (y, v) = p.rig.A x v := by
    rw [(gated_full (z := (y, v)) _ hg).1]
    change p.rig.A (back p.k y) v = _
    rw [a.come]
  have ef (v) : (gated p.raw).f (y, v) = p.rig.f x v := by
    rw [(gated_full (z := (y, v)) _ hg).2]
    change p.rig.f (back p.k y) v = _
    rw [a.come]
  exact {
    toSound := (h.motion.moving h.toPrepared (neighborhood_wide hx)).sound
    solution := h.sol.smooth.contDiffAt ((PDE.isOpen_slab isOpen_Ioo).mem_nhds ht)
    eqn := by rw [← ea, ← ef]; exact h.sol.eqn y ht
    pos := by
      rw [← ea]
      exact h.success.good_T.pos (y, p.state y) ⟨ht, h.small_state hx⟩
    nonsing := (h.sliced_out hx).det_ne
  }

variable [PDE.Dust.API]

lemma at_side (hx : x ∈ neighborhood)
    (he : 0.87 < τ x ∨ 6 < |ρ x|) :
    p.rig.here p.state x = 0 := by
  have a := links_wide h.spaced p.k (neighborhood_wide hx)
  obtain ⟨ht, hr⟩ := forward_zone h.spaced p.k hx
  apply h.vanish ht hr
  rlinear (expand := [ret]) [a.close_time, a.close, he, hx.1]

lemma edge (hx : x ∈ site) :
    p.rig.here p.state =ᶠ[𝓝 x] 0 ∨
    (x 0 < plus 0.9 ∧ ∀ᶠ y in 𝓝 x, plus (-0.05) ≤ y 0 → y ∈ site) := by
  by_cases he : 0.87 < τ x ∨ 6 < |ρ x|
  · have ho : IsOpen {x | 0.87 < τ x ∨ 6 < |ρ x|} :=
      (isOpen_lt continuous_const smooth_τ.continuous).union
        (isOpen_lt continuous_const continuous_ρ.abs)
    exact .inl (((neighborhood_open.eventually_mem (site_sub hx)).and
      (ho.eventually_mem he)).mono fun _ e => h.at_side e.1 e.2)
  have ht : τ x < 0.9 := by rlinear [he]
  have hr : |ρ x| < 10 := by rlinear [he]
  refine .inr ⟨lt_plus.mpr ht, ?_⟩
  filter_upwards [smooth_τ.continuous.continuousAt.eventually (ge_mem_nhds ht),
    continuous_ρ.abs.continuousAt.eventually (ge_mem_nhds hr)] with y ht hr hy
  exact ⟨⟨plus_le.mp hy, ht⟩, hr⟩

lemma solvedOn : p.rig.SolvedOn p.state (plus (-0.05)) (plus 0.9) site where
  compact := site_compact
  le := by rw [plus_le, offset_plus]; rlinear
  time _ hx := ⟨plus_le.mpr hx.1.1, le_plus.mpr hx.1.2⟩
  edge _ hx := h.edge hx
  near _ hx := (neighborhood_open.eventually_mem (site_sub hx)).mono fun _ => h.solved
  sliced _ hx := h.sliced_out (site_sub hx)
  scale_gap _ hx :=
    have d := h.motion.moving h.toPrepared (site_wide hx)
    ⟨d.scale.smooth, d.gap.smooth⟩
  time_pos _ _ := ⟨Y_pos .., fun _ => ray_pos ..⟩

lemma agree (hx : x ∈ neighborhood) (he : p.knob = 1 ∨ ρ x ≤ -7) :
    p.out x = p.pulse x := by
  refine (p.rig.G_zero p.state ?_).trans (p.align ?_)
  · rcases he with e|e
    · exact h.same e (forward_T h.spaced p.k hx)
    · exact h.at_side hx (.inr (by rlinear [e]))
  · rlinear (expand := [ret]) [he, hx.1]

variable [Barrier]

lemma clear : ∀ x ∈ site, ρ x < 0.4 → p.rig.l p.state x = 0 := by
  let φ (x) := 0.4 + (-1 : ℝ) • ρ x
  have pos {x} : 0 < φ x ↔ ρ x < 0.4 := by simp only [φ, smul_eq_mul]; rlinear
  intro x hx hr
  have hp y (hy : y ∈ site) := wide_pos h.spaced (site_wide hy)
  refine h.solvedOn.clear ?_ ?_ ?_ x hx (pos.mpr hr)
  · exact fun y hy => contDiffAt_const.add
      (((smooth_ρ (hp y hy)).of_le (by decide)).const_smul _)
  · intro y hy i
    unfold φ
    rw [grad_add, grad_const, zero_add, grad_const_smul, grad_ρ (hp y hy),
      dotProduct_smul, dotProduct_smul, neg_one_smul, neg_nonneg, smul_eq_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r1_pos.le)
        (ray_in (hp y hy) h.small i).le
    · exact differentiableAt_const _
    · exact ((smooth_ρ (hp y hy)).differentiableAt (by simp)).const_smul (-1 : ℝ)
  · intro y hy hp
    by_cases ht : τ y < 0.7
    · exact .inr (κ_lo ht)
    exact .inl (h.calm (site_wide hy) (.inr (by rw [ret]; rlinear [pos.mp hp, ht])))

variable [PDE.FinitePropagation] [PDE.Ein.Reduction]

lemma vacuum (hx : x ∈ site) (ht : τ x ∈ Ioo (-0.05) 0.7) (hr : ρ x < 0.4) :
    Coord.ricci p.out x = (-3 : ℝ) • p.out x :=
  h.solvedOn.vacuum hx (plus_lt.mpr ht.1) (h.clear x hx hr) (κ_lo ht.2).1

end Program.Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
