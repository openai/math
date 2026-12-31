module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.CountAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conformal rigidity and counting

`lem:einstein-immersion`, continuation principle and `lem:immersion-count`.

For the dimension-four algebra (nonzero Weyl contraction implies trivial
vector kernel), we avoid normal forms/frames: a kernel vector yields a
trace-free `(2,3)` double form; dimension forces vanishing.
See `DoubleForm.kernel_test`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
section
open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Rigidity
open SmoothBranching.Extensions
open scoped TensorRing.Gen
open Coord Curvature
local notation "I" => Fin 4

/-! ### Weyl kernel test -/

def W (g : V 4 → Mat 4 4) (x : V 4) := raise (g x) (weyl g x)
def square (g : V 4 → Mat 4 4) (x : V 4) := contract (W g x) (W g x)

section
variable {g : V 4 → Mat 4 4} {x : V 4}

lemma trace (hg : IsMetricAt 2 g x) (j l : I) :
    ∑ i, W g x i j i l = 0 := by
  simp only [W, raise]
  tensor_ring! [hg.trace_weyl]
lemma raise_eq (hg : IsMetricAt 2 g x) {Λ : ℝ} (ric : ricci g x = Λ • g x)
    (i j k l : I) :
    raise (g x) (riemann g x) i j k l = W g x i j k l + Λ / 3 *
      ((if i = k then 1 else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  simp only [W, raise, weyl, Pi.sub_apply, kulkarni, (hg.schouten_eq_iff Λ).mpr ric,
    Matrix.smul_apply]
  tensor_ring! [inv_mul_delta hg.det_ne]

lemma square_cont (hg : IsMetricAt 2 g x) :
    ContinuousAt (square g) x := by
  have w := hg.weyl_contDiffAt (s := 0) le_rfl
  have h := contDiffAt_matrix.mp
    ((hg.contDiffAt.matrix_inv hg.det_ne).of_le (show (0 : ℕ∞ω) ≤ 2 by decide))
  have c (i j k l) : ContDiffAt ℝ 0 (fun y => W g y i j k l) x :=
    by
      unfold W raise
      exact .sum fun a _ => .sum fun b _ => ((h i a).mul (h j b)).mul (w.t4 a b k l)
  unfold square contract
  exact ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    (.sum fun i _ => .sum fun j _ => .sum fun k _ => .sum fun l _ =>
      (c i j k l).mul (c k l i j))

variable [CurvatureAPI]

lemma skew₁ (hg : IsMetricAt 2 g x) (i j k l : I) :
    W g x i j k l = -W g x j i k l := by
  simp only [W, raise]
  tensor_ring! [hg.weyl_skew_left]
lemma skew₂ (hg : IsMetricAt 2 g x) (i j k l : I) :
    W g x i j k l = -W g x i j l k := by
  simp only [W, raise]
  tensor_ring! [hg.weyl_skew_right]

lemma square_eq (hg : IsMetricAt 2 g x) {Λ : ℝ} (ric : ricci g x = Λ • g x) :
    square g x = K g x - 8 * Λ ^ 2 / 3 := by
  have swap : swapped (riemann g x) = riemann g x := by
    funext i j k l
    exact hg.riemann_swap ..
  simp only [square, K, k, swap, contract, raise_eq hg ric]
  tensor_ring! [trace hg, skew₁ hg, skew₂ hg]

lemma test (hg : IsMetricAt 2 g x) {u : V 4 → ℝ}
    (hne : square g x ≠ 0)
    (ker : ∀ j k l, ∑ i, weyl g x i j k l * gradUp g u x i = 0)
    (i : I) : pd i u x = 0 := by
  refine congrFun (DoubleForm.kernel_test (W g x) (skew₁ hg) (skew₂ hg) (trace hg)
    hne (fun j => pd j u x) ?_) i
  intro j k l
  calc
    _ = ∑ b, (g x)⁻¹ j b * ∑ a, weyl g x a b k l * gradUp g u x a := by
      simp only [W, raise, gradUp_apply]
      tensor_ring! [hg.isSymm.inv.apply]
    _ = 0 := by simp only [ker, mul_zero, Finset.sum_const_zero]

end

/-! ### Continuation -/

section
open Metric
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
/-- Continuation for homogeneous first-order systems, via the mean value theorem
on a small ball (sup norm contraction). -/
theorem eventually_zero_of_pd_linear
    (z : κ → (ι → ℝ) → ℝ)
    (A : ι → κ → κ → (ι → ℝ) → ℝ)
    (x : ι → ℝ)
    (hd : ∀ᶠ y in 𝓝 x, ∀ j, DifferentiableAt ℝ (z j) y)
    (hc : ∀ i j k, ContinuousAt (A i j k) x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, pd i (z j) y = ∑ k, A i j k y * z k y)
    (hz : ∀ j, z j x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ j, z j y = 0 := by
  let c (j : κ) (p : (ι → ℝ) × (ι → ℝ)) :=
    ∑ i, ∑ k, ‖(p.1 - x) i * A i j k p.2‖
  have small : ∀ᶠ p in 𝓝 (x, x), ∀ j, c j p < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h : ContinuousAt (c j) (x, x) := by
      unfold c
      fun_prop
    exact h.eventually_lt continuousAt_const (by simp [c])
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (small.and (continuous_snd.continuousAt.eventually (hd.and he)))
  let B := closedBall x r
  have xb : x ∈ B := mem_closedBall_self hr.le
  have on {y w} (hy : y ∈ B) (hw : w ∈ B) :=
    h (show (y, w) ∈ _ by rw [mem_closedBall, Prod.dist_eq]; exact max_le hy hw)
  let Z y j := z j y
  have cont : ContinuousOn Z B := fun w hw =>
    (continuousAt_pi.mpr fun j => ((on xb hw).2.1 j).continuousAt).continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨x, xb⟩ cont.norm
  suffices ‖Z y‖ ≤ 0 by
    filter_upwards [closedBall_mem_nhds x hr] with w hw j
    have : Z w = 0 := norm_le_zero_iff.mp ((hmax hw).trans this)
    exact congrFun this j
  by_contra! hpos
  apply lt_irrefl ‖Z y‖
  refine (pi_norm_lt_iff hpos).mpr fun j => ?_
  have hcv := convex_closedBall x r
  obtain ⟨w, hw', eq⟩ := domain_mvt
    (fun w hw => ((on xb hw).2.1 j).hasFDerivAt.hasFDerivWithinAt) hcv xb hy
  have hw := hcv.segment_subset xb hy hw'
  rw [hz, sub_zero, fderiv_apply_eq_sum_pd] at eq
  calc
    ‖z j y‖ ≤ c j (y, w) * ‖Z y‖ := by
      rw [eq]
      simp only [smul_eq_mul, (on hy hw).2.2, c, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (Z w) k).trans (hmax hw)) (norm_nonneg _)
    _ < ‖Z y‖ := mul_lt_of_lt_one_left hpos ((on hy hw).1 j)
end

/-- Local dichotomy for continuation: locally constant or locally nowhere
locally constant (and the curvature test is negative at the center). -/
def Stable {α : Type} [TopologicalSpace α] (u : α → ℝ) (x : α) (k : ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, u y = u x) ∨
    (k = 0 ∧ ∀ᶠ y in 𝓝 x, ¬ ∀ᶠ z in 𝓝 y, u z = u y)

/-- The pointwise prolonged system on a chart. -/
structure System (g : V 4 → Mat 4 4) (Λ : ℝ) (u a : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt 2 g x
  du : ContDiffAt ℝ 2 u x
  diff : DifferentiableAt ℝ a x
  hess : hessian g u x = a x • g x
  da : ∀ k, pd k a x = -(Λ / 3) * pd k u x
  ker : ∀ j k l, ∑ i, weyl g x i j k l * gradUp g u x i = 0

namespace System
variable {g : V 4 → Mat 4 4} {x : V 4} {u a : V 4 → ℝ} {Λ : ℝ}

def z (u a : V 4 → ℝ) : Option I → V 4 → ℝ
  | none => a
  | some j => pd j u

def coeff (g : V 4 → Mat 4 4) (Λ : ℝ) (k : I) : Option I → Option I → V 4 → ℝ
  | none, none => fun _ => 0
  | none, some i => fun _ => if k = i then -(Λ / 3) else 0
  | some j, none => fun y => g y k j
  | some j, some i => fun y => christ g y i k j

lemma diff_z (H : System g Λ u a x) : ∀ j, DifferentiableAt ℝ (z u a j) x
  | none => H.diff
  | some j => (H.du.pd (m := 1) j le_rfl).differentiableAt (by decide)
lemma cont_coeff (H : System g Λ u a x) (k : I) :
    ∀ j i, ContinuousAt (coeff g Λ k j i) x
  | none, none => continuousAt_const
  | none, some _ => continuousAt_const
  | some j, none => (contDiffAt_matrix.mp H.metric.contDiffAt k j).continuousAt
  | some j, some i =>
    ((H.metric.christ_contDiffAt (s := 1) le_rfl).t3 i k j).continuousAt

lemma pde (H : System g Λ u a x) (k : I) (j : Option I) :
    pd k (z u a j) x = ∑ i, coeff g Λ k j i x * z u a i x := by
  rw [Fintype.sum_option]
  cases j with
  | none => simp [z, coeff, H.da]
  | some j =>
    simp only [z, coeff]
    rw [pd_pd_eq g, H.hess, Matrix.smul_apply, smul_eq_mul, mul_comm (a x)]

lemma z_zero (H : System g Λ u a x) (lc : ∀ᶠ y in 𝓝 x, u y = u x)
    (j : Option I) : z u a j x = 0 := by
  change u =ᶠ[𝓝 x] fun _ => u x at lc
  have dz (i) : pd i u x = 0 := by rw [lc.pd_eq, pd_const]
  cases j with
  | some i => exact dz i
  | none =>
    have ne : g x ≠ 0 := fun h => H.metric.det_ne (by rw [h, Matrix.det_zero])
    have eq : hessian g u x = 0 := by
      ext k j
      simp only [hessian_apply, dz, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [(lc.pd j).pd_eq, show pd j (fun _ => u x) = (0 : V 4 → ℝ) from funext fun _ => pd_const _]
      simp [pd_zero]
    rw [H.hess] at eq
    exact (smul_eq_zero.mp eq).resolve_right ne
lemma lc_of_pd (H : ∀ᶠ y in 𝓝 x, System g Λ u a y)
    (dz : ∀ᶠ y in 𝓝 x, ∀ i, pd i u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_ball.eventually_iff.mp (H.and dz)
  have hc := convex_ball x r
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hx := Metric.mem_ball_self (x := x) hr
  obtain ⟨w, hw, eq⟩ := domain_mvt (fun v hv => ((hb hv).1.du.differentiableAt
    (by decide)).hasFDerivAt.hasFDerivWithinAt) hc hx hy
  rw [← sub_eq_zero, eq, fderiv_apply_eq_sum_pd]
  simp only [(hb (hc.segment_subset hx hy hw)).2, smul_zero, Finset.sum_const_zero]

lemma stable [CurvatureAPI] (H : ∀ᶠ y in 𝓝 x, System g Λ u a y) :
    Stable u x (square g x) := by
  have hx := H.self_of_nhds
  by_cases hk : square g x ≠ 0
  · exact .inl (lc_of_pd H ((H.and ((square_cont hx.metric).eventually_ne hk)).mono
      fun _ hy => test hy.1.metric hy.2 hy.1.ker))
  by_cases hz : ∀ j, z u a j x = 0
  · have van := eventually_zero_of_pd_linear _ _ x (H.mono fun _ h => h.diff_z)
      hx.cont_coeff (H.mono fun _ h => h.pde) hz
    exact .inl (lc_of_pd H (van.mono fun _ h i => h (some i)))
  obtain ⟨j, ne⟩ := not_forall.mp hz
  refine .inr ⟨not_not.mp hk, ?_⟩
  filter_upwards [H, (hx.diff_z j).continuousAt.eventually_ne ne] with y hy hne
  exact fun h => hne (hy.z_zero h j)
lemma of_scale [CurvatureAPI] [BianchiAPI] {s : V 4 → ℝ}
    (H : EinsteinScaleAt g u s x) (ric : ∀ᶠ y in 𝓝 x, ricci g y = Λ • g y) :
    System g Λ u (fun y => s y - (Λ / 6) * u y) x := by
  have p : schouten g =ᶠ[𝓝 x] fun y => (Λ / 6) • g y := by
    filter_upwards [H.metric.eventually (by decide), ric] with _ hg hy
    exact (hg.schouten_eq_iff Λ).mpr hy
  have ds := H.regS.differentiableAt (by decide)
  have du := H.regU.differentiableAt (by decide)
  refine ⟨H.metric.of_le (by decide), H.regU.of_le (by decide), ds.sub (du.const_mul _),
    ?_, fun k => ?_, fun j k l => ?_⟩
  · simp only [H.eq.self_of_nhds, p.self_of_nhds, smul_smul, sub_smul, mul_comm (u x)]
  · rw [pd_fun_sub ds (du.const_mul _), pd_const_mul, H.ds, p.self_of_nhds]
    simp only [Matrix.smul_apply]
    tensor_ring! [H.metric.lower_gradUp u, H.metric.isSymm.apply]
  · rw [← H.cotton_eq, cotton, nabla_congr .rfl p]
    simp [nabla_fun_const_smul, (H.metric.of_le (by decide)).nabla_metric]

end System

variable {Λ Λ' : ℝ}

section
variable {g h : V 4 → Mat 4 4} {x : V 4}
/-- The hypotheses in one chart, with secondary metric the pullback
and scale chosen so the primary metric is `u²` times the secondary. -/
structure At (Λ Λ' : ℝ) (g h : V 4 → Mat 4 4) (u : V 4 → ℝ) (x : V 4) : Prop where
  pg : IsMetricAt ∞ g x
  ph : IsMetricAt ∞ h x
  rg : ricci g x = Λ • g x
  rh : ricci h x = Λ' • h x
  pos : 0 < u x
  eq : g x = u x ^ 2 • h x

variable {u : V 4 → ℝ}

theorem smooth (H : ∀ᶠ y in 𝓝 x, At Λ Λ' g h u y) : ContDiffAt ℝ ∞ u x := by
  have Hx := H.self_of_nhds
  obtain ⟨i, j, ne⟩ : ∃ i j, h x i j ≠ 0 := by
    by_contra! he
    exact Hx.ph.det_ne (by rw [show h x = 0 by ext; exact he .., Matrix.det_zero])
  have g' := contDiffAt_matrix.mp Hx.pg.contDiffAt i j
  have h' := contDiffAt_matrix.mp Hx.ph.contDiffAt i j
  have ratio : ∀ᶠ y in 𝓝 x, g y i j / h y i j = u y ^ 2 := by
    filter_upwards [H, h'.continuousAt.eventually_ne ne] with y Hy ny
    rw [Hy.eq, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ ny]
  refine ((g'.fun_div h' ne).sqrt ?_).congr_of_eventuallyEq ?_
  · rw [ratio.self_of_nhds]
    exact pow_ne_zero _ Hx.pos.ne'
  · filter_upwards [H, ratio] with y Hy eq
    rw [eq, Real.sqrt_sq Hy.pos.le]

lemma stable_coord [CurvatureAPI] [BianchiAPI] (H : ∀ᶠ y in 𝓝 x, At Λ Λ' g h u y) :
    Stable u x (K g x - 8 * Λ ^ 2 / 3) := by
  have hx := H.self_of_nhds
  rw [← square_eq (hx.pg.of_le (by decide)) hx.rg]
  refine System.stable (Λ := Λ) (a := fun y => scaleSlot g u Λ' y - (Λ / 6) * u y) ?_
  filter_upwards [H, H.eventually_nhds] with y hy near
  exact System.of_scale ((hy.pg.of_le (by decide)).einsteinScaleAt
    (hy.ph.of_le (by decide)) ((smooth near).of_le (by decide)) hy.pos.ne'
    (near.mono fun _ h => h.eq) (near.mono fun _ h => h.rh)) (near.mono fun _ h => h.rg)

end
section
variable {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
  {u : α → ℝ} {k : α → ℝ} {x : α}

theorem stable_chart (e : OpenPartialHomeomorph α β) (hx : x ∈ e.source)
    {r : ℝ} (h : Stable (u ∘ e.symm) (e x) r) :
    Stable u x r := by
  rcases h with h | ⟨hr, h⟩
  · left
    filter_upwards [(e.continuousAt hx).eventually h, e.open_source.mem_nhds hx] with y hy hys
    simpa only [Function.comp_apply, e.left_inv hx, e.left_inv hys] using hy
  · refine .inr ⟨hr, ?_⟩
    filter_upwards [(e.continuousAt hx).eventually h, e.open_source.mem_nhds hx] with y hy hys
    simp only [Function.comp_apply, e.left_inv hys] at hy
    exact fun hh => hy ((e.tendsto_symm hys).eventually hh)

/-- Globalize the local dichotomy. -/
theorem stable_const {s : Set α} (conn : IsPreconnected s)
    (h : ∀ x ∈ s, Stable u x (k x))
    (hx : x ∈ s) (start : k x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, u y = u x)
    (p : α) (hp : p ∈ s) : u p = u x := by
  let P (y : α) := ∀ᶠ z in 𝓝 y, u z = u y
  have px : P x := start.elim (fun hk => (h x hx).resolve_right (fun hh => hk hh.1)) id
  refine (conn.induction₂' (fun y z => P y → P z ∧ u z = u y) ?_ ?_ hx hp px).2
  · intro y hy
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    rcases h y hy with h | ⟨-, h⟩
    · filter_upwards [h.eventually_nhds] with z hz
      have e := hz.self_of_nhds
      exact ⟨fun _ => ⟨hz.mono fun _ hw => hw.trans e.symm, e⟩, fun _ => ⟨h, e.symm⟩⟩
    · exact h.mono fun _ hz => ⟨fun hy => (h.self_of_nhds hy).elim, fun pz => (hz pz).elim⟩
  · intro _ _ _ _ _ _ f g p
    obtain ⟨q, e⟩ := f p
    exact ⟨(g q).1, (g q).2.trans e⟩
end

/-! ### On the manifold -/

variable {M N : Mfd 4} {g h : M → Mat 4 4} {x : M}

def EinsteinAt (Λ : ℝ) (M : Mfd 4) (g : M → Mat 4 4) (x : M) : Prop :=
  M.IsMetricAt ∞ g x ∧ M.ricci g x = Λ • g x

theorem ein {X : Region} (vx : X.Einstein Λ ∞) {x} (hx : x ∈ X.U) :
    EinsteinAt Λ X.M X.g.mat x := by
  refine ⟨⟨vx.smooth x hx, ?_, (vx.good _ hx).det_ne⟩, vx.ricci x hx⟩
  filter_upwards [vx.isOpen.mem_nhds hx] with y hy using (vx.good _ hy).isSymm

variable [CurvatureAPI]

theorem EinsteinAt.pullback {h : N → Mat 4 4} {f : M → N}
    (rh : EinsteinAt Λ N h (f x)) (hf : CdAt M N ∞ f x) (hd : (jac M N f x).det ≠ 0) :
    EinsteinAt Λ M (M.pullback N f h) x := by
  refine ⟨rh.1.pullback hf hd, ?_⟩
  rw [(rh.1.of_le (by decide)).ricci_pullback (hf.of_le (by decide)) hd]
  simp only [Mfd.pullback, rh.2, smul_pull]
theorem EinsteinAt.chart (rg : EinsteinAt Λ M g x)
    (hi : CdAt M M ∞ id x) {p : M} (hp : x ∈ (M.chart p).source) :
    ricci (M.inChart g (M.chart p)) (M.chart p x) =
      Λ • M.inChart g (M.chart p) (M.chart p x) := by
  rw [(rg.1.of_le (by decide)).ricci_inChart (M.isChart p) hp
    ((cdAt_chart_symm hi hp).of_le (by decide))]
  simp only [Mfd.inChart, Mfd.pullback, (M.chart p).left_inv hp, rg.2, smul_pull]

theorem stable_man [BianchiAPI] {u : M → ℝ}
    (H : ∀ᶠ y in 𝓝 x, CdAt M M ∞ id y ∧
      EinsteinAt Λ M g y ∧ EinsteinAt Λ' M h y ∧
      0 < u y ∧ g y = u y ^ 2 • h y) :
    Stable u x (k (g x) (M.riemann g x) - 8 * Λ ^ 2 / 3) := by
  rw [← M.inChart_center g x]
  let e := M.chart x
  apply stable_chart e (M.mem x)
  refine stable_coord (g := M.inChart g e) (h := M.inChart h e) (Λ' := Λ') ?_
  rw [← e.map_nhds_eq (M.mem x), eventually_map]
  filter_upwards [H, e.open_source.mem_nhds (M.mem x)] with y hy he
  obtain ⟨hi, rg, rh, pos, eq⟩ := hy
  refine ⟨rg.1.chart he, rh.1.chart he, rg.chart hi he, rh.chart hi he,
    by rwa [Function.comp_apply, e.left_inv he], ?_⟩
  rw [Function.comp_apply]
  unfold Mfd.inChart Mfd.pullback
  rw [e.left_inv he, eq, smul_pull]

end Rigidity

open Rigidity in
/--
A conformal immersion of a connected patch between smooth Einstein regions is a
homothety, provided the source patch either has a nonzero Weyl square witness
or has a germ where we already know homothety. (No time orientation condition.)
-/
public theorem rigid [CurvatureAPI] [BianchiAPI] {Λ Λ' : ℝ} {X Y : Region}
    (vx : X.Einstein Λ ∞) (vy : Y.Einstein Λ' ∞)
    {A : Set X.M} {f : X.M → Y.M}
    (sub : A ⊆ X.U) (conn : IsPreconnected A)
    (hf : Conformal X.M Y.M X.g.mat Y.g.mat A Y.U f)
    (start : (∃ x ∈ A, X.g.kretsch x ≠ 8 * Λ ^ 2 / 3) ∨
      ∃ A' f' c, Homothety X.M Y.M X.g.mat Y.g.mat A' Y.U f' c ∧
        ∃ x ∈ A ∩ A', f =ᶠ[𝓝 x] f') :
    ∃ c, Homothety X.M Y.M X.g.mat Y.g.mat A Y.U f c ∧ c ^ 2 * Λ' = Λ := by
  choose! c pos pull_c using hf.pull
  let u (x : X.M) := (c x)⁻¹
  have stable (x) (hx : x ∈ A) : Stable u x (X.g.kretsch x - 8 * Λ ^ 2 / 3) := by
    apply stable_man (Λ' := Λ') (g := X.g.mat) (h := X.M.pullback Y.M f Y.g.mat)
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy
    refine ⟨vx.reg.cdAt (vx.isOpen.mem_nhds (sub hy)), ein vx (sub hy),
      (ein vy (hf.mapsTo hy)).pullback (hf.cd.cdAt (hf.isOpen.mem_nhds hy)) (hf.det _ hy),
      inv_pos.mpr (pos _ hy), ?_⟩
    rw [Mfd.pullback, pull_c _ hy]
    simp only [u, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (pos _ hy).ne')]
  obtain ⟨x, hx, hit⟩ : ∃ x ∈ A, X.g.kretsch x - 8 * Λ ^ 2 / 3 ≠ 0 ∨ ∀ᶠ y in 𝓝 x, u y = u x := by
    rcases start with ⟨x, hx, hk⟩ | ⟨B, j, d, hom, x, ⟨hx, hx'⟩, e⟩
    · exact ⟨x, hx, .inl (sub_ne_zero.mpr hk)⟩
    have eq : ∀ᶠ y in 𝓝 x, u y = d⁻¹ := by
      filter_upwards [e.eventually_nhds, hf.isOpen.mem_nhds hx, hom.isOpen.mem_nhds hx']
        with y ey hy hy'
      have ne : X.g.mat y ≠ 0 := fun he =>
        (ein vx (sub hy)).1.det_ne (by rw [he, Matrix.det_zero])
      apply congrArg Inv.inv
      apply (sq_eq_sq₀ (pos y hy).le hom.pos.le).mp
      apply (smul_left_inj ne).mp
      rw [← pull_c y hy, jac_congr ey, ey.self_of_nhds, hom.pull y hy']
    exact ⟨x, hx, .inr (eq.mono fun _ h => h.trans eq.self_of_nhds.symm)⟩
  have pb : ∀ p ∈ A, X.M.pullback Y.M f Y.g.mat p = c x ^ 2 • X.g.mat p := by
    intro p hp
    have eq : c p = c x := inv_injective (stable_const conn stable hx hit p hp)
    rw [Mfd.pullback, pull_c _ hp, eq]
  refine ⟨c x, ⟨hf.isOpen, hf.cd, hf.mapsTo, hf.det, pos x hx, pb⟩, ?_⟩
  have e : X.M.pullback Y.M f Y.g.mat =ᶠ[𝓝 x] c x ^ 2 • X.g.mat :=
    Eventually.mono (hf.isOpen.mem_nhds hx) pb
  have ne : X.g.mat x ≠ 0 := fun he => (ein vx (sub hx)).1.det_ne (by rw [he, Matrix.det_zero])
  have ric := ((ein vy (hf.mapsTo hx)).pullback (hf.cd.cdAt (hf.isOpen.mem_nhds hx)) (hf.det _ hx)).2
  rw [X.M.ricci_congr e, X.M.ricci_smul (pow_ne_zero _ (pos _ hx).ne'), vx.ricci x (sub hx),
    pb x hx, smul_smul, mul_comm Λ'] at ric
  exact (smul_left_inj ne).mp ric.symm

/-! ## Counting -/
open TopologicalSpace

section
variable {M N P : Mfd 4} {g : M → Mat 4 4} {h : N → Mat 4 4} {k : P → Mat 4 4}
  {U : Set M} {V : Set N} {W : Set P} {f : M → N} {e : N → P}

theorem one_le : 1 ≤ (∞ : ℕ∞ω) := by decide

theorem Conformal.cdAt (hf : Conformal M N g h U V f) {x} (hx : x ∈ U) :
    CdAt M N ∞ f x :=
  hf.cd.cdAt (hf.isOpen.mem_nhds hx)

theorem Conformal.continuousAt (hf : Conformal M N g h U V f) {x} (hx : x ∈ U) :
    ContinuousAt f x :=
  (hf.cdAt hx).continuousAt

theorem Conformal.restrict (hf : Conformal M N g h U V f) {A : Set M} {B : Set N}
    (ha : IsOpen A) (hs : A ⊆ U) (hm : MapsTo f A B) :
    Conformal M N g h A B f :=
  ⟨ha, hf.cd.mono hs, hm, fun x hx => hf.det x (hs hx), fun x hx => hf.pull x (hs hx)⟩

theorem Conformal.comp (he : Conformal N P h k V W e) (hf : Conformal M N g h U V f) :
    Conformal M P g k U W (e ∘ f) := by
  have eq {x} (hx : x ∈ U) :=
    jac_comp x ((he.cdAt (hf.mapsTo hx)).of_le one_le) ((hf.cdAt hx).of_le one_le)
  refine ⟨hf.isOpen, he.cd.comp hf.cd hf.mapsTo, he.mapsTo.comp hf.mapsTo, ?_, ?_⟩
  · intro x hx
    rw [eq hx, Matrix.det_mul]
    exact mul_ne_zero (he.det _ (hf.mapsTo hx)) (hf.det x hx)
  · intro x hx
    obtain ⟨c, pc, hc⟩ := hf.pull _ hx
    obtain ⟨d, pd, hd⟩ := he.pull _ (hf.mapsTo hx)
    refine ⟨d * c, mul_pos pd pc, ?_⟩
    rw [Function.comp_apply, eq hx, pull_mul, hd, smul_pull, hc, smul_smul, mul_pow]

theorem Conformal.isOpen_image (hf : Conformal M N g h U V f) {A : Set M}
    (ha : IsOpen A) (hs : A ⊆ U) : IsOpen (f '' A) :=
  (hf.cd.mono hs).isOpen_image one_le ha (fun x hx => hf.det x (hs hx))

theorem Conformal.section_at (hf : Conformal M N g h U V f) {x : M} (hx : x ∈ U) :
    ∃ B : Set N, ∃ r : N → M, Conformal N M h g B U r ∧
      f x ∈ B ∧ r (f x) = x ∧ ∀ y ∈ B, f (r y) = y := by
  obtain ⟨e, hx', rfl, -⟩ := (hf.cdAt hx).local_inverse' one_le (hf.det _ hx)
  let B := e.target ∩ e.symm ⁻¹' U
  have he : e x ∈ B := ⟨e.map_source hx', by rwa [mem_preimage, e.left_inv hx']⟩
  have cd {y} (hy : y ∈ B) :=
    cdAt_symm e one_le hy.1 (hf.cdAt hy.2) (hf.det _ hy.2)
  have cancel {y} (hy : y ∈ B) :=
    jac_left_inv ((cd hy).of_le one_le) ((hf.cdAt hy.2).of_le one_le)
      (e.eventually_right_inverse hy.1)
  refine ⟨B, e.symm, ⟨e.isOpen_inter_preimage_symm hf.isOpen, fun _ hy => (cd hy).cdWithinAt,
    fun _ hy => hy.2, ?_, ?_⟩, he, e.left_inv hx', fun _ hy => e.right_inv hy.1⟩
  · intro y hy hz
    have hh := congrArg Matrix.det (cancel hy)
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hh
    exact zero_ne_one hh
  · intro y hy
    obtain ⟨c, pos, hc⟩ := hf.pull _ hy.2
    rw [e.right_inv hy.1] at hc
    refine ⟨c⁻¹, inv_pos.mpr pos, ?_⟩
    rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ pos.ne'), ← smul_pull, ← hc,
      ← pull_mul, cancel hy, pull_one]
end

theorem of_isoEmb_impl {X Y : Region} {N : Target} {h : Views N} {V : Set N} {f : X.M → Y.M} :
    Projects Y N h V → X.IsoEmb Y ∞ f → Projects X N h V := by
  rintro ⟨e, he⟩ hf
  have hf' : Conformal X.M Y.M X.g.mat Y.g.mat X.U Y.U f := by
    refine ⟨hf.isOpen, hf.cd, hf.mapsTo, hf.det, ?_⟩
    intro x hx
    refine ⟨1, one_pos, ?_⟩
    rw [one_pow, one_smul]
    exact congrArg Cone.g (hf.cone _ hx)
  have continuous : ContinuousOn f X.U :=
    fun x hx => (hf'.continuousAt hx).continuousWithinAt
  refine ⟨e ∘ f, he.continuous.comp continuous hf.mapsTo, he.mapsTo.comp hf.mapsTo,
    fun v hv => ?_⟩
  have op := (he.continuous.comp continuous hf.mapsTo).isOpen_inter_preimage hf.isOpen
    v.chart.open_source
  exact (he.chart v hv).comp
    (hf'.restrict op inter_subset_left fun _ hx => ⟨hf.mapsTo hx.1, hx.2⟩)

namespace Counting

/-! ### Recording chains of inverse branches

A branch is recorded by an empty list if its domain (in the source spacetime) has a
Weyl square witness. Else, we can refer to a previously recorded branch and specify
an open set in the target on which the two agree. The list only stores the previous
*base* open set and the agreement open set at each step, all drawn from a countable
connected basis in the target. This is the paper's finite-chain argument; we get
existence of such lists by connectedness instead of subdividing a path.

A branch also carries a choice of one target chart valid throughout its
base open set. This datum is *not* part of the record. To compare two
branches over the same base, use just the second branch's chart: the
immersion condition for the first source also applies in this chart.
-/

structure Member (N : Target) (h : Views N) (V : Set N) where
  X : Region
  Λ : ℝ
  vac : X.Einstein Λ ∞
  conn : IsPreconnected X.U
  hk : ∃ x ∈ X.U, X.g.kretsch x ≠ 8 * Λ ^ 2 / 3
  f : X.M → N
  conf : Projection X N h V f

variable {N : Target} {h : Views N} {V : Set N}
  {m n : Member N h V} {B : Set (Set N)}

structure Branch (m : Member N h V) (b : Set N) where
  v : View N
  hv : v ∈ h.cover
  box : b ⊆ v.chart.source
  flip : v.M → m.X.M
  conf : Conformal v.M m.X.M v.metric m.X.g.mat (v.chart '' b) m.X.U flip
  undo : ∀ y ∈ b, m.f (flip (v.chart y)) = y

namespace Branch
variable {b : Set N}

def inv (r : Branch m b) : N → m.X.M := r.flip ∘ r.v.chart
def dom (r : Branch m b) : Set m.X.M := r.inv '' b

theorem right (r : Branch m b) : ∀ y ∈ b, m.f (r.inv y) = y := r.undo

theorem dom_eq (r : Branch m b) : r.dom = r.flip '' (r.v.chart '' b) :=
  image_comp _ _ _

theorem sub (r : Branch m b) : r.dom ⊆ m.X.U := by
  rw [r.dom_eq]
  exact r.conf.mapsTo.image_subset

theorem isOpen (r : Branch m b) : IsOpen r.dom := by
  rw [r.dom_eq]
  exact r.conf.isOpen_image r.conf.isOpen Subset.rfl

theorem continuous (r : Branch m b) : ContinuousOn r.inv b :=
  ContinuousOn.comp (fun _ hy => (r.conf.continuousAt hy).continuousWithinAt)
    (r.v.chart.continuousOn.mono r.box) (mapsTo_image _ _)

theorem preconnected (r : Branch m b) (hb : IsPreconnected b) : IsPreconnected r.dom :=
  hb.image _ r.continuous

theorem left (r : Branch m b) {x} (hx : x ∈ r.dom) :
    m.f x ∈ b ∧ r.inv (m.f x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [r.right _ hy]
  exact ⟨hy, rfl⟩

theorem exists_through (basis : IsTopologicalBasis B)
    {O : Set m.X.M} (ho : IsOpen O) (hs : O ⊆ m.X.U) {x} (hx : x ∈ O) :
    ∃ b : B, ∃ r : Branch m b, x ∈ r.dom ∧ r.dom ⊆ O := by
  obtain ⟨v, hv, fx⟩ := h.covers (m.f x)
  have op : IsOpen (O ∩ m.f ⁻¹' v.chart.source) :=
    (m.conf.continuous.mono hs).isOpen_inter_preimage ho v.chart.open_source
  obtain ⟨A, inv, conf, ha, he, right⟩ :=
    ((m.conf.chart v hv).restrict op (inter_subset_inter_left _ hs) (mapsTo_univ ..)).section_at
      (show x ∈ _ from ⟨hx, fx⟩)
  have G : IsOpen (v.chart.source ∩ v.chart ⁻¹' A) :=
    v.chart.continuousOn.isOpen_inter_preimage v.chart.open_source conf.isOpen
  obtain ⟨b, hb, hxb, sub⟩ := basis.isOpen_iff.mp G (m.f x) ⟨fx, ha⟩
  have box := sub.trans inter_subset_left
  have sub' : v.chart '' b ⊆ A := image_subset_iff.mpr (sub.trans inter_subset_right)
  have flip := conf.restrict (v.chart.isOpen_image_of_subset_source (basis.isOpen hb) box)
    sub' ((conf.mapsTo.mono_left sub').mono_right (inter_subset_left.trans hs))
  refine ⟨⟨b, hb⟩, ⟨v, hv, box, inv, flip, ?_⟩, ⟨_, hxb, he⟩, ?_⟩
  · intro y hy
    exact v.chart.injOn (conf.mapsTo (sub hy).2).2 (box hy) (right _ (sub hy).2)
  · rintro _ ⟨y, hy, rfl⟩
    exact (conf.mapsTo (sub hy).2).1

end Branch

inductive Record (m : Member N h V) :
    List (B × B) → (b : B) → Branch m b → Prop
  | start {b r} (hk : ∃ x ∈ Branch.dom r, m.X.g.kretsch x ≠ 8 * m.Λ ^ 2 / 3) :
      Record m [] b r
  | step {l} {a w b : B} {r' : Branch m a} {r : Branch m b}
      (prev : Record m l a r') (ne : w.val.Nonempty)
      (agree : ∀ y ∈ w.val, y ∈ b.val ∧ y ∈ a.val ∧ r.inv y = r'.inv y) :
      Record m ((a, w) :: l) b r

theorem record_extend (basis : IsTopologicalBasis B)
    {a b : B} {r' : Branch m a} {l} (prev : Record m l a r')
    {r : Branch m b} {x} (hx' : x ∈ r'.dom) (hx : x ∈ r.dom) :
    ∃ l, Record m l b r := by
  have op := r.continuous.isOpen_inter_preimage (basis.isOpen b.prop) r'.isOpen
  obtain ⟨w, hw, hxw, sub⟩ := basis.isOpen_iff.mp op (m.f x)
    ⟨(r.left hx).1, show r.inv _ ∈ r'.dom by rwa [(r.left hx).2]⟩
  refine ⟨_, .step (w := ⟨w, hw⟩) prev ⟨_, hxw⟩ ?_⟩
  intro y hy
  obtain ⟨hyb, hyd⟩ := sub hy
  have e := r'.left hyd
  rw [r.right y hyb] at e
  exact ⟨hyb, e.1, e.2.symm⟩

theorem record_exists (basis : IsTopologicalBasis B) {p} (hp : p ∈ m.X.U) :
    ∀ b : B, ∀ r : Branch m b, p ∈ r.dom → ∃ l, Record m l b r := by
  let P (x : m.X.M) := ∀ b : B, ∀ r : Branch m b, x ∈ r.dom → ∃ l, Record m l b r
  have step {x y} {a : B} {s : Branch m a} (hx : x ∈ s.dom) (hy : y ∈ s.dom) :
      P x → P y := by
    intro h b r hyr
    obtain ⟨_, prev⟩ := h a s hx
    exact record_extend basis prev hy hyr
  obtain ⟨x₀, hx₀, hk⟩ := m.hk
  have start : P x₀ := fun _ _ hx => ⟨_, .start ⟨_, hx, hk⟩⟩
  refine m.conn.induction₂' (fun x y => P x → P y) ?_
    (fun _ _ _ _ _ _ f g h => g (f h)) hx₀ hp start
  intro x hx
  obtain ⟨a, s, hxs, -⟩ := Branch.exists_through basis m.vac.isOpen Subset.rfl hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (s.isOpen.mem_nhds hxs)] with y hys
  exact ⟨step hxs hys, step hys hxs⟩

/-- Matching records give a homothety. Start at the Weyl square branch and propagate
along the list, using rigidity (including its continuation principle) at each step. -/
theorem compare [CurvatureAPI] [BianchiAPI] (basis : IsTopologicalBasis B)
    (conn : ∀ b : B, IsPreconnected b.val)
    {l} {b : B} {r : Branch m b} {s : Branch n b}
    (hr : Record m l b r) (hs : Record n l b s) :
    ∃ c, Homothety m.X.M n.X.M m.X.g.mat n.X.g.mat r.dom n.X.U (s.inv ∘ m.f) c ∧
      c ^ 2 * n.Λ = m.Λ := by
  have conf {b : B} (r : Branch m b) (s : Branch n b) :
      Conformal m.X.M n.X.M m.X.g.mat n.X.g.mat r.dom n.X.U (s.inv ∘ m.f) :=
    s.conf.comp ((m.conf.chart s.v s.hv).restrict r.isOpen
      (fun _ hx => ⟨r.sub hx, s.box (r.left hx).1⟩)
      fun _ hx => ⟨_, (r.left hx).1, rfl⟩)
  induction hr with
  | @start b r hk =>
    exact rigid m.vac n.vac r.sub (r.preconnected (conn b)) (conf r s) (.inl hk)
  | @step _ a w b r' r _ ne agree ih =>
    apply rigid m.vac n.vac r.sub (r.preconnected (conn b)) (conf r s)
    cases hs with
    | step prev _ agreeS =>
      obtain ⟨c, hc, -⟩ := ih prev
      obtain ⟨y, hy⟩ := ne
      obtain ⟨hyb, hya, eq⟩ := agree y hy
      have hx : r.inv y ∈ r.dom := ⟨y, hyb, rfl⟩
      refine .inr ⟨_, _, c, hc, r.inv y, ⟨hx, y, hya, eq.symm⟩, ?_⟩
      rw [← r.right y hyb] at hy
      have cont := m.conf.continuous.continuousAt (m.vac.isOpen.mem_nhds (r.sub hx))
      filter_upwards [cont ((basis.isOpen w.prop).mem_nhds hy)] with z hz
      exact (agreeS _ hz).2.2

public theorem make [CurvatureAPI] [BianchiAPI] : CountAPI where
  of_isoEmb := of_isoEmb_impl
  einstein Λ X vac connected hk O p ho hs hp sep N h V := by
    obtain ⟨B, sub, cnt, basis⟩ :=
      (IsTopologicalBasis.isOpen_isPreconnected (α := N)).exists_countable
    have conn (b : B) := (sub b.prop).2
    have := cnt.to_subtype
    let S := {i | Projects (X i) N h V}
    choose f conf using show ∀ i : S, Projects (X i) N h V from fun i => i.prop
    let m (i : S) : Member N h V := ⟨X i, Λ i, vac i, connected i, hk i, f i, conf i⟩
    have ex (i : S) : ∃ code : B × List (B × B), ∃ r : Branch (m i) code.1,
        p i ∈ r.dom ∧ r.dom ⊆ O i ∧ Record (m i) code.2 code.1 r := by
      obtain ⟨b, r, hr, sub⟩ := Branch.exists_through (m := m i) basis (ho i) (hs i) (hp i)
      obtain ⟨l, recd⟩ := record_exists basis (r.sub hr) b r hr
      exact ⟨(b, l), r, hr, sub, recd⟩
    choose code cert using ex
    refine countable_coe_iff.mp (Function.Injective.countable (f := code) ?_)
    intro i j he
    obtain ⟨s, -, ss, rs⟩ := cert j
    have hi := cert i
    rw [he] at hi
    obtain ⟨r, hr, sr, rr⟩ := hi
    obtain ⟨c, hom, scale⟩ := compare basis conn rr rs
    exact Subtype.ext (sep i j _ _ c sr hr
      { hom with mapsTo := fun x hx => ss ⟨_, (r.left hx).1, rfl⟩ } scale)

end Counting
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Counting.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
