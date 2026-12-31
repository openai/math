module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.TrueSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.LocalUnq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.DevSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Local wave coordinates

For any regular spacetime metric on (an open set in) Euclidean spacetime,
with temporal first coordinate, solve for local wave coordinates, agreeing to
first order with the existing chart along the initial slice.

We get a uniform spacetime domain while varying initial slice time a little.
In addition if the metric happens to be smooth near some point of the initial
slice then this smoothness persists locally in the transformed coordinates.

Two applications:
* `localUnq`: local uniqueness of developments.
* `trueSmooth`, `regularityPropagation`: local propagation of true smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Harmonic

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section
open Cone.Extensions SmoothBranching.Extensions

open _root_.Matrix _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

local notation "E" => V 4
local notation "M" => flat 4
local notation "dt" => (Pi.single 0 1 : V 4)

section
open scoped TensorRing.Gen
variable {g : Lor M} {x : E} {n : ℕ∞ω} {U : Set E}

/-- Contracted Christoffel symbols. -/
@[expose] public def contracted (g : V 4 → Mat 4 4) (x : E) : E :=
  fun k => ∑ i, ∑ j, (g x)⁻¹ i j * Coord.christ g x k i j

/-! ### Wave equation for coordinates -/

abbrev Params := Mat 4 4 × E

def params (g : Lor M) (x : E) : Params :=
  (g.mat x, contracted g.mat x)

lemma params_cd {r : ℕ∞ω} (hg : g.Regular r U) (hx : x ∈ U) (hn : n + 1 ≤ r) :
    ContDiffAt ℝ n (params g) x := by
  have hm := hg.isMetricAt_flat hx
  have hc := hm.contDiffAt.of_le ((le_self_add : n ≤ n+1).trans hn)
  have hi := contDiffAt_matrix.mp (hc.matrix_inv hm.det_ne)
  refine hc.prodMk (contDiffAt_pi.mpr fun k => .sum fun i _ => .sum fun j _ => ?_)
  exact (hi i j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp (hm.christ_contDiffAt hn) k) i) j)

/-- Scalar wave equation (for a vector of scalar functions), in coordinates.
The parameters will be the prescribed metric and its contracted Christoffel symbols. -/
def wave : Wave Params E where
  dom := {z | Sliced (symmMat z.1.1)}
  g z := symmMat z.1.1
  F z := ∑ k, z.1.1.2 k • z.2 k
  open_dom := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (symmMat.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt.eventually_sliced
      hz (.of_forall fun _ => isSymm_symmMat _)
  smooth_g := ContDiff.contDiffOn <|
    (ContinuousLinearMap.contDiff (symmMat (ι := Fin 4))).fun_comp contDiff_fst.fst
  smooth_F := ContDiff.contDiffOn <| .sum fun k _ =>
    (contDiff_pi.mp contDiff_fst.fst.snd k).fun_smul (contDiff_pi.mp contDiff_snd k)
  sliced _ h := h

structure SolvesAt (g : Lor M) (n : ℕ∞ω) (τ : ℝ) (f : E → E) (x : E) : Prop where
  cd : ContDiffAt ℝ (n+1) f x
  mem : (params g x, f x) ∈ wave.dom
  resid : wave.resid (params g) f x = 0
  jet : x 0 = τ → f x = x ∧ grad f x = grad id x

/-- Solve for coordinate functions from an initial slice. To ensure they give
charts on a uniform neighborhood when varying slice time, we ask to keep the
jet in a prescribed box `W`, to be chosen small enough below. -/
lemma solve [WaveSmoothAPI] (hn : 10 ≤ n) (hn' : n ≤ ∞) (hg : g.Regular (n+12) U)
    (hx : x ∈ U) (ht : (g.cone x).temporal dt)
    {W : Set (E × E × (Fin 4 → E))} (hW : W ∈ 𝓝 (x, x, grad id x)) :
    ∃ f : ℝ → E → E, ∀ᶠ z in 𝓝 (x 0) ×ˢ 𝓝 x,
      SolvesAt g n z.1 (f z.1) z.2 ∧ (z.2, f z.1 z.2, grad (f z.1) z.2) ∈ W := by
  have hp := (hg.isOpen.eventually_mem hx).mono fun _ hy =>
    params_cd hg hy (show n + 1 + 10 + 1 ≤ n + 12 by rw [add_assoc, add_assoc]; exact le_rfl)
  have hd : (params g x, id x) ∈ wave.dom := by
    change Sliced (symmMat (g.mat x))
    rw [symmMat_of_isSymm (hg.isMetricAt_flat hx).isSymm]
    exact (hg.good x hx).sliced ht
  have hn1 : n + 1 ≤ ∞ := (add_le_add_left hn' 1).trans (by decide)
  obtain ⟨f, hf⟩ := wave.solve_local (hn.trans le_self_add) hn1 hp
    (.of_forall fun _ => contDiffAt_id) hd hW
  exact ⟨f, hf.mono fun _ ⟨hc, hm, hr, hw, hj⟩ => ⟨⟨hc, hm, hr, hj⟩, hw⟩⟩

variable {τ : ℝ} {f : E → E}

/-- Where the original metric is smooth near a point of the initial slice,
compare to a smooth solution to gain local smoothness. -/
lemma solve_smooth [WaveSmoothAPI] [FinitePropagation] (hn : 1 ≤ n)
    (hf : ∀ᶠ y in 𝓝 x, SolvesAt g n τ f y) (hg : g.Regular ∞ U) (hx : x ∈ U)
    (ht : (g.cone x).temporal dt) (hτ : x 0 = τ) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := by
  subst τ
  obtain ⟨v, hv⟩ := solve (n := ∞) (by decide) le_rfl hg hx ht univ_mem
  have hv : ∀ᶠ y in 𝓝 x, SolvesAt g ∞ (x 0) (v (x 0)) y :=
    hv.curry.self_of_nhds.mono fun _ => And.left
  have hfx := hf.self_of_nhds
  have hvx := hv.self_of_nhds
  have hm : Tendsto (tx (x 0)) (𝓝 (sp x)) (𝓝 x) := by
    have : Continuous (tx (x 0) : V 3 → E) := continuous_const.tx continuous_id'
    simpa only [tx_sp] using this.tendsto (sp x)
  have hb := hm.eventually (hf.and hv)
  have heq : f =ᶠ[𝓝 x] v (x 0) := wave.local_unique (params_cd hg hx (by decide))
    (hfx.cd.of_le (add_le_add_left hn 1)) (hvx.cd.of_le (by decide)) hfx.mem hvx.mem
    ((hf.and hv).mono fun _ ⟨a, b⟩ => a.resid.trans b.resid.symm)
    (hb.mono fun _ ⟨a, b⟩ => (a.jet rfl).1.trans (b.jet rfl).1.symm)
    (hb.mono fun _ ⟨a, b⟩ => congrFun ((a.jet rfl).2.trans (b.jet rfl).2.symm) 0)
  exact (hv.and heq.eventually_nhds).mono fun _ ⟨h, he⟩ => h.cd.congr_of_eventuallyEq he

/-! ### Wave gauge identity -/

lemma pd_pd (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    pd i (pd j f) x = pd i (jacmat f) x *ᵥ Pi.single j 1 := by
  have he : pd j f = fun y => jacmat f y *ᵥ Pi.single j 1 := by
    funext y
    rw [jacmat_mulVec]
    rfl
  have hd := (hf.jacmat (r := 1) le_rfl).differentiableAt (by decide)
  rw [he, pd_matrix_mulVec hd (differentiableAt_const _), pd_const, mulVec_zero, add_zero]

/-- Up to sign, the residual of the scalar wave equation for each coordinate function
is precisely the contracted Christoffel symbol in the transformed coordinates. -/
lemma gauge_identity [CurvatureAPI] (hf : ContDiffAt ℝ 2 f x) (hd : (jacmat f x).det ≠ 0)
    (hs : (g.mat x).IsSymm) {m : E → Mat 4 4} (hm : Coord.IsMetricAt 1 m (f x))
    (he : Coord.pullback f m =ᶠ[𝓝 x] g.mat) :
    contracted m (f x) = -wave.resid (params g) f x := by
  have hess (i j : Fin 4) :
      pd i (pd j f) x =
      jacmat f x *ᵥ Coord.christApply g.mat x (Pi.single i 1) (Pi.single j 1) -
      Coord.christApply m (f x) (jacmat f x *ᵥ Pi.single i 1)
        (jacmat f x *ᵥ Pi.single j 1) := by
    rw [pd_pd hf, ← Coord.christApply_congr he, hm.christApply_pullback hf hd,
      add_sub_cancel_left]
    rfl
  have inv : (m (f x))⁻¹ = jacmat f x * (g.mat x)⁻¹ * (jacmat f x)ᵀ := by
    rw [← he.eq_of_nhds, Coord.pullback, push_inv_pull _ hd]
  change _ = -(wavePrincipal (symmMat (g.mat x))⁻¹ f x -
    ∑ k, contracted g.mat x k • pd k f x)
  rw [symmMat_of_isSymm hs]
  funext k
  simp only [contracted, inv, wavePrincipal, hess, Coord.christApply, mulVec,
    dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
    mul_apply, transpose_apply, Pi.single_apply, jacmat_apply]
  tensor_ring!

/-! ### Uniform domain and control -/

def asMatrix (d : Fin 4 → E) : Mat 4 4 := .of fun i j => d j i

/-- Conditions to impose on the coordinate Jacobian: nonsingular, temporal
first coordinate, and close enough to identity to ensure injectivity on convex sets. -/
structure Control (g : Lor M) (x : E) (A : Mat 4 4) : Prop where
  det : A.det ≠ 0
  temporal : (g.cone x).temporal (Aᵀ *ᵥ dt)
  close : ‖matCL 4 4 A - ContinuousLinearMap.id ℝ E‖ ≤ 1/2

lemma control (hc : ContinuousAt g.cone x) (ht : (g.cone x).temporal dt) :
    ∀ᶠ z in 𝓝 (x, x, grad id x), Control g z.1 (asMatrix z.2.2) := by
  let l := 𝓝 (x, x, grad id x)
  have hg : Tendsto (fun z => g.cone z.1) l (𝓝 (g.cone x)) :=
    hc.tendsto.comp continuous_fst.continuousAt
  have ha : Tendsto (fun z => asMatrix z.2.2) l (𝓝 1) := by
    have ca : Continuous asMatrix :=
      continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
    rw [← jacmat_id (z := x)]
    exact (ca.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hd := ha.matrix_det.eventually_ne (by rw [det_one]; exact one_ne_zero)
  have hp := ha.matrix_transpose.matrix_mulVec (tendsto_const_nhds (x := dt))
  rw [transpose_one, one_mulVec] at hp
  have hl := ((matCL 4 4).continuous.tendsto _).comp ha
  rw [matCL_one] at hl
  filter_upwards [hd, hg.eventually_temporal hp ht, hl.eventually
    (Metric.closedBall_mem_nhds _ (half_pos (zero_lt_one (α := ℝ))))] with z hz hp hl
  exact ⟨hz, hp, by rwa [← dist_eq_norm]⟩

lemma control_inj (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hc : ∀ x ∈ U, Control g x (jacmat f x)) (hU : Convex ℝ U) : InjOn f U := by
  intro x hx y hy h
  have hb := hU.norm_image_sub_le_of_norm_fderiv_le' hf
    (φ := ContinuousLinearMap.id ℝ E) (C := 1/2)
    (fun z hz => by rw [← matCL_jacmat]; exact (hc z hz).close) hy hx
  rw [h, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at hb
  by_contra hne
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    one_half_lt_one).not_ge hb

/-! ### Assemble the wave chart -/

/-- Output of `exists_chart`: a Cⁿ⁺¹ chart, putting the metric in wave gauge and
preserving temporality. Agrees with the original coordinates through one jet
initially. Near initial points where the metric is smooth, the transformed
metric is still smooth near the corresponding point. -/
public structure Chart (g : Lor M) (n : ℕ∞ω) (τ : ℝ)
    (e : OpenPartialHomeomorph E E) : Prop where
  isChart : IsChart M (n+1) e
  temporal : ∀ y ∈ e.target, ((g.inChart e).cone y).temporal dt
  gauge : ∀ y ∈ e.target, contracted (g.inChart e).mat y = 0
  jet : ∀ x ∈ e.source, x 0 = τ → e x = x ∧ jac M M e x = 1
  smooth : ∀ x ∈ e.source, x 0 = τ → ∀ S, g.Regular ∞ S → x ∈ S →
    ∃ S', (g.inChart e).Regular ∞ S' ∧ e x ∈ S'

variable [WaveSmoothAPI] [FinitePropagation] [CurvatureAPI]

lemma chart (hn : 1 ≤ n) {D : Set E} (hg : g.Regular n D) (hD : Convex ℝ D)
    (ht : ∀ x ∈ D, (g.cone x).temporal dt)
    (hf : ∀ x ∈ D, SolvesAt g n τ f x)
    (hc : ∀ x ∈ D, Control g x (jacmat f x)) :
    ∃ e : OpenPartialHomeomorph E E, e.source = D ∧ Chart g n τ e := by
  have cd : CdOn M M (n+1) f D :=
    cdOn_flat_iff.mpr fun x hx => (hf x hx).cd.contDiffWithinAt
  have inj := control_inj (fun x hx => (hf x hx).cd.differentiableAt (by simp)) hc hD
  obtain ⟨e, rfl, rfl, sym⟩ := cd.inverse le_add_self hg.isOpen (fun x hx => (hc x hx).det) inj
  have he : IsChart M (n+1) e := ⟨cd, sym⟩
  have hi := (g.isoEmb_chart he).toLocalIso
  refine ⟨e, rfl, he, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [← e.right_inv hy]
    exact (hi.temporal_iff (e.map_target hy)).mp (hc _ (e.map_target hy)).temporal
  · have hr := (hg.inChart he Subset.rfl).of_le hn
    intro y hy
    obtain ⟨x, hx, rfl⟩ := e.surjOn hy
    have hh := hf x hx
    rw [gauge_identity (hh.cd.of_le (add_le_add_left hn 1)) (hc x hx).det
      (hg.isMetricAt_flat hx).isSymm (hr.isMetricAt_flat hy) (hi.eventuallyEq_mat hx),
      hh.resid, neg_zero]
  · intro x hx hτ
    obtain ⟨h, hd⟩ := (hf x hx).jet hτ
    exact ⟨h, (congrArg asMatrix hd).trans (jacmat_id (z := x))⟩
  · intro x hx hτ S hS hxs
    have hs := solve_smooth hn ((hg.isOpen.eventually_mem hx).mono hf) hS hxs (ht x hx) hτ
    obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp (hs.and (hS.isOpen.eventually_mem hxs))
    let e' := e.restrOpen V ho
    have cd' : CdOn M M ∞ e' e'.source :=
      cdOn_flat_iff.mpr fun _ hy => (hV hy.2).1.contDiffWithinAt
    have he' : IsChart M (∞+1) e' :=
      ⟨cd', cd'.symm (by decide) (fun y hy => (hc y hy.1).det)⟩
    have hr := hS.inChart he' (fun _ hy => (hV hy.2).2)
    exact ⟨_, hr, e'.map_source ⟨hx, hxV⟩⟩

/-- On a uniform neighborhood of `x`, one can erect local wave coordinates starting
at any nearby time. See `Chart` for the properties. -/
public theorem exists_chart (hn : 10 ≤ n) (hn' : n ≤ ∞) (hg : g.Regular (n+12) U)
    (hx : x ∈ U) (ht : (g.cone x).temporal dt) :
    ∃ D : Set E, IsOpen D ∧ x ∈ D ∧ D ⊆ U ∧ ∀ᶠ τ in 𝓝 (x 0),
      ∃ e : OpenPartialHomeomorph E E, e.source = D ∧ Chart g n τ e := by
  have hc := hg.toGoodOn.continuousOn.continuousAt (hg.isOpen.mem_nhds hx)
  obtain ⟨f, hf⟩ := solve hn hn' hg hx ht (control hc ht)
  obtain ⟨I, hI, V, hV, h⟩ := Filter.mem_prod_iff.mp hf
  have ht' := hc.tendsto.eventually_temporal tendsto_const_nhds ht
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV (inter_mem (hg.isOpen.mem_nhds hx) ht'))
  have hs : Metric.ball x r ⊆ U := fun _ hy => (hb hy).2.1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hr, hs,
    mem_of_superset hI fun τ hτ => ?_⟩
  exact chart (f := f τ) (le_trans (by decide) hn)
    ((hg.of_le le_self_add).mono Metric.isOpen_ball hs)
    (convex_ball ..) (fun _ hy => (hb hy).2.2)
    (fun y hy => (@h (τ, y) ⟨hτ, (hb hy).1⟩).1)
    (fun y hy => (@h (τ, y) ⟨hτ, (hb hy).1⟩).2)

end

open Ein

abbrev gaugeSource : E → Settings := fun _ => target 0

/-- In wave coordinates on an Einstein spacetime, the gauge constraint
and reduced-system residual vanish. -/
lemma gauge_solution [Reduction]
    {Λ : ℝ} {g : Lor M} {U : Set E}
    (hg : g.Einstein Λ 2 U) (hc : ∀ y ∈ U, contracted g.mat y = 0) :
    ∀ y ∈ U, C gaugeSource g.mat y = 0 ∧ FΛ Λ gaugeSource g.mat y = 0 := by
  have hC (y) (hy : y ∈ U) : C gaugeSource g.mat y = 0 := by
    have hm := hg.toRegular.isMetricAt_flat hy
    rw [C, gaugeSource, gauge_target, add_zero, gaugePrincipal_eq hm.isSymm hm.det_ne]
    change g.mat y *ᵥ contracted g.mat y = 0
    rw [hc y hy, mulVec_zero]
  intro y hy
  exact ⟨hC y hy, (ricci_iff Λ contDiffAt_const (hg.toRegular.isMetricAt_flat hy)
    ((hg.isOpen.eventually_mem hy).mono hC)).mp ((Lor.einstein_flat.mp hg).2 y hy)⟩

/-! ## Local uniqueness

`rep`: Starting in arbitrary coordinates, first change to adapted ones.
In these coordinates the initial slice is horizontal, with normalized time
vector. Next change again to wave coordinates; on the slice this change
is the identity through first order. This gives a normal form.

`Rep.unique`: Two Einstein developments with the same induced data have
the same normal-form metric, as germs, since both satisfy the reduced
equations and the gauge uniquely determines the full Cauchy data.

It remains to compose the coordinates and upgrade isometry regularity.
-/

section

local notation "ι" => (tx 0 : V 3 → E)
local notation "row" => (-dt)

variable {N P : Mfd 4} {x : V 3}

/-- Represent a sliced spacetime germ in harmonic coordinates whose time
vector on the slice is the future unit normal. -/
structure Rep (g : Lor N) (U : Set N) (f : V 3 → N) (x : V 3)
    (a : E → Mat 4 4) (D : Set E) (φ : E → N) : Prop where
  mem : ι x ∈ D
  iso : (Lor.ofSlice a).IsoEmb g 10 D U φ
  slice_eq : φ ∘ ι =ᶠ[𝓝 x] f
  sliced : ∀ y ∈ D, Sliced (a y)
  gauge : ∀ y ∈ D, contracted a y = 0
  row_eq : ∀ᶠ y in 𝓝 x, a (ι y) 0 = row

lemma jac_extendData {f v : V 3 → E}
    (hd : DifferentiableAt ℝ (extendData 0 f v) (ι x)) :
    jacmat (extendData 0 f v) (ι x) = prependCol (v x) (jacmat f x) := by
  ext i j
  rw [jacmat_apply]
  induction j using Fin.cases with
  | zero => rw [pd_extendData hd, prependCol_apply_zero]
  | succ j =>
    rw [← pd_tx_right hd, funext (extendData_tx 0 f v), prependCol_apply_succ, jacmat_apply]

lemma prepending {c : Cone 4} {A : Mat 4 3}
    (h : c.Good) (hp : (pull c.g A).PosDef) :
    let B := prependCol (c.normal A) A
    B.det ≠ 0 ∧ (c.pull B).temporal dt ∧ pull c.g B 0 = row := by
  dsimp only
  have ht := h.normal_time hp
  rw [h.pull_prepend hp ht]
  refine ⟨h.prepend_det_ne hp ht, (h.sliced_prepend hp ht).temporal, ?_⟩
  funext i
  rw [pull_apply, prependCol_col_zero, Pi.neg_apply]
  induction i using Fin.cases with
  | zero => rw [prependCol_col_zero, h.normal_unit hp, Pi.single_eq_same]
  | succ i =>
    rw [prependCol_col_succ, h.normal_perp_col hp,
      Pi.single_eq_of_ne (Fin.succ_ne_zero i), neg_zero]

lemma continuous_incl : Continuous ι := continuous_const.tx continuous_id

/-- Preliminary adapted coordinates, in an existing chart. Use a straight
extrusion in the direction of the properly normalized normal. -/
lemma adapted {g : Lor M} {U : Set E} {f : V 3 → E}
    (hg : g.Regular 30 U)
    (hx : f x ∈ U)
    (hf : ContDiffAt ℝ 30 f x)
    (hp : ∀ᶠ y in 𝓝 x, (g.first (flat 3) f y).PosDef) :
    ∃ (b : Lor M) (B : Set E) (F : E → E), ι x ∈ B ∧
      b.IsoEmb g 22 B U F ∧ F ∘ ι = f ∧
      (b.cone (ι x)).temporal dt ∧
      ∀ᶠ y in 𝓝 x, b.mat (ι y) 0 = row := by
  let A := jacmat f
  let c := g.cone ∘ f
  let v y := (c y).normal (A y)
  change ∀ᶠ y in 𝓝 x, (pull (c y).g (A y)).PosDef at hp
  have cv : ContDiffAt ℝ 29 v x := Cone.contDiffAt_normal
    ((hg.toGoodOn.continuousOn.continuousAt (hg.isOpen.mem_nhds hx)).comp hf.continuousAt)
    (((hg.contDiffAt hx).comp x hf).of_le (by decide))
    (hf.jacmat le_rfl) (hg.good _ hx) hp.self_of_nhds
  let F := extendData 0 f v
  let b := g.pullback M F
  have cF : ContDiffAt ℝ 29 F (ι x) := contDiffAt_extendData
    (by rw [sp_tx]; exact hf.of_le (by decide))
    (by rwa [sp_tx]) _
  have eq (y) : F (ι y) = f y := extendData_tx ..
  have mx : F (ι x) ∈ U := (eq x).symm ▸ hx
  have cF' := (cF.eventually (by decide)).and
    (cF.continuousAt.eventually (hg.isOpen.eventually_mem mx))
  have h : ∀ᶠ y in 𝓝 x, (jacmat F (ι y)).det ≠ 0 ∧
      (b.cone (ι y)).temporal dt ∧ b.mat (ι y) 0 = row := by
    filter_upwards [hp, (continuous_incl.tendsto x).eventually cF'] with y pos reg
    obtain ⟨r, m⟩ := reg
    change _ ∧ ((g.cone (F (ι y))).pull (jacmat F (ι y))).temporal dt ∧
      pull (g.cone (F (ι y))).g (jacmat F (ι y)) 0 = row
    rw [eq y] at m ⊢
    rw [jac_extendData (r.differentiableAt (by decide))]
    exact prepending (hg.good _ m) pos
  have h0 := h.self_of_nhds
  have hd := (cF.jacmat (r := 0) (by decide)).continuousAt.matrix_det.eventually_ne h0.1
  obtain ⟨S, hS, ho, hxs⟩ := mem_nhds_iff.mp (cF'.and hd)
  have iso : b.LocalIso g 22 S U F :=
    Lor.localIso_pullback ho (fun _ hy => (hS hy).1.2)
      (cdOn_flat_iff.mpr fun _ hy => ((hS hy).1.1.of_le (by decide)).contDiffWithinAt)
      (fun _ hy => (hS hy).2)
  obtain ⟨B, hB, -, i⟩ := iso.exists_isoEmb hxs
  exact ⟨_, _, _, hB, i, funext eq, h0.2.1, h.mono fun _ hy => hy.2.2⟩

section

variable [WaveSmoothAPI] [FinitePropagation] [CurvatureAPI]

lemma rep_flat {g : Lor M} {U : Set E} {f : V 3 → E}
    (hg : g.Regular 30 U) (hx : f x ∈ U) (hf : ContDiffAt ℝ 30 f x)
    (hp : ∀ᶠ y in 𝓝 x, (g.first (flat 3) f y).PosDef) :
    ∃ a D φ, Rep g U f x a D φ := by
  obtain ⟨b, B, F, hxB, iso, eq, ht, hw⟩ := adapted hg hx hf hp
  have rb := iso.toLocalIso.regular (hg.of_le (by decide)) reg_flat
  obtain ⟨D, -, hxD, hs, h⟩ := exists_chart (n := 10) le_rfl (by decide) rb hxB ht
  rw [tx_zero] at h
  obtain ⟨e, rfl, he⟩ := h.self_of_nhds
  have n := (continuous_incl.tendsto x).eventually (e.open_source.eventually_mem hxD)
  let c := b.inChart e
  have rc := (rb.of_le (show 10 ≤ _ by decide)).inChart he.isChart hs
  have iso' : c.IsoEmb g 10 e.target U (F ∘ e.symm) :=
    ((iso.restrict e.open_source hs).of_le (by decide)).comp (b.isoEmb_chart_symm he.isChart)
  obtain ⟨s, q⟩ := rc.toGoodOn.eq_ofSlice fun y hy => Lor.temporalAt_proj_iff.mpr (he.temporal y hy)
  refine ⟨c.mat, e.target, F ∘ e.symm, ?_, iso'.congr_cone q.symm (eqOn_refl _ _), ?_,
    s, he.gauge, ?_⟩
  · rw [← (he.jet _ hxD rfl).1]
    exact e.map_source hxD
  · filter_upwards [n] with y hy
    have ee := e.left_inv hy
    rw [(he.jet _ hy rfl).1] at ee
    rw [Function.comp_apply, Function.comp_apply, ee]
    exact congrFun eq y
  · filter_upwards [n, hw] with y hy hyw
    have m := (b.isoEmb_chart he.isChart).toLocalIso.mat hy
    obtain ⟨ey, jy⟩ := he.jet _ hy rfl
    rw [ey, jy, pull_one] at m
    exact (congrArg (fun a : Mat 4 4 => a 0) m).trans hyw

lemma rep [SurfaceAPI] {g : Lor N} {U : Set N} {f : V 3 → N}
    (hg : g.Regular 30 U) (hx : f x ∈ U)
    (hf : ∀ᶠ y in 𝓝 x, CdAt (flat 3) N 30 f y)
    (hp : ∀ᶠ y in 𝓝 x, (g.first (flat 3) f y).PosDef) :
    ∃ a D φ, Rep g U f x a D φ := by
  obtain ⟨e, he, hs, -, hc, -⟩ := hg.exists_flatChart hx
  have i := (g.isoEmb_chart hc).toLocalIso
  have fx := hf.self_of_nhds
  have n := fx.continuousAt.eventually (e.open_source.eventually_mem he)
  have hgc := CdAt.comp («M» := flat 3) (N := N) (P := M) (k := 30)
    (f := f) (g := e) x ((i.cdAt he).of_le (by decide)) fx
  obtain ⟨a, D, φ, r⟩ := rep_flat (f := e ∘ f) (hg.inChart hc hs) (e.map_source he)
    (cdAt_flat_iff.mp hgc) (by
      filter_upwards [n, hf, hp] with y hy fy py
      rwa [i.first_comp (fy.of_le (by decide)) hy])
  have j := (g.isoEmb_chart_symm hc).mono e.open_target Subset.rfl
    (fun _ hy => hs (e.map_target hy))
  refine ⟨_, _, _, r.mem, (j.of_le (by decide)).comp r.iso, ?_,
    r.sliced, r.gauge, r.row_eq⟩
  filter_upwards [r.slice_eq, n] with y hy my
  exact (congrArg e.symm hy).trans (e.left_inv my)

end

variable {g : Lor N} {U : Set N} {f : V 3 → N}
  {a : E → Mat 4 4} {D : Set E} {φ : E → N}
  {h : Lor P} {W : Set P} {f' : V 3 → P}
  {b : E → Mat 4 4} {D' : Set E} {ψ : E → P}
  {Λ : ℝ}

section
variable [CauchyAPI] [SurfaceAPI] [SecondAPI]

/-- The Cauchy data in this gauge are determined by geometric data. -/
lemma Rep.initial (r : Rep g U f x a D φ) (hg : g.Regular 10 U)
    (hz : ∀ y ∈ D, C gaugeSource a y = 0) :
    ∀ᶠ y in 𝓝 x,
      slice a 0 y = assemble row (g.first (flat 3) f y) ∧
      slice (pd 0 a) 0 y = velocity (slice gaugeSource 0) (slice a 0)
        (g.dataK (flat 3) f) 0 y := by
  have i := r.iso.toLocalIso
  have reg := (i.regular hg reg_flat).of_le (show 1 ≤ _ by decide)
  filter_upwards [r.slice_eq.eventually_nhds, r.row_eq,
    (continuous_incl.tendsto x).eventually (i.isOpen.eventually_mem r.mem)] with y eq wy hy
  have hm : Coord.IsMetricAt 1 a (ι y) := reg.isMetricAt_flat hy
  have hs := r.sliced _ hy
  have he := data_ofSlice hm hs
  unfold Lor.data at he
  obtain ⟨hH, hK⟩ := Prod.mk.inj he
  have pos : ((Lor.ofSlice a).first (flat 3) ι y).PosDef :=
    hH.symm ▸ hs.sliceMetric_posDef
  have hf : CdAt (flat 3) M 2 ι y :=
    cdAt_flat_iff.mpr (contDiff_const.tx contDiff_id).contDiffAt
  change φ ∘ ι =ᶠ[𝓝 y] f at eq
  have heH : g.first (flat 3) f y = dataH (slice a 0) y :=
    (Lor.first_congr .rfl eq.symm).trans
      ((i.first_comp (hf.of_le (by decide)) hy).trans hH)
  have heK : g.dataK (flat 3) f y = dataK (slice a 0) (slice (pd 0 a) 0) y :=
    (Lor.dataK_congr .rfl eq.symm).trans
      (((i.of_le (by decide)).dataK_comp (hg.of_le (by decide)) hf hy pos).trans hK)
  constructor
  · rw [heH, ← wy]
    exact (CauchyAPI.assemble_sliceMetric hs.isSymm).symm
  · symm
    have heC := (CauchyAPI.dataC_slice gaugeSource (hm.contDiffAt.differentiableAt (by decide))).trans
      (hz _ hy)
    exact Eq.trans (CauchyAPI.velocity_congr rfl .rfl heK heC.symm)
      (CauchyAPI.velocity_data _ hs (pd_symm hm.2 0))

lemma Rep.unique [Ein.Evolution] [Reduction] [CurvatureAPI]
    (r : Rep g U f x a D φ) (s : Rep h W f' x b D' ψ)
    (hg : g.Einstein Λ 10 U) (hh : h.Einstein Λ 10 W)
    (hH : g.first (flat 3) f =ᶠ[𝓝 x] h.first (flat 3) f')
    (hK : g.dataK (flat 3) f =ᶠ[𝓝 x] h.dataK (flat 3) f') :
    a =ᶠ[𝓝 (ι x)] b := by
  have l : (2 : ℕ∞ω) ≤ 10 := by decide
  have ha := (r.iso.toLocalIso.einstein l hg reg_flat).of_le l
  have hb := (s.iso.toLocalIso.einstein l hh reg_flat).of_le l
  have qa := gauge_solution ha r.gauge
  have qb := gauge_solution hb s.gauge
  have i := r.initial hg.toRegular (fun _ h => (qa _ h).1)
  have j := s.initial hh.toRegular (fun _ h => (qb _ h).1)
  have e : slice a 0 =ᶠ[𝓝 x] slice b 0 := by
    filter_upwards [i, j, hH] with y ia ib he
    rw [ia.1, ib.1, he]
  have na := ha.isOpen.eventually_mem r.mem
  have nb := hb.isOpen.eventually_mem s.mem
  refine Ein.Evolution.unique_germ (S := gaugeSource) Λ contDiffAt_const
    (ha.toRegular.contDiffAt r.mem) (hb.toRegular.contDiffAt s.mem)
    (na.mono r.sliced) (nb.mono s.sliced)
    ((na.and nb).mono fun _ h => (qa _ h.1).2.trans (qb _ h.2).2.symm)
    e ?_
  filter_upwards [i, j, e.eventually_nhds, hK] with y ia ib he hk
  rw [ia.2, ib.2]
  exact CauchyAPI.velocity_congr rfl he hk rfl

end

lemma Rep.compare
    (r : Rep g U f x a D φ) (s : Rep h W f' x b D' ψ)
    (e : a =ᶠ[𝓝 (ι x)] b) :
    ∃ B Φ, f x ∈ B ∧ B ⊆ U ∧ g.IsoEmb h 10 B W Φ ∧ Φ ∘ f =ᶠ[𝓝 x] f' := by
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp
    (e.and ((r.iso.isOpen.eventually_mem r.mem).and (s.iso.isOpen.eventually_mem s.mem)))
  have i := r.iso.restrict ho (fun _ hy => (hV hy).2.1)
  have j : (Lor.ofSlice a).IsoEmb h 10 V W ψ :=
    (s.iso.restrict ho (fun _ hy => (hV hy).2.2)).congr_cone
      (fun _ hy => congrArg Cone.ofSlice (hV hy).1) (eqOn_refl _ _)
  have : Nonempty M := ⟨ι x⟩
  refine ⟨φ '' V, _, ⟨_, hxV, r.slice_eq.eq_of_nhds⟩, i.mapsTo.image_subset,
    j.comp i.invFunOn, ?_⟩
  filter_upwards [r.slice_eq, s.slice_eq, (continuous_incl.tendsto x).eventually
    (ho.eventually_mem hxV)] with y hy hy' hyV
  rw [Function.comp_apply, Function.comp_apply, ← hy, Function.comp_apply,
    i.injOn.leftInvOn_invFunOn hyV]
  exact hy'

end

public theorem localUnq [WaveSmoothAPI] [FinitePropagation] [CurvatureAPI]
    [SurfaceAPI] [SecondAPI] [CauchyAPI] [Ein.Evolution] [Reduction] :
    LocalUnq := by
  constructor
  intro Λ N P g h U W k hk hk' hg hh f f' S hS hf hf' hm hm' hp hH hK x hx
  have n := hS.eventually_mem hx
  obtain ⟨a, D, φ, r⟩ := rep (hg.toRegular.of_le hk) (hm hx)
    (n.mono fun _ y => hf.cdAt (hS.mem_nhds y)) (n.mono hp)
  obtain ⟨b, D', ψ, s⟩ := rep (hh.toRegular.of_le hk) (hm' hx)
    (n.mono fun _ y => hf'.cdAt (hS.mem_nhds y))
    (n.mono fun _ y => hH y ▸ hp _ y)
  have l : 10 ≤ k := le_trans (by decide) hk
  have e := r.unique s (hg.of_le l) (hh.of_le l)
    (n.mono fun _ y => hH y) (n.mono fun _ y => hK y)
  obtain ⟨B, Φ, hxB, hB, i, hΦ⟩ := r.compare s e
  have lt : k < ω := lt_of_le_of_lt hk' (by decide)
  exact ⟨B, Φ, hxB, hB, (i.of_le (by decide)).upgrade lt.ne
    (hg.toRegular.mono i.isOpen hB) hh.toRegular, hΦ⟩

/-! ## Propagation of smoothability

First choose coordinates realizing smoothness wherever possible (`WhitneyAPI`).
Then by a smooth change arrange that coordinate 0 is temporal. Finally switch
to wave coordinates, starting at slice time τ slightly before our point x,
and use domain-of-dependence propagation of smoothness for the reduced system.
Precisely:

* The wave chart domain can be fixed independently of τ.
* For the dependence set we can take the causal past of x truncated at the slice,
  in a local compact neighborhood. This is a compact set confined to the
  interior (`confinement`). Thus it allows past steps even in the new coordinates
  (`truncated_step`).
* If all prior points are truly smooth, the metric in wave coordinates will
  be smooth near the bottom of this truncated past; hence also near x
  (`trueSmooth_flat`).
-/

section
variable [Lor.PathTheory] {g : Lor M} {U D : Set E} {x : E}

def truncated (g : Lor M) (D : Set E) (x : E) (τ : ℝ) : Set E :=
  {y | g.Causal D y x ∧ τ ≤ y 0}

lemma confinement [Lor.LimitAPI] (hg : g.GoodOn D) (hD : IsCompact D)
    (ht : g.TemporalOn (fun y : E => y 0) D) (hx : x ∈ interior D) :
    ∀ᶠ τ in 𝓝 (x 0), IsCompact (truncated g D x τ) ∧ truncated g D x τ ⊆ interior D := by
  let K : Set E := {y | g.Causal D y x}
  have hc : IsClosed K :=
    ((ht.stronglyCausal hg).isClosed_causal hg hD).preimage
      (continuous_id.prodMk continuous_const)
  have hK : IsCompact K :=
    hD.of_isClosed_subset hc (fun _ hy => Lor.Causal.left_mem hy)
  have n : ∀ᶠ τ in 𝓝 (x 0), ∀ y ∈ K \ interior D, y 0 < τ := by
    rcases (K \ interior D).eq_empty_or_nonempty with e|ne
    · rw [e]; exact .of_forall fun _ _ hy => hy.elim
    obtain ⟨z, hz, hm⟩ := (hK.diff isOpen_interior).exists_isMaxOn ne
      (continuous_apply 0).continuousOn
    have lt : z 0 < x 0 := Lor.Causal.temporal_lt hz.1 hg ht (ne_of_mem_of_not_mem hx hz.2).symm
    filter_upwards [lt_mem_nhds lt] with τ hτ using fun y hy => lt_of_le_of_lt (hm hy) hτ
  filter_upwards [n] with τ hτ
  exact ⟨hK.inter_right (isClosed_le continuous_const (continuous_apply 0)),
    fun y hy => by
      by_contra hf
      exact (hτ y ⟨hy.1, hf⟩).not_ge hy.2⟩

lemma truncated_step {e : OpenPartialHomeomorph E E} (he : IsChart M 1 e)
    (hg : g.GoodOn D)
    {τ : ℝ} {y : E} (hyD : D ∈ 𝓝 y) (hy : g.Causal D y x)
    (ht : τ < y 0) (hye : y ∈ e.source)
    (hc : Cone.ofSlice ((g.inChart e).mat (e y)) = (g.inChart e).cone (e y)) :
    PastStep (g.inChart e).mat (e '' truncated g D x τ) (e y) := by
  intro v pos neg
  have tim : ((g.inChart e).cone (e y)).time v := by
    rw [← hc, Cone.ofSlice_time]
    exact ⟨neg, pos⟩
  obtain ⟨B, hB, V, hV, h⟩ := hg.chron_displacement hyD he hye tim
  have n : Tendsto (fun a : ℝ => e y - a • v) (𝓝[>] 0) (𝓝 (e y)) := by
    have c : Continuous (fun a : ℝ => e y - a • v) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa only [zero_smul, sub_zero] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have n' := (e.tendsto_symm hye).comp n
  filter_upwards [self_mem_nhdsWithin, n (e.open_target.mem_nhds (e.map_source hye)),
    n' hB, (((continuous_apply 0).tendsto y).comp n') (le_mem_nhds ht)] with a pos mem inB le
  refine ⟨_, ⟨?_, le⟩, e.right_inv mem⟩
  change g.Causal D (e.symm (e y - a • v)) x
  change 0 < a at pos
  refine ((h _ inB _ (mem_of_mem_nhds hB) _ (inv_pos.mpr pos) ?_).causal hg).trans hy
  rw [Function.comp_apply]
  rw [e.right_inv mem, sub_sub_cancel, inv_smul_smul₀ pos.ne']
  exact mem_of_mem_nhds hV

variable [WaveSmoothAPI] [FinitePropagation] [CurvatureAPI] [Ein.Evolution]
  [Reduction] [Lor.LimitAPI] {Λ : ℝ}

lemma trueSmooth_flat (hg : g.Einstein Λ 40 U) (hx : x ∈ U)
    (ht : (g.cone x).temporal dt)
    (hp : ∀ y, g.Causal U y x → y ≠ x → ∃ S, g.Regular ∞ S ∧ y ∈ S) :
    g.TrueSmooth x := by
  obtain ⟨A, ho, hxA, hA, charts⟩ := exists_chart (n := 22) (by decide) (by decide)
    (hg.toRegular.of_le (by decide)) hx ht
  have cont := hg.toGoodOn.continuousOn.continuousAt (hg.isOpen.mem_nhds hx)
  obtain ⟨D, hxD, hs, hD⟩ := LocallyCompactSpace.local_compact_nhds x _
    ((ho.eventually_mem hxA).and (cont.tendsto.eventually_temporal tendsto_const_nhds ht))
  have sub : D ⊆ U := fun _ hy => hA (hs hy).1
  have gd := hg.toGoodOn.mono sub
  have conf := confinement gd hD
    (fun _ hy => Lor.temporalAt_proj_iff.mpr (hs hy).2)
    (mem_interior_iff_mem_nhds.mpr hxD)
  have n := (conf.and charts).filter_mono (nhdsWithin_le_nhds (s := Iio (x 0)))
  have lt : ∀ᶠ τ in 𝓝[<] (x 0), τ < x 0 := self_mem_nhdsWithin
  obtain ⟨τ, hτ, ⟨k, ky⟩, e, rfl, ch⟩ := (lt.and n).exists
  let T := truncated g D x τ
  let B := e '' (T ∩ {y | y 0 = τ})
  have s : T ⊆ e.source := fun _ hy => (hs (interior_subset (ky hy))).1
  have t : e '' T ⊆ e.target := (e.mapsTo.mono_left s).image_subset
  have hK := k.image_of_continuousOn (e.continuousOn.mono s)
  have hB : IsCompact B :=
    (k.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image_of_continuousOn
      (e.continuousOn.mono (inter_subset_left.trans s))
  have gx := (hg.of_le (show 22 ≤ _ by decide)).inChart (by decide) ch.isChart hA
  have q := gauge_solution (gx.of_le (by decide)) ch.gauge
  have smooth : ∀ᶠ y in 𝓝 (e x), ContDiffAt ℝ ∞ (g.inChart e).mat y := by
    refine Ein.Evolution.smooth_upgrade (S := gaugeSource) Λ hK hB.isClosed
      (fun _ _ => .of_forall fun _ => contDiffAt_const)
      (fun _ h => gx.toRegular.contDiffAt (t h))
      (fun _ h => (gx.isOpen.eventually_mem (t h)).mono fun _ h' =>
        (gx.good _ h').sliced (ch.temporal _ h'))
      (fun _ h => (gx.isOpen.eventually_mem (t h)).mono fun _ h' => (q _ h').2)
      ?_ ?_ _ ⟨x, ⟨.refl (mem_of_mem_nhds hxD), hτ.le⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩ n
      have lt : τ < y 0 := lt_of_le_of_ne hy.2 fun eq => n ⟨y, ⟨hy, eq.symm⟩, rfl⟩
      have ey := e.map_source (s hy)
      exact truncated_step (ch.isChart.of_le (by decide)) gd
        (mem_interior_iff_mem_nhds.mp (ky hy)) hy.1 lt (s hy)
        ((gx.good _ ey).slice_eq (ch.temporal _ ey))
    · rintro _ ⟨-, y, ⟨hy, eq⟩, rfl⟩
      obtain ⟨S, gS, yS⟩ := hp y (hy.1.mono sub) (by rintro rfl; exact hτ.ne eq.symm)
      obtain ⟨_, hr, h⟩ := ch.smooth y (s hy) eq S gS yS
      exact (hr.isOpen.eventually_mem h).mono fun _ hy => hr.contDiffAt hy
  obtain ⟨_, hi, op, hx'⟩ := mem_nhds_iff.mp
    (smooth.and (gx.isOpen.eventually_mem (e.map_source hxA)))
  have hr := Lor.regular_flat.mpr
    ⟨gx.toGoodOn.mono (fun _ h => (hi h).2), op, fun _ h => (hi h).1.contDiffWithinAt⟩
  exact (g.isoEmb_chart ch.isChart).toLocalIso.trueSmooth (by decide) hxA
    (hr.trueSmooth hx')

omit [WaveSmoothAPI] [FinitePropagation] [CurvatureAPI] [Ein.Evolution] [Reduction] [Lor.LimitAPI] in
lemma prior_chart {N : Mfd 4} {h : Lor N} {W : Set N} {z : N}
    {e : OpenPartialHomeomorph N E} (he : IsChart N 41 e)
    (hz : z ∈ e.source) (hs : e.source ⊆ W) {y : E}
    (c : (h.inChart e).Causal e.target y (e z)) (n : y ≠ e z) :
    h.Causal W (e.symm y) z ∧ e.symm y ≠ z := by
  have p := c.of_inChart (he.of_le (by decide)) Subset.rfl
    (fun _ hy => hs (e.map_target hy))
  rw [e.left_inv hz] at p
  exact ⟨p, fun eq => n ((e.right_inv c.left_mem).symm.trans (congrArg e eq))⟩

lemma trueSmooth_flat' (hg : g.Einstein Λ 40 U) (hx : x ∈ U)
    (hp : ∀ y, g.Causal U y x → y ≠ x → ∃ S, g.Regular ∞ S ∧ y ∈ S) :
    g.TrueSmooth x := by
  obtain ⟨e, hx', hs, hz, he, hm⟩ := Lor.exists_flatChart (k := ∞+1) hg.isOpen
    (cdOn_flat_iff.mpr contDiff_id.contDiffOn) hx (hg.good _ hx)
  have he' : IsChart M (40+1) e := he.of_le (by decide)
  refine (g.isoEmb_chart he').toLocalIso.trueSmooth (by decide) hx'
    (trueSmooth_flat (hg.inChart (by decide) he' hs) (e.map_source hx') ?_ ?_)
  · rw [hz, hm]
    exact (sliced_eta 4).temporal
  · intro y c n
    obtain ⟨c', n'⟩ := prior_chart he' hx' hs c n
    obtain ⟨S, hr, hy⟩ := hp _ c' n'
    exact ⟨_, hr.inChartOn he, c.left_mem, hy⟩

variable [Lor.WhitneyAPI]

public theorem trueSmooth {N : Mfd 4} {h : Lor N} {W : Set N} {z : N}
    (hg : h.Einstein Λ 40 W) (hz : z ∈ W)
    (hp : ∀ y, h.Causal W y z → y ≠ z → h.TrueSmooth y) :
    h.TrueSmooth z := by
  obtain ⟨e, hz', hs, he, -, hr⟩ :=
    hg.toRegular.exists_chart_smooth (by decide) (by decide) hz
  refine (h.isoEmb_chart he).toLocalIso.trueSmooth (by decide) hz'
    (trueSmooth_flat' (hg.inChart (by decide) he hs) (e.map_source hz') ?_)
  intro y c n
  obtain ⟨c', n'⟩ := prior_chart he hz' hs c n
  exact ⟨_, hr, c.left_mem, hp _ c' n'⟩

public theorem regularityPropagation : RegularityPropagation := by
  constructor
  intro N h W z hg hz hp
  exact trueSmooth hg.einstein hz hp

end

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Harmonic.localUnq
  SmoothBranching.PDE.Harmonic.regularityPropagation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Harmonic
