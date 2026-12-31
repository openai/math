module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Spray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Sky densities via the vertical Hessian

This file prepares the packet densities. They converge weakly to mixed
aperture tests. We also have the exact pairing formula at finite width,
and the construction is smooth in local data.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab
open _root_.Set _root_.Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] sky_haar

/-!
## Vertical Hessian operators and their formal adjoints

In a momentum fiber, we will test by the mixed Hessian in one transverse
frame. In fixed coordinates this just contracts the vertical Hessian.
To build the adjoint send density we integrate by parts in those same
coordinates.
-/

namespace Fiber

abbrev Idx := Fin 3 × Fin 3

/-- Coefficient array of a vertical second-order operator. -/
abbrev Form := Idx → Sky → ℝ

def op (a : Form) (f : Sky → ℝ) (z : Sky) : ℝ :=
  ∑ i, a i z * vh i.1 i.2 f z

def adj (a : Form) (k : Sky → ℝ) (z : Sky) : ℝ :=
  ∑ i, vh i.2 i.1 (fun y => k y * a i y) z

variable {n : WithTop ℕ∞} {f k : Sky → ℝ} {z : Sky} {a : Form}

lemma cd_vertical (h : ContDiffAt ℝ (n + 1) f z) (i : Fin 3) :
    ContDiffAt ℝ n (vertical i f) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cd_vh (h : ContDiffAt ℝ (n + 2) f z) (i j : Fin 3) :
    ContDiffAt ℝ n (vh i j f) z :=
  cd_vertical (cd_vertical (by simpa [add_assoc, ← one_add_one_eq_two] using h) _) _

lemma cd_op (ha : ∀ i, ContDiffAt ℝ n (a i) z) (hf : ContDiffAt ℝ (n + 2) f z) :
    ContDiffAt ℝ n (op a f) z :=
  ContDiffAt.sum fun i _ => (ha i).mul (cd_vh hf _ _)

lemma cd_adj (ha : ∀ i, ContDiffAt ℝ (n + 2) (a i) z) (hk : ContDiffAt ℝ (n + 2) k z) :
    ContDiffAt ℝ n (adj a k) z :=
  ContDiffAt.sum fun i _ => cd_vh (hk.mul (ha i)) _ _

lemma support_vertical (i : Fin 3) : tsupport (vertical i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

lemma support_vh (i j : Fin 3) : tsupport (vh i j f) ⊆ tsupport f :=
  (support_vertical i).trans (support_vertical j)

lemma support_adj : tsupport (adj a k) ⊆ tsupport k := by
  refine closure_minimal ?_ (isClosed_tsupport k)
  intro x hx
  by_contra h
  exact hx (Finset.sum_eq_zero fun i _ =>
    image_eq_zero_of_notMem_tsupport fun hm => h (tsupport_mul_subset_left (support_vh _ _ hm)))

variable {S : Set Sky}

lemma cd_of_support (hk : tsupport k ⊆ S) (h : ∀ z ∈ S, ContDiffAt ℝ n k z) :
    ContDiff ℝ n k := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport k
  · exact h z (hk hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

lemma int_of_support (c : IsCompact S) (hk : tsupport k ⊆ S)
    (h : ∀ z ∈ S, ContinuousAt k z) : Integrable k := by
  have : Continuous k := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z ∈ tsupport k
    · exact h z (hk hz)
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hz).symm
  exact this.integrable_of_hasCompactSupport (c.of_isClosed_subset (isClosed_tsupport _) hk)

private lemma ibp (c : IsCompact S) (s : tsupport k ⊆ S)
    (hk : ∀ z ∈ S, ContDiffAt ℝ 1 k z)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) (i : Fin 3) :
    (∫ z, k z * vertical i f z) = - ∫ z, vertical i k z * f z :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_of_support c (tsupport_mul_subset_left.trans ((support_vertical i).trans s))
      (fun z hz => (cd_vertical (n := 0) (hk z hz) i).continuousAt.mul (hf z hz).continuousAt))
    (int_of_support c (tsupport_mul_subset_left.trans s) (fun z hz =>
      (hk z hz).continuousAt.mul (cd_vertical (n := 0) (hf z hz) i).continuousAt))
    (int_of_support c (tsupport_mul_subset_left.trans s) fun z hz =>
      (hk z hz).continuousAt.mul (hf z hz).continuousAt)
    (fun z _ => (cd_of_support s hk).contDiffAt.differentiableAt (by simp))
    (fun z hz => (hf z (s hz)).differentiableAt (by simp))

private lemma twice (c : IsCompact S) (s : tsupport k ⊆ S)
    (hk : ∀ z ∈ S, ContDiffAt ℝ 2 k z)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    (∫ z, k z * vh i j f z) = ∫ z, vh j i k z * f z := by
  have l : (1 : WithTop ℕ∞) ≤ 2 := by decide
  rw [vh, ibp c s (fun _ h => (hk _ h).of_le l) (fun _ h => cd_vertical (hf _ h) j) i]
  rw [ibp c ((support_vertical i).trans s) (fun _ h => cd_vertical (hk _ h) i)
      (fun _ h => (hf _ h).of_le l) j, neg_neg]
  rfl

lemma pair (c : IsCompact S) (s : tsupport k ⊆ S)
    (hk : ∀ z ∈ S, ContDiffAt ℝ 2 k z) (ha : ∀ z ∈ S, ∀ i, ContDiffAt ℝ 2 (a i) z)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) :
    (∫ z, adj a k z * f z) = ∫ z, k z * op a f z := by
  have hm (i) z (h : z ∈ S) := (hk z h).mul (ha z h i)
  have sm (i) : tsupport (fun z => k z * a i z) ⊆ S := tsupport_mul_subset_left.trans s
  simp only [adj, op, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (twice c (sm i) (hm i) hf _ _).symm
  · exact fun i _ => int_of_support c (tsupport_mul_subset_left.trans (sm i)) fun z h =>
      (hm i z h).continuousAt.mul (cd_vh (n := 0) (hf z h) _ _).continuousAt
  · exact fun i _ => int_of_support c
      (tsupport_mul_subset_left.trans ((support_vh _ _).trans (sm i))) fun z h =>
        (cd_vh (n := 0) (hm i z h) _ _).continuousAt.mul (hf z h).continuousAt

lemma hessian {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {u : X → ℝ} (h : ContDiffAt ℝ 2 u x) (v w : X) :
    fderiv ℝ (fun y => fderiv ℝ u y w) x v =
      fderiv ℝ (fderiv ℝ u) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (h.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 from le_rfl)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma op_eq (hf : ContDiffAt ℝ 2 f z) (v w : V 3)
    (ha : ∀ i, a i z = v i.1 * w i.2) :
    op a f z = fderiv ℝ (fderiv ℝ f) z (0, v) (0, w) := by
  have expand (u : V 3) : ((0, u) : Sky) = ∑ i, u i • (0, Pi.single i 1) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum, Pi.single_apply]
  rw [op, Fintype.sum_prod_type, expand v, map_sum, sum_apply, expand w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold vh vertical
  rw [hessian hf, ha, map_smul, map_smul]
  simp
  ring

end Fiber

/-!
## A fan of rectangular tests

Starting at a good node, we need nearby mixed tests centered also at off-axis
sample points, for a slightly perturbed metric. Work pointwise with
metric values. Choose an adapted orthonormal frame as in the control ports,
with the sampled ray as north pole. The two momentum vectors from the
transverse axes give a vertical Hessian tester with smoothly variable
coefficients. At base its action is the desired node mixed test.
Later, at other points the same tester is recovered, up to scaling, in the
shrinking-rectangle limit with any prescribed stencil shape.
-/

open Fiber
attribute [local instance] Node.makeTheory

structure Fan where
  ref : V 3
  scale : ℝ
  pos : 0 < scale

namespace Fan

local notation "M" => Mat 4 4

variable (j : Fan)

def node (z : Sky) : Node := (z.1, j.scale • z.2, j.ref)

def Nice (m : M) (z : Sky) := (j.node z).Good (fun _ => m)

/-- Momentum in the frame. -/
def leg (m : M) (z : Sky) (d : V 3) :=
  (j.node z).momentum (fun _ => m) 0 d

def coeff (i : Idx) (w : M × Sky) :=
  j.leg w.1 w.2 (Pi.single 0 1) i.1 * j.leg w.1 w.2 (Pi.single 1 1) i.2

def form (g : Met) : Form := fun i z => j.coeff i (g z.1, z)

/-- Sample directions in frame, magnifying all momenta by c. -/
def chart (m : M) (z : Sky) (c : ℝ) (w : V 2) : Sky :=
  (z.1, c • j.leg m z (skyDir w))

variable {j} {m : M} {z : Sky} {g : Met}

lemma Nice.good (h : j.Nice m z) : (j.node z).Good (fun _ => m) := h

/- Joint version of the pole and rotation calculation of NodeProof. -/

private def pole (j : Fan) (w : M × Sky) := (j.node w.2).pole (fun _ => w.1)
private def reference (j : Fan) (w : M × Sky) := (j.node w.2).reference (fun _ => w.1)

namespace Nice

variable (h : j.Nice m z)
include h

lemma sliced : Sliced m := h.good.sliced

private lemma cd_pole : ContDiffAt ℝ ∞ j.pole (m, z) := by
  have p : ContDiffAt ℝ ∞ (fun w : M × Sky => (j.node w.2).p) (m, z) :=
    by unfold Node.p node; dsimp; fun_prop
  have b := cda (Node.cd_base h.sliced) (m, z) contDiffAt_fst
  exact cda (contDiffAt_dir h.good.dir_ne) _
    (b.matrix_transpose.matrix_mulVec p).neg

private lemma cd_ref : ContDiffAt ℝ ∞ j.reference (m, z) :=
  contDiffAt_const.sub ((h.cd_pole.dotProduct contDiffAt_const).smul h.cd_pole)

lemma nearby : ∀ᶠ w in 𝓝 (m, z), Sliced w.1 → j.Nice w.1 w.2 := by
  have p : ContinuousAt (fun w : M × Sky => (j.node w.2).p) (m, z) :=
    by unfold Node.p node; dsimp; fun_prop
  filter_upwards [p.eventually_ne h.good.p_ne,
    h.cd_ref.continuousAt.eventually_ne h.good.reference_ne] with _ hp hr hs
  exact ⟨⟨hp, hr⟩, .of_forall fun _ => ⟨contDiffAt_const, hs⟩⟩

open scoped _root_.Matrix in
private lemma cd_rot :
    ContDiffAt ℝ ∞ (fun w => (j.node w.2).rot (fun _ => w.1)) (m, z) := by
  let e := dir ∘ j.reference
  have he : ContDiffAt ℝ ∞ e (m, z) :=
    cda (contDiffAt_dir h.good.reference_ne) _ h.cd_ref
  have hm : ContDiffAt ℝ ∞ (fun w => j.pole w ⨯₃ e w) (m, z) :=
    (isBoundedBilinearMap_of_linear crossProduct).contDiffAt_comp
      (B := fun x y : V 3 => x ⨯₃ y) h.cd_pole he
  apply contDiffAt_matrix.mpr
  intro i l
  fin_cases l
  · exact contDiffAt_pi.mp he i
  · exact contDiffAt_pi.mp hm i
  · exact contDiffAt_pi.mp h.cd_pole i

lemma cd_leg (d : V 3) :
    ContDiffAt ℝ ∞ (fun w => j.leg w.1 w.2 d) (m, z) := by
  have e := (cda (Node.cd_base h.sliced) (m, z) contDiffAt_fst).matrix_mul h.cd_rot
  exact ((e.matrix_inv h.good.origin.mat_det).matrix_transpose.matrix_mulVec
    contDiffAt_const).neg

lemma cd_coeff (i) : ContDiffAt ℝ ∞ (j.coeff i) (m, z) :=
  (contDiffAt_pi.mp (h.cd_leg _) i.1).mul (contDiffAt_pi.mp (h.cd_leg _) i.2)

lemma center : ∃ c : ℝ, 0 < c ∧ j.chart m z c 0 = z := by
  obtain ⟨d, hd, he⟩ := h.good.spot_zero
  have hl : j.leg m z (skyDir 0) = d • j.scale • z.2 := congrArg Prod.snd he
  have hp := mul_pos hd j.pos
  exact ⟨_, inv_pos.mpr hp, Prod.ext rfl (by
    change (d * j.scale)⁻¹ • j.leg m z (skyDir 0) = _
    rw [hl, ← mul_smul d, inv_smul_smul₀ hp.ne'])⟩

end Nice

private def legL (j : Fan) (m : M) (z : Sky) : V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := j.leg m z
      map_add' := by simp [leg, Node.momentum, Matrix.mulVec_add, add_comm]
      map_smul' := by simp [leg, Node.momentum, Matrix.mulVec_smul] }

variable (j m z)

lemma cd_chart {w : V 2} (hw : rad w < 1) (c : ℝ) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (j.chart m z c) w :=
  contDiffAt_const.prodMk ((contDiffAt_const (c := c)).smul
    ((j.legL m z).contDiff.comp_contDiffAt _ (cd_skyDir hw)))

lemma slope {w : V 2} (hw : rad w < 1) (i : Fin 2) (hi : w i = 0) (c : ℝ) :
    fderiv ℝ (j.chart m z c) w (Pi.single i 1) =
      c • (0, j.leg m z (Pi.single i.castSucc 1)) := by
  have h := ((j.legL m z).hasFDerivAt.comp w
    ((cd_skyDir (n := 1) hw).differentiableAt (by simp)).hasFDerivAt).const_smul c
  have e : fderiv ℝ skyDir w (Pi.single i 1) = Pi.single i.castSucc 1 := by
    rw [fderiv_skyDir hw, dotProduct_single_one, hi]
    ext k; fin_cases i <;> fin_cases k <;> simp
  change fderiv ℝ (fun x => (z.1, (c • ((j.legL m z) ∘ skyDir)) x)) w _ = _
  rw [((hasFDerivAt_const z.1 w).prodMk h).fderiv]
  simp [e]
  rfl

variable {j m z}

private def D' {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (v : X) (x : X) := fderiv ℝ f x v

private lemma dd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (h : ContDiffAt ℝ 2 f x)
    {u : ℝ → X} {v : X} (hu : HasDerivAt u v 0) (he : u 0 = x) (w : X) :
    HasDerivAt (fun r => D' f w (u r)) (fderiv ℝ (fderiv ℝ f) x v w) 0 := by
  subst x
  have c : ContDiffAt ℝ 1 (D' f w) (u 0) := (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  rw [← Fiber.hessian h]
  exact (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hu

/-- Vertical Hessian recovers, up to the common positive scaling, the mixed
test in this chart. -/
lemma mixed_chart {f : Sky → ℝ} (hf : ContDiffAt ℝ 2 f z) {c : ℝ}
    (he : j.chart (g z.1) z c 0 = z) :
    Control.mixed (f ∘ j.chart (g z.1) z c) = c ^ 2 * op (j.form g) f z := by
  let M₀ := g z.1
  let H := j.chart M₀ z c
  let e (i : Fin 2) : V 2 := Pi.single i 1
  let d (i : Fin 2) : Sky := (0, j.leg M₀ z (Pi.single i.castSucc 1))
  let u (r : ℝ) := r • e 0
  have u0 : u 0 = 0 := zero_smul _ _
  have hu : HasDerivAt u (e 0) 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (e 0)
  have hc : ContDiffAt ℝ 2 H 0 := j.cd_chart _ _ (by simp) c
  have hh : HasDerivAt (H ∘ u) (c • d 0) 0 := by
    have hd := (show DifferentiableAt ℝ H (u 0) by
      rw [u0]; exact hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hu
    rw [u0, slope _ _ _ (by simp) 0 rfl] at hd
    exact hd
  have ha := dd (cda hf _ hc he) hu u0 (e 1)
  rw [Control.mixed, iteratedFDeriv_two_apply]
  have hb := dd hf hh (by simpa only [Function.comp_apply, u0] using he) (c • d 1)
  have ev : Tendsto u (𝓝 0) (𝓝 0) := u0 ▸ hu.continuousAt.tendsto
  have evH : Tendsto (H ∘ u) (𝓝 0) (𝓝 z) := by
    exact (show H 0 = z from he) ▸ hc.continuousAt.tendsto.comp ev
  refine (ha.unique (hb.congr_of_eventuallyEq ?_)).trans ?_
  · have ehr : ∀ᶠ r in 𝓝 0, rad (u r) < 1 :=
      ev.eventually (continuous_rad.continuousAt.eventually (gt_mem_nhds (by simp)))
    filter_upwards [evH.eventually (hf.eventually (by decide)), ehr] with r h hr
    have dh : DifferentiableAt ℝ H (u r) :=
      (j.cd_chart _ _ (k := 1) hr c).differentiableAt (by simp)
    have df : DifferentiableAt ℝ f (H (u r)) := h.differentiableAt (by simp)
    rw [D', fderiv_comp _ df dh, ContinuousLinearMap.comp_apply,
      slope _ _ _ hr 1 (by simp [u, e])]
    rfl
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact congrArg (c ^ 2 * ·) (op_eq hf _ _ (fun _ => rfl)).symm

variable {a : Node}

/-- Agreement with the base mixed aperture. -/
structure Fits (j : Fan) (a : Node) (g : Met) : Prop where
  good : a.Good g
  nice : j.Nice (g (a.spot g 0).1) (a.spot g 0)
  chart (w) : j.chart (g (a.spot g 0).1) (a.spot g 0) 1 w = a.spot g (0, w)

lemma fits (h : a.Good g) : ∃ j, Fits j a g := by
  obtain ⟨d, hd, e⟩ := h.spot_zero
  let j : Fan := ⟨a.2.2, d⁻¹, inv_pos.mpr hd⟩
  have hn : j.node (a.spot g 0) = a := by
    simp [j, node, e, inv_smul_smul₀ hd.ne', Node.event, Node.p]
  have he : (a.spot g 0).1 = a.event := congrArg Prod.fst e
  refine ⟨j, h, ?_, fun w => ?_⟩
  · rw [Nice, hn, he]
    exact ⟨⟨h.p_ne, h.reference_ne⟩, .of_forall fun _ => ⟨contDiffAt_const, h.sliced⟩⟩
  · rw [chart, one_smul, leg, hn, he]
    simp only [Node.spot, Node.momentum, Node.mat, Node.center_zero]
    rfl

lemma Fits.test (h : j.Fits a g) {f : Sky → ℝ} (hf : ContDiffAt ℝ 2 f (a.spot g 0)) :
    Control.mixed (fun w => f (a.spot g (0, w))) = op (j.form g) f (a.spot g 0) := by
  simpa [Function.comp_def, h.chart] using mixed_chart hf (h.chart 0)

lemma Fits.smooth (h : j.Fits a g) :
    ∀ᶠ y in 𝓝 (a.spot g 0), ∀ i, ContDiffAt ℝ ∞ (j.form g i) y := by
  have h0 : (a.spot g 0).1 = a.event := a.center_zero g
  have ev : ∀ᶠ x in 𝓝 (a.spot g 0).1, ContDiffAt ℝ ∞ g x ∧ Sliced (g x) :=
    h0 ▸ h.good.smooth
  have t : ContinuousAt (fun y => (g y.1, y)) (a.spot g 0) :=
    (ev.self_of_nhds.1.continuousAt.comp continuousAt_fst).prodMk continuousAt_id
  filter_upwards [t.eventually h.nice.nearby, continuousAt_fst.eventually ev] with y hy hd i
  exact cda ((hy hd.2).cd_coeff i) y ((hd.1.comp y contDiffAt_fst).prodMk contDiffAt_id)

end Fan

/-!
## A slow approximate identity in sky space

By saturation we can use narrowing bumps with subpower smooth costs.
Against tests with locally limited jets, evaluation converges by a
weighted-average argument.
-/

section

variable {z : Sky} {k : Hy (Sky → ℝ)}

def Narrow (z : Sky) (k : Hy (Sky → ℝ)) :=
  ∀ U ∈ 𝓝 z, Ev (tsupport k ⊆ U)

lemma Narrow.compact (h : Narrow z k) : Ev (HasCompactSupport k) :=
  (h _ (Metric.closedBall_mem_nhds _ one_pos)).mono fun hh =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hh

lemma Narrow.mono (h : Narrow z k) {f : Hy (Sky → ℝ)} (he : Ev (tsupport f ⊆ tsupport k)) :
    Narrow z f := fun U hU => (he.and (h U hU)).mono fun x => x.1.trans x.2

lemma Narrow.near (h : Narrow z k) {y : Hy Sky} (hy : Ev (y ∈ tsupport k)) :
    Near (𝓝 z) y := by
  intro U hU
  exact ((h U hU).and hy).mono fun x => x.1 x.2

lemma Narrow.off (h : Narrow z k) {y : Hy Sky} (hy : ¬ Near (𝓝 z) y) :
    Ev (k =ᶠ[𝓝 y] 0) :=
  (ev_not.mpr (mt h.near hy)).mono fun hx =>
    notMem_tsupport_iff_eventuallyEq.mp hx

lemma Narrow.transfer (h : Narrow z k) {P : Hy (Sky → Prop)}
    (p : ∀ y : Hy Sky, Near (𝓝 z) y → Ev (P y)) :
    Ev (∀ y ∈ tsupport k, P y) :=
  ev_forall.mpr fun y => ev_imp.mpr fun hy => p y (h.near hy)

structure Blot (σ : Laser.Scale) (z : Sky) (k : Hy (Sky → ℝ)) : Prop where
  narrow : Narrow z k
  jets (y : Hy Sky) : Near (𝓝 z) y → SmoothJetAt σ.sub 1 k y
  mass : Ev (∫ y, k y = 1)
  nonneg : Ev (∀ y, 0 ≤ k y)

lemma blot (σ : Laser.Scale) (z : Sky) : ∃ k, Blot σ z k := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let B := Metric.closedBall z 1
  obtain ⟨u, h⟩ := sat (fun (n : ℕ) (f : Sky → ℝ) =>
    tsupport f ⊆ Metric.closedBall z (r n) ∧
    ContDiff ℝ ∞ f ∧ (∫ y, f y) = 1 ∧ (∀ y, 0 ≤ f y) ∧
    ∀ y ∈ B, jnorm n f y ≤ σ.L) (by
      intro n
      have hr : 0 < r n := by unfold r; positivity
      let b : ContDiffBump z := ⟨r n / 2, r n, half_pos hr, half_lt_self hr⟩
      let f := b.normed volume
      have c : ContDiff ℝ ∞ f := b.contDiff_normed
      have cont : Continuous (jnorm n f) :=
        (c.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm
      obtain ⟨M, hM⟩ := ((isCompact_closedBall z 1).image cont).bddAbove
      have bound : Ev (M ≤ σ.L) := (σ.L_huge M (.const M)).mono fun h => h.le
      refine bound.mono fun hm => ⟨f, fun i hi => ⟨?_, c, b.integral_normed,
        b.nonneg_normed, fun y hy =>
          (jnorm_mono hi).trans ((hM ⟨y, hy, rfl⟩).trans hm)⟩⟩
      rw [show f = b.normed volume from rfl, b.tsupport_normed_eq]
      exact Metric.closedBall_subset_closedBall (show r n ≤ r i by unfold r; gcongr))
  refine ⟨u, ?_, ?_, (h 0).mono fun x => x.2.2.1, (h 0).mono fun x => x.2.2.2.1⟩
  · intro U hU
    obtain ⟨ε, he, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    exact (h n).mono fun x => x.1.trans ((Metric.closedBall_subset_closedBall hn.le).trans hs)
  · intro y hy
    have cd : Ev (ContDiffAt ℝ ∞ u y) := (h 0).mono fun x => x.2.1.contDiffAt
    refine ⟨fun n => ⟨cd.mono fun x => x.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩, fun _ => cd⟩
    have bound : Ev (jnorm n u y ≤ σ.L) :=
      ((h n).and (hy.ev (Metric.closedBall_mem_nhds _ one_pos))).mono fun x =>
        x.1.2.2.2.2 _ x.2
    have hp : Ev (0 ≤ jnorm n u y) := .of_forall (jnorm_nonneg ..)
    ugrow [σ.L_sub, bound, hp]

private lemma squeeze_avg {k f : Sky → ℝ} {a b : ℝ} (c : HasCompactSupport k)
    (hk : ∀ y ∈ tsupport k, ContinuousAt k y ∧ ContinuousAt f y ∧ a ≤ f y ∧ f y ≤ b)
    (hp : ∀ y, 0 ≤ k y) (hm : (∫ y, k y) = 1) :
    (∫ y, k y * f y) ∈ Icc a b := by
  have ik := Fiber.int_of_support c (Subset.refl _) (fun y hy => (hk y hy).1)
  have iff' : Integrable (fun y => k y * f y) :=
    Fiber.int_of_support c tsupport_mul_subset_left fun y hy =>
      (hk y hy).1.mul (hk y hy).2.1
  have h (y) : k y * a ≤ k y * f y ∧ k y * f y ≤ k y * b := by
    by_cases hy : y ∈ tsupport k
    · exact ⟨mul_le_mul_of_nonneg_left (hk y hy).2.2.1 (hp y),
        mul_le_mul_of_nonneg_left (hk y hy).2.2.2 (hp y)⟩
    · simp [image_eq_zero_of_notMem_tsupport hy]
  simpa only [integral_mul_const, hm, one_mul, mem_Icc] using
    And.intro (integral_mono (ik.mul_const a) iff' (fun y => (h y).1))
      (integral_mono iff' (ik.mul_const b) (fun y => (h y).2))

lemma Blot.avg {σ : Laser.Scale} (h : Blot σ z k) {f : Hy (Sky → ℝ)}
    (hf : ∀ y : Hy Sky, Near (𝓝 z) y → AllJetAt .base 1 f y) :
    (∫ y, k y * f y) - f z ≺ 1 := by
  apply near_zero_iff.mp
  intro U hU
  obtain ⟨ε, he, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hall : Ev (∀ y ∈ tsupport k, ContinuousAt k y ∧ ContinuousAt f y ∧
      f z - ε ≤ f y ∧ f y ≤ f z + ε) := by
    refine h.narrow.transfer (P := fun y => ContinuousAt k y ∧ ContinuousAt f y ∧
      f z - ε ≤ f y ∧ f y ≤ f z + ε) fun y hy => ?_
    have d : ‖y - z‖ ≺ 1 := near_zero_iff.mp (by
      simpa only [dist_self, dist_eq_norm] using hy.dist (Near.const z))
    have p : PairAt .base 0 ‖y - z‖ f f y z :=
      .of_segment (fun w hw => hf w (hy.of_segment (.const z) hw) 1) (by ugrow [])
    have t : Near (𝓝 0) (f y - f z) := near_zero_iff.mpr (by ugrow [p.val, d])
    filter_upwards [(h.jets y hy).sm, (hf y hy 1).cd,
      t.ev (Metric.closedBall_mem_nhds _ he)] with i hk hf hb
    have hb' := abs_le.mp (by simpa using hb : |f y - f z| ≤ ε)
    exact ⟨hk.continuousAt, hf.continuousAt, by linarith [hb'.1], by linarith [hb'.2]⟩
  change Ev ((∫ y, k y * f y) - f z ∈ U)
  filter_upwards [hall, h.narrow.compact, h.nonneg, h.mass] with i ha hc hp hm
  obtain ⟨l, r⟩ := squeeze_avg hc ha hp hm
  apply hε
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
  constructor <;> linarith

end

/-!
## Adjoint sky density

Apply the formal adjoint of the vertical Hessian operator to a weighted
blot. This has two simultaneous uses: it is a valid macroscopic send of
the prescribed strength, and after perturbation it still computes the
weighted mixed aperture *exactly*, not just against controlled testers.
-/

namespace Fiber

/-- Density for a smooth weight c against blot k with form A. -/
def dose (A : Form) (k c : Sky → ℝ) :=
  adj A (fun y => k y * c y)

lemma support_dose (A : Form) (k c : Sky → ℝ) :
    tsupport (dose A k c) ⊆ tsupport k :=
  support_adj.trans tsupport_mul_subset_left

variable {A : Hy Form} {k c f : Hy (Sky → ℝ)} {z : Sky} {σ : Laser.Scale}

lemma narrow_dose (hk : Narrow z k) (A : Hy Form) (c : Hy (Sky → ℝ)) :
    Narrow z (dose A k c) :=
  hk.mono (.of_forall fun h => support_dose _ _ _ h)

section

variable {b : Budget} {s : Prop} {y : Hy Sky}

private lemma jat_vertical (hf : JAt s b 1 f y) (i) : JAt s b 1 (vertical i f) y :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1))

lemma jat_mul (hf : JAt s b 1 f y) (hc : JAt s b 1 c y) :
    JAt s b 1 (fun x => f x * c x) y := by
  simpa only [one_mul] using hf.mul hc

lemma jat_op (ha : ∀ i, JAt s b 1 (A i) y) (hf : JAt s b 1 f y) :
    JAt s b 1 (op A f) y :=
  JAt.sum (t := Finset.univ) (f := fun i x => A i x * vh i.1 i.2 f x)
    (fun i _ => jat_mul (ha i) (jat_vertical (jat_vertical hf _) _))

private lemma jat_adj (ha : ∀ i, JAt s b 1 (A i) y) (hf : JAt s b 1 f y) :
    JAt s b 1 (adj A f) y :=
  JAt.sum (t := Finset.univ) (f := fun i : Idx => vh i.2 i.1 (fun x => f x * A i x))
    (fun i _ => jat_vertical (jat_vertical (jat_mul hf (ha i)) _) _)
end

lemma narrow_tame {b : Budget} (h : Narrow z k)
    (hk : ∀ y : Hy Sky, Near (𝓝 z) y → SmoothJetAt b 1 k y) :
    Tame b k := by
  have jets (y : Hy Sky) : SmoothJetAt b 1 k y :=
    (em _).elim (hk y) (fun hn => JAt.zero.congr (h.off hn))
  have all : Ev (∀ y, ContDiffAt ℝ ∞ k y) := ev_forall.mpr fun y => (jets y).sm
  exact ⟨all.mono contDiff_iff_contDiffAt.mpr, fun y => (jets y).jet⟩

lemma dose_pair (hk : Blot σ z k)
    (h : ∀ y : Hy Sky, Near (𝓝 z) y →
      Ev ((∀ i, ContDiffAt ℝ 2 (A i) y) ∧ ContDiffAt ℝ 2 c y ∧ ContDiffAt ℝ 2 f y)) :
    Ev ((∫ y, dose A k c y * f y) =
      ∫ y, k y * (c y * op A f y)) := by
  let P : Hy (Sky → Prop) := fun y => ContDiffAt ℝ 2 k y ∧
    (∀ i, ContDiffAt ℝ 2 (A i) y) ∧ ContDiffAt ℝ 2 c y ∧ ContDiffAt ℝ 2 f y
  have hr := hk.narrow.transfer (P := P) fun y hy => ((hk.jets y hy).jet 2).cd.and (h y hy)
  filter_upwards [hr, hk.narrow.compact] with _ H K
  simp_rw [← mul_assoc]
  exact pair K tsupport_mul_subset_left
    (fun y hy => (H y hy).1.mul (H y hy).2.2.1)
    (fun y hy => (H y hy).2.1) (fun y hy => (H y hy).2.2.2)

lemma ink {g : Met} {j : Fan} {a : Node} (h : j.Fits a g) (hk : Blot σ (a.spot g 0) k)
    {p : Hy ℝ} (hc : ∀ y : Hy Sky, Near (𝓝 (a.spot g 0)) y → SmoothJetAt .base 1 c y)
    (he : Ev (c (a.spot g 0) = p)) :
    Ink σ g a p (dose (j.form g) k c) := by
  let z := a.spot g 0
  let A := j.form g
  have ha (y : Hy Sky) (hy : Near (𝓝 z) y) (i) : SmoothJetAt .base 1 (A i) y :=
    JAt.of_near (h.smooth.mono fun _ H => H i) hy
  have hn := narrow_dose hk.narrow (A := A) (c := c)
  refine ⟨narrow_tame hn (fun y hy => ?_), hn, fun f hf => ?_⟩
  · exact jat_adj (fun i => (ha y hy i).mono_budget (Budget.base_le _))
      (jat_mul (hk.jets y hy) ((hc y hy).mono_budget (Budget.base_le _)))
  · have avg := hk.avg (f := fun y => c y * op A f y) (fun y hy =>
      (jat_mul (hc y hy).jet.jAt (jat_op (fun i => (ha y hy i).jet.jAt) (hf y hy).jAt)).jet)
    refine near_zero_iff.mp ((near_zero_iff.mpr avg).congr ?_)
    have dp := dose_pair (A := A) (c := c) (f := f) hk (fun y hy => by
      have ha' : Ev (∀ i, ContDiffAt ℝ 2 (A i) y) :=
        eventually_all.mpr fun i => ((ha y hy i).jet 2).cd
      exact ha'.and (((hc y hy).jet 2).cd.and (hf y hy 2).cd))
    filter_upwards [dp, he, (hf z (.const z) 2).cd] with _ d e hf
    rw [h.test hf, e]
    exact congrArg (· - p * op A f z) d.symm

lemma packet {σ : Laser.Scale} {g : Met} {q} {a : Node} {T : ℝ} {c : Hy ℝ}
    (ha : a.Good g) (hc : c ≲ 1) : ∃ F, RawPacket σ g q a T c F := by
  obtain ⟨j, hj⟩ := Fan.fits ha
  obtain ⟨k, hk⟩ := blot σ (a.spot g 0)
  have I := ink (c := fun _ => c) (p := c) hj hk
    (fun _ _ => JAt.const (by ugrow [hc])) (.of_forall rfl)
  exact ⟨Pigment.send g q T (dose (j.form g) k (fun _ => c)),
    dose (j.form g) k (fun _ => c), I, .of_forall rfl⟩

end Fiber

namespace Fiber

open Tri

variable {A : Triple Form} {f c : Triple (Sky → ℝ)} {k : Hy (Sky → ℝ)}
  {n : ℕ} {σ : Laser.Scale} {δ : Hy ℝ} {z : Sky} {y : Hy Sky}

private lemma at_vertical (hf : At σ δ (n + 1) f y) (i) :
    At σ δ n (fun h => vertical i (f h)) y :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1))

lemma at_op (ha : ∀ i, At σ δ n (fun h => A h i) y) (hf : At σ δ (n + 2) f y) :
    At σ δ n (fun h => op (A h) (f h)) y :=
  At.sum (s := Finset.univ)
    (p := fun h => fun i x => A h i x * vh i.1 i.2 (f h) x)
    (fun i _ => (ha i).mul (at_vertical (at_vertical hf _) _))

private lemma at_adj (ha : ∀ i, At σ δ (n + 2) (fun h => A h i) y)
    (hf : At σ δ (n + 2) f y) :
    At σ δ n (fun h => adj (A h) (f h)) y :=
  At.sum (s := Finset.univ)
    (p := fun h => fun i : Idx => vh i.2 i.1 (fun x => f h x * A h i x))
    (fun i _ => at_vertical (at_vertical (hf.mul (ha i)) _) _)

lemma halo_dose (hk : Blot σ z k)
    (ha : ∀ i, Halo σ δ (n + 2) (fun h => A h i) z)
    (hc : Halo σ δ (n + 2) c z) :
    Halo σ δ n (fun h => dose (A h) k (c h)) z := fun y hy =>
  at_adj (fun i => ha i y hy) ((At.same (hk.jets y hy)).mul (hc y hy))

end Fiber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
