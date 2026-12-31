module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth dependence for the constraint patch solver

This is the correction mechanism used as in VI §21 (supported constraint
correction). As in the manuscript, we work in constraint variables with
constant-principal-part operator. Here we only need smooth inputs with
smallness at a fixed finite order, and we need to vary them through jointly
smooth finite-dimensional families. We also allow residual columns.

The existing `ADS.Patch` solver formalizes much of what's needed and more:
solving with columns, smooth in space, and with estimates. Here we add the
dependence on smooth parameters, for the very same solver. (In that solver
we make explicit a property of its contraction and leave room in a radius.)

On the auxiliary torus:

* Given jointly smooth input families, lift the fixed point step (with
  cutoff) between actual Banach spaces (`Sob`), with smooth dependence. It
  gains one derivative thanks to gains in the parametrix.
* At Sobolev order six, the step is also a contraction on a whole ball,
  not just after imposing support. Thus our fixed point, which lies interior
  to that ball, depends smoothly on parameters by the Banach IFT.
* It therefore depends smoothly at every higher order too (bootstrap),
  giving joint smoothness.

We finish as in the existing solver, transporting to Euclidean patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching

section

open SmoothBranching.ADS.Patch SmoothBranching.Constraint Set Function
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM SmoothBranching.FastInstances.Elementwise

public structure SmoothSolves (Λ₀ : ℝ) (w : Data) (D U : Set (V 3))
    (S : Submodule ℝ Source) (δ : ℝ) (corr : Map) : Prop extends Solves Λ₀ w D U S δ corr where
  joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (ht : IsOpen T) {Λ : E → ℝ} {v : E → Data} {f : E → Source}
    (h : ∀ t ∈ T, Small Λ₀ w D U δ (Λ t) (v t) (f t))
    (hl : ContDiffOn ℝ ∞ Λ T)
    (hv : ContDiffOn ℝ ∞ (uncurry v) (T ×ˢ U))
    (hf : ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun t => corr (Λ t) (v t) (f t)) (T ×ˢ univ)

end

namespace SmoothPatch

open SmoothBranching.PDE Filter Function Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

/-!
## Banach model of the periodic norms for the patch argument

`HBall` is enough for the existing quantitative constraint solver;
here we bundle its spaces so that we can use the implicit function theorem
to prove *smooth* dependence.
Key bridges:

* `Sob.post`: for order ≥4 and finite-dimensional values,
  pointwise composition lifts to smooth maps between the Banach spaces.
* A jointly smooth periodic family (finite-dimensional parameters in
  an open set) is smooth into each such space.
* Conversely smoothness into arbitrarily high spaces gives joint smoothness.

The same principle helps with all three proofs. Establish higher regularity
by checking candidate derivatives through separating families of continuous
linear maps (FTC); only the induction starts need quantitative estimates.

Spaces and derivatives are real.
-/

section Sobolev

local notation "X" => Fin 3 → ℝ

section Weak

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Weak derivatives plus a strongly `C^n` candidate derivative give strong `C^{n+1}`. -/
lemma weak_step {T : Set E} (ht : IsOpen T) {n : ℕ} {f : E → F}
    {D : E → E →L[ℝ] F} (cd : ContDiffOn ℝ n D T)
    {ι : Type} (L : ι → F →L[ℝ] G) (ext : ∀ y z, (∀ i, L i y = L i z) → y = z)
    (h : ∀ i x, x ∈ T → HasFDerivAt (L i ∘ f) ((L i).comp (D x)) x) :
    ContDiffOn ℝ (n+1 : ℕ) f T := by
  suffices d : ∀ x ∈ T, HasFDerivAt f (D x) x by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ht]
    exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt, by simp,
      cd.congr fun x hx => (d x hx).fderiv⟩
  intro x hx
  have c := cd.continuousOn
  have nb := ht.mem_nhds hx
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε he => ?_)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem nb
    ((c.continuousAt nb) (Metric.closedBall_mem_nhds _ he)))
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with v hv
  let p := fun t : ℝ => x + t • v
  have d (t) : HasDerivAt p v t :=
    HasDerivAt.const_add x ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt (x := t))
  have a (t) (ht' : t ∈ uIcc (0:ℝ) 1) : p t ∈ Metric.ball x r := by
    rw [uIcc_of_le zero_le_one] at ht'
    rw [Metric.mem_ball, dist_eq_norm, show p t - x = _ from add_sub_cancel_left x _,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt (mem_ball_zero_iff.mp hv)
  have m t ht := (hr' (a t ht)).1
  have lc : ContinuousOn (fun t => D (p t) v) (uIcc 0 1) :=
    (c.comp (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t => m t)).clm_apply
      continuousOn_const
  have eq : (∫ t in (0:ℝ)..1, D (p t) v) = f (p 1) - f (p 0) := by
    refine ext _ _ fun i => ?_
    rw [← (L i).intervalIntegral_comp_comm lc.intervalIntegrable, map_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (h i _ (m t ht)).comp_hasDerivAt t (d t))
      (((L i).continuous.comp_continuousOn lc).intervalIntegrable)
  have b t (ht : t ∈ uIoc (0:ℝ) 1) : ‖D (p t) v - D x v‖ ≤ ε * ‖v‖ :=
    (D (p t) - D x).le_of_opNorm_le (by
      rw [← dist_eq_norm]
      exact (hr' (a t (uIoc_subset_uIcc ht))).2) v
  have g := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [intervalIntegral.integral_sub lc.intervalIntegrable intervalIntegrable_const, eq] at g
  simpa [p] using g

end Weak

/-! ### The spaces -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m n : ℕ}

/-- The space of functions in `HBall` for some radius, with its induced norm.
Complete when `3 ≤ m` (and values finite-dimensional, the case we need). -/
structure Sob (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : X → E
  mem : ∃ r, HBall m val r

namespace Sob

theorem ext {f g : Sob m E} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

def gauge (f : Sob m E) := sInf {r | HBall m f.val r}

lemma gauge_spec (f : Sob m E) : HBall m f.val f.gauge := by
  apply HBall.of_forall_gt
  intro r hr
  obtain ⟨a, ha, lt⟩ := exists_lt_of_csInf_lt (s := {r | HBall m f.val r}) f.mem hr
  exact HBall.mono ha lt.le

lemma gauge_le {f : Sob m E} {r} (h : HBall m f.val r) : f.gauge ≤ r :=
  csInf_le ⟨0, fun _ hx => HBall.nonneg hx⟩ h

section Algebra
local instance : Zero (Sob m E) := ⟨⟨0, 0, .zero⟩⟩
local instance : Add (Sob m E) :=
  ⟨fun f g => ⟨f.val + g.val, _, f.gauge_spec.add g.gauge_spec⟩⟩
local instance : Sub (Sob m E) :=
  ⟨fun f g => ⟨f.val - g.val, _, f.gauge_spec.sub g.gauge_spec⟩⟩
local instance : Neg (Sob m E) :=
  ⟨fun f => ⟨-f.val, _, f.gauge_spec.neg⟩⟩
local instance : SMul ℝ (Sob m E) :=
  ⟨fun r f => ⟨r • f.val, _, f.gauge_spec.smul r⟩⟩
local instance : SMul ℕ (Sob m E) := ⟨fun n f => (n : ℝ) • f⟩
local instance : SMul ℤ (Sob m E) := ⟨fun z f => (z : ℝ) • f⟩

local instance : AddCommGroup (Sob m E) :=
  Injective.addCommGroup val (fun _ _ => ext) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun f n => Nat.cast_smul_eq_nsmul ℝ n f.val)
    (fun f z => Int.cast_smul_eq_zsmul ℝ z f.val)

def sobNorm : AddGroupNorm (Sob m E) where
  toFun := gauge
  map_zero' := le_antisymm (gauge_le HBall.zero) (gauge_spec 0).nonneg
  add_le' f g := gauge_le (f.gauge_spec.add g.gauge_spec)
  neg' f := by
    have h (g : Sob m E) : gauge (-g) ≤ g.gauge := gauge_le g.gauge_spec.neg
    exact le_antisymm (h f) (by simpa using h (-f))
  eq_zero_of_map_eq_zero' f h := ext (f.gauge_spec.mono h.le).eq_zero

instance : NormedAddCommGroup (Sob m E) :=
  sobNorm.toNormedAddCommGroup

instance : NormedSpace ℝ (Sob m E) where
  toModule := Injective.module ℝ ⟨⟨val,rfl⟩,fun _ _ => rfl⟩ (fun _ _ => ext) (fun _ _ => rfl)
  norm_smul_le r f := gauge_le (f.gauge_spec.smul r)

end Algebra

theorem ball (f : Sob m E) : HBall m f.val ‖f‖ := f.gauge_spec

theorem norm_le {f : Sob m E} {r} (h : HBall m f.val r) : ‖f‖ ≤ r := gauge_le h

/-- Lift a bounded additive operator into Sobolev space. -/
def lift (f : E → X → F) (sub : ∀ x y, f (x-y) = f x - f y)
    (bound : ∃ C, ∀ x, HBall m (f x) (C * ‖x‖)) : E →L[ℝ] Sob m F :=
  let g : E →+ Sob m F := AddMonoidHom.ofMapSub
    (fun x => ⟨f x, _, bound.choose_spec x⟩) (fun x y => ext (sub x y))
  g.toRealLinearMap
    (AddMonoidHomClass.lipschitz_of_bound g _ (fun x => norm_le (bound.choose_spec x))).continuous

def pair : Sob m E × Sob m F →L[ℝ] Sob m (E × F) :=
  lift (fun p x => (p.1.val x, p.2.val x)) (fun _ _ => rfl)
    ⟨1, fun p => by
      rw [one_mul]
      exact (p.1.ball.mono (norm_fst_le p)).prodMk_same (p.2.ball.mono (norm_snd_le p))⟩

def const : E →L[ℝ] Sob m E :=
  lift (fun v _ => v) (fun _ _ => rfl)
    ⟨1, fun _ => by rw [one_mul]; exact HBall.const ..⟩

def incl (h : m ≤ n) : Sob n E →L[ℝ] Sob m E :=
  lift val (fun _ _ => rfl) ⟨1, fun f => by rw [one_mul]; exact f.ball.lower h⟩

def eval (hm : 2 ≤ m) (x : X) : Sob m E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    embConst (fun f => f.ball.norm_le hm x)

theorem eval_separates (hm : 2 ≤ m) (f g : Sob m E)
    (h : ∀ x, eval hm x f = eval hm x g) : f = g :=
  ext (funext h)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem complete (hm : 3 ≤ m) : CompleteSpace (Sob m E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have c (x : X) : CauchySeq (eval (m := m) (by omega) x ∘ u) := by
    rw [CauchySeq, ← map_map]
    exact hu.map (eval _ x).uniformContinuous
  choose f hf using fun x => cauchySeq_tendsto_of_complete (c x)
  have t : Tendsto (fun i => (u i).val) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  have low (ε) (he : 0 < ε) : ∀ᶠ i in atTop, HBall m (f - (u i).val) ε := by
    obtain ⟨N, h⟩ := Metric.cauchySeq_iff.mp hu ε he
    filter_upwards [eventually_ge_atTop N] with i hi
    refine HBall.of_tendsto hm ?_ (t.sub_const (u i).val)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (u j - u i).ball.mono (by rw [← dist_eq_norm]; exact (h j hj i hi).le)
  have mem : ∃ r, HBall m f r := by
    obtain ⟨i, hi⟩ := (low 1 zero_lt_one).exists
    rw [← sub_add_cancel f (u i).val]
    exact ⟨_, hi.add (u i).ball⟩
  refine ⟨⟨f, mem⟩, Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he => ?_⟩
  filter_upwards [low ε he] with i hi
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact norm_le hi

/-! ### Smoothness of evaluation as a function of the evaluation point -/

lemma diff (hm : 3 ≤ m) (f : Sob m E) : Differentiable ℝ f.val :=
  (f.ball.contDiff_one hm).differentiable one_ne_zero

lemma eval_continuous (hm : 3 ≤ m) :
    Continuous (eval (E := E) (m := m) (by omega)) := by
  have hc : 0 ≤ embConst * 3 := mul_nonneg embConst_pos.le (by norm_num)
  refine LipschitzWith.continuous (K := ⟨_, hc⟩) (lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) fun f => ?_
  have e : embConst * 3 * ‖x-y‖ * ‖f‖ = embConst * (3 * ‖f‖) * ‖x-y‖ := by ring
  exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => f.diff hm z)
    (fun z _ => (f.ball.fderiv hm (show 2+1 ≤ m from hm)).norm_le le_rfl z)
    (mem_univ y) (mem_univ x)).trans_eq e.symm

def derivL (hm : 3 ≤ m) (hn : n+1 ≤ m) : Sob m E →L[ℝ] Sob n (X →L[ℝ] E) :=
  lift (fun f => fderiv ℝ f.val)
    (fun f g => funext fun x => fderiv_sub (f.diff hm x) (g.diff hm x))
    ⟨3, fun f => f.ball.fderiv hm hn⟩

lemma eval_smooth (hm : n+3 ≤ m) :
    ContDiff ℝ n (eval (E := E) (m := m) (by omega)) := by
  induction n generalizing E m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact eval_continuous hm
  | succ n ih =>
    have h3 : 3 ≤ m := by omega
    let L := derivL (E := E) (n := n+3) h3 (by omega)
    let fl : (Sob m E →L[ℝ] X →L[ℝ] E) ≃ₗᵢ[ℝ] (X →L[ℝ] Sob m E →L[ℝ] E) :=
      ContinuousLinearMap.flipₗᵢ ℝ _ _ _
    have c := (LinearIsometryEquiv.contDiff (F := X →L[ℝ] Sob m E →L[ℝ] E) fl).comp
      ((ih (m := n+3) le_rfl).clm_comp (contDiff_const (c := L)))
    rw [← contDiffOn_univ]
    refine weak_step isOpen_univ c.contDiffOn (ContinuousLinearMap.apply ℝ E)
      (fun _ _ h => ContinuousLinearMap.ext h) (fun f x _ => ?_)
    exact (f.diff h3 x).hasFDerivAt

/-! ### Pointwise operations -/

/-- Multiplication by fields of linear maps. -/
def mult (hm : 4 ≤ m) : Sob m (E →L[ℝ] F) →L[ℝ] Sob m E →L[ℝ] Sob m F :=
  have h := mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) (le_refl m) le_rfl (by omega)
  let g (p : Sob m (E →L[ℝ] F) × Sob m E) : Sob m F :=
    ⟨fun x => p.1.val x (p.2.val x), _, h.choose_spec.2 p.1.ball p.2.ball⟩
  have b : IsBoundedBilinearMap ℝ g :=
    ⟨fun _ _ _ => ext rfl, fun _ _ _ => ext rfl,
      fun f a d => ext (funext fun x => map_add (f.val x) (a.val x) (d.val x)),
      fun r f a => ext (funext fun x => map_smul (f.val x) r (a.val x)),
      _, h.choose_spec.1, fun f a => norm_le (h.choose_spec.2 f.ball a.ball)⟩
  b.toContinuousLinearMap

variable {φ : E → F}

/-- Lift of a globally smooth nonlinearity. -/
def post (hm : 4 ≤ m) (h : ContDiff ℝ ∞ φ) (f : Sob m E) : Sob m F :=
  ⟨φ ∘ f.val, by
    obtain ⟨_, -, b⟩ := comp_compact_estimate hm
      (isCompact_closedBall (0:E) (embConst * ‖f‖))
      (fun _ _ => (contDiff_infty.mp h _).contDiffAt) ‖f‖
    exact ⟨_, b f.ball (fun x => mem_closedBall_zero_iff.mpr (f.ball.norm_le (by omega) x))⟩⟩

lemma post_continuous (hm : 4 ≤ m) (h : ContDiff ℝ ∞ φ) : Continuous (post hm h) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  let r := 1 + ‖f‖
  obtain ⟨C, -, b⟩ := comp_lip_estimate hm (isCompact_closedBall (0:E) (embConst * r))
    (fun _ _ => (h.of_le (by rw [← Nat.cast_succ]; exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    r
  refine continuousAt_of_locally_lipschitz zero_lt_one C fun g hg => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hf := f.ball.mono (le_add_of_nonneg_left zero_le_one : ‖f‖ ≤ r)
  have hg := g.ball.mono (show ‖g‖ ≤ r by
    rw [← dist_zero_right]
    exact (dist_triangle g f 0).trans (by rw [dist_zero_right]; exact add_le_add_left hg.le _))
  exact norm_le (b hg hf
    (fun x => mem_closedBall_zero_iff.mpr (hg.norm_le (by omega) x))
    (fun x => mem_closedBall_zero_iff.mpr (hf.norm_le (by omega) x)) (g-f).ball)

theorem post_smooth (hm : 4 ≤ m) (h : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (post hm h) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact post_continuous hm h
  | succ n ih =>
    have : CompleteSpace (Sob m F) := complete (by omega)
    have cd := (mult hm).contDiff.comp (ih (h.fderiv_right (by simp)))
    rw [← contDiffOn_univ]
    refine weak_step isOpen_univ cd.contDiffOn (eval (by omega)) (eval_separates _) ?_
    intro x f _
    exact (h.differentiable (by simp) _).hasFDerivAt.comp f (eval (by omega) x).hasFDerivAt

/-! ### Joint smoothness -/

variable {T : Set E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma rep (m : ℕ) {f : E → X → F} (hp : ∀ t ∈ T, IsPeriodic (f t))
    (cd : ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ univ)) :
    ∃ g : E → Sob m F, ContDiffOn ℝ ∞ (uncurry (val ∘ g)) (T ×ˢ univ) ∧
      ∀ t ∈ T, (g t).val = f t := by
  have a (t) (ht : t ∈ T) : ∃ z : Sob m F, z.val = f t := by
    refine ⟨⟨_, (hp t ht).exists_hBall ?_⟩, rfl⟩
    rw [← contDiffOn_univ]
    exact (contDiffOn_infty.mp cd _).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)
  choose! g hg using a
  exact ⟨g, cd.congr (fun p h => congrFun (hg _ h.1) _), hg⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma joint_continuous {g : E → Sob m F} (ht : IsOpen T)
    (cd : ContDiffOn ℝ ∞ (uncurry (val ∘ g)) (T ×ˢ univ)) : ContinuousOn g T := by
  intro t hm
  have c : TendsCOn ∞ (𝓝 t) (val ∘ g) (g t).val univ :=
    fun _ hx => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post
      (cd.contDiffAt ((ht.prod isOpen_univ).mem_nhds ⟨hm,hx⟩))
  have s := c.shrinks_hBall_sub (m := m) (WithTop.coe_le_coe.mpr le_top)
    (.of_forall fun t => (g t).ball.periodic)
  refine ContinuousAt.continuousWithinAt
    (Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he => ?_)
  filter_upwards [s ε he] with t' h
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_le h

lemma smooth_of_joint {g : E → Sob m F} (hm : 4 ≤ m) (ht : IsOpen T)
    (cd : ContDiffOn ℝ ∞ (uncurry (val ∘ g)) (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ g T := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact joint_continuous ht cd
  | succ n ih =>
    have : CompleteSpace (Sob m F) := complete (by omega)
    let f (x) (t) := (g t).val x
    have c {t} (h : t ∈ T) (x) : ContDiffAt ℝ ∞ (uncurry (val ∘ g)) (t,x) :=
      cd.contDiffAt ((ht.prod isOpen_univ).mem_nhds ⟨h, trivial⟩)
    let d (t) (x) := fderiv ℝ (f x) t
    have per t : IsPeriodic (d t) := by
      intro x z
      unfold d
      exact congrArg (fun p => fderiv ℝ p t) (funext fun t => (g t).ball.periodic x z)
    have dc : ContDiffOn ℝ ∞ (uncurry d) (T ×ˢ univ) :=
      fun z hz => (ContDiffAt.fderiv (f := fun p => f p.2)
        ((c hz.1 z.2).comp (z,z.1) (f := fun w => (w.2,w.1.2))
          (contDiffAt_snd.prodMk (contDiffAt_fst.snd)))
        contDiffAt_fst (by simp)).contDiffWithinAt
    obtain ⟨q, dq, eq⟩ := rep m (fun t _ => per t) dc
    have step := ((mult hm).contDiff.comp_contDiffOn (ih dq)).clm_comp
      (contDiffOn_const (c := Sob.const))
    refine weak_step ht step (eval (by omega)) (eval_separates _) ?_
    intro x t h
    have a : ContDiffAt ℝ ∞ (f x) t := (c h x).comp t (f := fun t => (t,x))
      (contDiffAt_id.prodMk contDiffAt_const)
    refine (a.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun p => (p x : E →L[ℝ] F) v) (eq t h).symm

/-- A family has a smooth representative map into the Sobolev space. -/
def Family (m : ℕ) (T : Set E) (f : E → X → F) : Prop :=
  ∃ g : E → Sob m F, ContDiffOn ℝ ∞ g T ∧ ∀ t ∈ T, (g t).val = f t

theorem family_of_joint (hm : 4 ≤ m) (ht : IsOpen T)
    {f : E → X → F} (hp : ∀ t ∈ T, IsPeriodic (f t))
    (cd : ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ univ)) : Family m T f := by
  obtain ⟨g, h, e⟩ := rep m hp cd
  exact ⟨g, smooth_of_joint hm ht h, e⟩

omit [FiniteDimensional ℝ E] in
theorem joint_of_family {f : E → X → F}
    (h : ∀ n : ℕ, ∃ m, n+3 ≤ m ∧ Family m T f) :
    ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  obtain ⟨m, hm, g, hg, e⟩ := h n
  have c : ContDiffOn ℝ n (g ∘ Prod.fst) (T ×ˢ (univ : Set (X))) :=
    (contDiffOn_infty.mp hg n).comp contDiffOn_fst (fun _ hx => hx.1)
  exact (((eval_smooth hm).comp contDiff_snd).contDiffOn.clm_apply c).congr
    (fun _ hx => congrFun (e _ hx.1).symm _)

end Sob

end Sobolev

/-! ## The implicit function step -/

section Inverse

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth dependence of a fixed point under a radial contraction bound. -/
lemma joint_fixed [CompleteSpace E] [CompleteSpace F]
    {T : Set E} (ht : IsOpen T) {f : E × F → F}
    (hf : ContDiffOn ℝ ∞ f (T ×ˢ univ)) {u : E → F}
    {r : ℝ} (mem : ∀ t ∈ T, ‖u t‖ < r)
    (h : ∀ t ∈ T, ∀ y : F, ‖y‖ < r → ‖f (t,y) - u t‖ ≤ ‖y - u t‖ / 2) :
    ContDiffOn ℝ ∞ u T := by
  intro t ht'
  have fx : f (t,u t) = u t := by simpa [sub_eq_zero] using h t ht' (u t) (mem t ht')
  have cd := hf.contDiffAt ((ht.prod isOpen_univ).mem_nhds (x := (t,u t)) ⟨ht',trivial⟩)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have d := (cd.differentiableAt hn).hasFDerivAt
  have du := d.comp (u t) ((hasFDerivAt_const t (u t)).prodMk (hasFDerivAt_id _))
  have lit : ‖fderiv ℝ f (t,u t) ∘L .inr ℝ E F‖ < 1 := by
    refine (du.le_of_lip' (by norm_num : (0:ℝ) ≤ 1/2) ?_).trans_lt (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (mem t ht'))] with y hy
    change ‖f (t,y) - f (t,u t)‖ ≤ _
    rw [fx, one_div, inv_mul_eq_div]
    exact h t ht' y hy
  let g := Prod.snd - f
  have iv : (fderiv ℝ g (t,u t) ∘L .inr ℝ E F).IsInvertible := by
    rw [(hasFDerivAt_snd.sub d).fderiv]
    exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub _ lit), rfl⟩
  have cg : ContDiffAt ℝ ∞ g (t,u t) := contDiffAt_snd.sub cd
  have cs := cg.contDiffAt_implicitFunction hn iv
  have ten := cs.continuousAt.tendsto
  rw [cg.implicitFunction_apply_self] at ten
  refine (cs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ht.mem_nhds ht', cg.eventually_apply_implicitFunction hn iv,
    ten.norm.eventually (gt_mem_nhds (mem t ht'))] with x hx eq lt
  set y := cg.implicitFunction hn iv x
  have fy : y = f (x,y) := sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr fx.symm))
  have e := h x hx y lt
  rw [← fy] at e
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [e]))).symm

end Inverse

open SmoothBranching.ADS.Patch SmoothBranching.Constraint SmoothBranching.ADS.Patch.Tor
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

local notation "X" => V 3
local notation "MM" => Mat 3 3 × Mat 3 3
local notation "VS" => ℝ × X
local notation "J" => ℝ × Change.Jet

variable {w : Pair} {Λ₀ : ℝ} {D : Set X} {S : Submodule ℝ Source} {m : ℕ}

/-! ## Sobolev model of the fixed point step

In the torus solver, the unknown residual `u` is solved from

`u = f + (B u - (N Λ (encode v + P u) - N Λ (encode v)))`,

with `v` raw input, `P` parametrix, `B` remainder and `N` the lower-order operator.
(cf. `Tor.Solver.step`.) Given smooth input families we can lift the step to a
smooth map between Sobolev spaces, gaining one derivative.
-/

abbrev Resid (m : ℕ) := Sob m (VS)

variable (s : Tor.Solver Λ₀ w D S)

def errL (hm : 6 ≤ m) : Resid m →L[ℝ] Resid (m+1) :=
  Sob.lift (fun f => s.B f.val)
    (fun f g => s.param.B_sub (f.ball.lower hm) (g.ball.lower hm))
    (by
      obtain ⟨C, -, h⟩ := s.param.B_bound (m+1) (by omega)
      exact ⟨C, fun f => h (f.ball.lower hm)⟩)

def shift (z : Sob (m+2) (MM) × Resid m) : Pair :=
  z.1.val + s.P z.2.val

lemma shift_bound (hm : 6 ≤ m) :
    ∃ C, ∀ z, PairBall (m+1) (shift s (m := m) z) (C * ‖z‖) := by
  obtain ⟨C, -, h⟩ := s.param.P_bound m hm
  refine ⟨1+C, fun z => ?_⟩
  rw [add_mul, one_mul]
  exact (PairBall.of_both (z.1.ball.mono (norm_fst_le z))).add
    (h (z.2.ball.mono (norm_snd_le z)))

-- Jet bounds as in Constraint.ChangeImpl. The metric component of
-- shift is one order better, precisely paying for the derivative.

def jetL (hm : 6 ≤ m) :
    Sob (m+2) (MM) × Resid m →L[ℝ] Sob (m+1) Change.Jet :=
  Sob.lift (fun z => Change.jet (shift s z))
    (by
      obtain ⟨_, h⟩ := shift_bound s hm
      have d z := ((h z).1.contDiff_one (by omega)).differentiable one_ne_zero
      intro z y
      rw [show shift s (z-y) = shift s z - shift s y by
        rw [shift, shift, shift, add_sub_add_comm,
          ← s.param.P_sub (z.2.ball.lower hm) (y.2.ball.lower hm)]
        rfl]
      exact funext fun x => Prod.ext rfl (funext fun _ => pd_sub (d z x) (d y x)))
    (by
      obtain ⟨C, h⟩ := shift_bound s hm
      exact ⟨C, fun z => (h z).both.prodMk_same
        (HBall.pi fun i => (h z).1.pd (by omega) le_rfl i)⟩)

-- Cutoff for the lower-order term function.

lemma cutoff [Change.API] :
    ∃ l, ContDiff ℝ ∞ l ∧ ∀ z : J, z.2.1 ∈ s.enc.K → l z = Change.lower z.1 z.2 := by
  have hp : Continuous (fun z : J => z.2.1) := continuous_snd.fst
  obtain ⟨l, h⟩ := exists_smooth_extension ((fun z : J => z.2.1) ⁻¹' s.enc.K) (uncurry Change.lower)
  rw [(s.enc.compact.isClosed.preimage hp).closure_eq] at h
  have ok x := h x (fun hx =>
    (hp.fst.matrix_det.continuousAt.eventually (lt_mem_nhds (s.enc.pos _ hx))).mono lower_joint)
  exact ⟨l, contDiff_iff_contDiffAt.mpr (fun x => (ok x).1), fun x hx => ((ok x).2 hx).self_of_nhds⟩

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Inputs (T : Set E) (i : E → Request) : Prop where
  op : IsOpen T
  good : ∀ t ∈ T, Input Λ₀ w D s.δ (i t)
  cosmo : ContDiffOn ℝ ∞ (fun t => (i t).Λ) T
  pair : ContDiffOn ℝ ∞ (uncurry fun t => (i t).v) (T ×ˢ univ)
  src : ContDiffOn ℝ ∞ (uncurry fun t => (i t).f) (T ×ˢ univ)

variable {s} [FiniteDimensional ℝ E] {T : Set E} {i : E → Request} [Change.API]

lemma encoded (h : Inputs s T i) (hm : 4 ≤ m) :
    Sob.Family m T (fun t => encode (i t).v) :=
  Sob.family_of_joint hm h.op (fun t ht => (h.good t ht).datum.encode'.periodic)
    (fun z hz => ContDiffAt.comp_contDiffWithinAt (f := uncurry fun t => (i t).v) z
      (Change.API.enc (s.raw.pos _ (s.before (h.good z.1 hz.1) z.2))) (h.pair z hz))

/-- Lift of the step, gaining a derivative and agreeing on the safety set. -/
lemma model (h : Inputs s T i) (hm : 6 ≤ m) :
    ∃ f : E × Resid m → Resid (m+1), ContDiffOn ℝ ∞ f (T ×ˢ univ) ∧
      ∀ t ∈ T, ∀ y : Resid m, HBall 6 y.val (3*s.δ) → (f (t,y)).val = s.step (i t) y.val := by
  have hi : 4 ≤ m+1 := by omega
  obtain ⟨r, cr, er⟩ := Sob.family_of_joint hi h.op (fun t ht => (h.good t ht).low.periodic) h.src
  obtain ⟨v, cv, ev⟩ := encoded h (m := m+2) (by omega)
  obtain ⟨l, cl, el⟩ := cutoff s
  -- Lift N via cutoff.
  let n (p : E × Resid m) := Sob.post hi cl (Sob.pair (Sob.const (i p.1).Λ, jetL s hm (v p.1, p.2)))
  have hfst : MapsTo Prod.fst (T ×ˢ (univ : Set (Resid m))) T := fun _ hp => hp.1
  have cn : ContDiffOn ℝ ∞ n (T ×ˢ univ) :=
    (Sob.post_smooth hi cl).comp_contDiffOn (Sob.pair.contDiff.comp_contDiffOn <|
      (Sob.const.contDiff.comp_contDiffOn (h.cosmo.comp contDiffOn_fst hfst)).prodMk
      ((jetL s hm).contDiff.comp_contDiffOn <| (cv.comp contDiffOn_fst hfst).prodMk contDiffOn_snd))
  refine ⟨_, (cr.comp contDiffOn_fst hfst).add
    (((errL s hm).contDiff.comp contDiff_snd).contDiffOn.sub
      (cn.sub (cn.comp (contDiffOn_fst.prodMk (contDiffOn_const (c := 0)))
        (fun _ hp => ⟨hp.1, trivial⟩)))), ?_⟩
  intro t ht y hy
  have en (z : Resid m) (hz : HBall 6 z.val (3*s.δ)) :
      (n (t,z)).val = N (i t).Λ (encode (i t).v + s.P z.val) := by
    funext x
    change l ((i t).Λ, Change.jet ((v t).val + s.P z.val) x) = _
    rw [ev t ht]
    exact el _ ((s.afterWide (h.good t ht) hz).2 x)
  change (r t).val + (s.B y.val - ((n (t,y)).val - (n (t,0)).val)) = _
  rw [er t ht, en y hy, en 0 (HBall.zero_of_nonneg hy.nonneg),
    show (0 : Resid m).val = 0 from rfl, s.P_zero, add_zero]
  rfl

/-! ## Smooth dependence on the torus -/

lemma bootstrap (h : Inputs s T i) (hm : 6 ≤ m) : Sob.Family m T (s.u ∘ i) := by
  have ball t ht := s.u_low (h.good t ht) (h.good t ht).low
  induction m, hm using Nat.le_induction with
  | base =>
    have : CompleteSpace (Resid 6) := Sob.complete (by decide)
    obtain ⟨f, cf, ef⟩ := model h le_rfl
    choose! u eu using (fun t ht => show ∃ y : Resid 6, y.val = s.u (i t) from
      ⟨⟨_, _, ball t ht⟩, rfl⟩)
    have bu t ht : HBall 6 (u t).val (2*s.δ) := (eu t ht).symm ▸ ball t ht
    refine ⟨u, joint_fixed h.op
      ((Sob.incl (by decide)).contDiff.comp_contDiffOn cf)
      (fun t ht => lt_of_le_of_lt (Sob.norm_le (bu t ht)) s.room) ?_, eu⟩
    intro t ht y hy
    have by' := y.ball.mono hy.le
    apply Sob.norm_le
    change HBall _ ((f (t,y)).val - (u t).val) _
    have fx : s.step (i t) (u t).val = (u t).val := by rw [eu t ht, s.fixed (h.good t ht)]
    rw [ef t ht y by', ← fx]
    exact (s.solved (h.good t ht)).contract (by'.mono s.margin)
      ((bu t ht).mono (s.room.le.trans s.margin)) (y-u t).ball
  | succ n hn ih =>
    obtain ⟨u, cu, eu⟩ := ih
    obtain ⟨f, cf, ef⟩ := model h hn
    refine ⟨_, cf.comp (contDiffOn_id.prodMk cu) (fun t ht => ⟨ht,trivial⟩), fun t ht => ?_⟩
    change (f (t,u t)).val = _
    rw [ef t ht _ (by rw [eu t ht]; exact (ball t ht).mono s.room.le), eu t ht]
    exact s.fixed (h.good t ht)

lemma raised_jet (h : Inputs s T i) :
    ContDiffOn ℝ ∞ (uncurry fun t => Change.jet (s.raised (i t))) (T ×ˢ univ) := by
  apply Sob.joint_of_family
  intro n
  have hn : 6 ≤ n+6 := by omega
  obtain ⟨v, cv, ev⟩ := encoded h (m := n+6+2) (by omega)
  obtain ⟨u, cu, eu⟩ := bootstrap h hn
  refine ⟨n+6+1, by omega, _, (jetL s hn).contDiff.comp_contDiffOn (cv.prodMk cu), fun t ht => ?_⟩
  change Change.jet ((v t).val + s.P (u t).val) = _
  rw [ev t ht, eu t ht]
  rfl

/-- Smooth solver on the torus. -/
lemma correction (h : Inputs s T i) :
    ContDiffOn ℝ ∞ (uncurry (s.corr ∘ i)) (T ×ˢ univ) := by
  have r : ContDiffOn ℝ ∞ (uncurry (s.raised ∘ i)) (T ×ˢ univ) := (raised_jet h).fst
  refine ContDiffOn.sub (f := dec ∘ uncurry (s.raised ∘ i)) ?_ h.pair
  intro z hz
  have g := h.good z.1 hz.1
  apply ContDiffAt.comp_contDiffWithinAt _ _ (r z hz)
  exact Change.API.dec (s.enc.pos _ ((s.after g (s.u_low g g.low)).2 _))

end Family

/-! ## Back to Euclidean patches -/

variable {U : Set X}

lemma put_joint (σ : Stamp D U)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set E} (ht : IsOpen T) (M : F →L[ℝ] F) {f : E → X → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ U)) :
    ContDiffOn ℝ ∞ (uncurry fun t => σ.put M (f t)) (T ×ˢ univ) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  let Y := fun p : E × X => σ.a • reduce p.2
  change ContDiffAt ℝ ∞ (M ∘ fun p => σ.χ (Y p) • f p.1 (Y p)) z
  apply M.contDiff.contDiffAt.comp
  rcases lt_or_ge ‖reduce z.2‖ (1/2) with h|h
  · obtain ⟨n, hn⟩ := exists_reduce z.2
    rw [hn] at h
    have r : ContDiffAt ℝ ∞ reduce z.2 :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (reduce_eventuallyEq h)
    have c : ContDiffAt ℝ ∞ Y z := (r.comp z contDiffAt_snd).const_smul _
    by_cases hy : Y z ∈ tsupport σ.χ
    · exact (σ.smooth.contDiffAt.comp z c).smul <|
        ContDiffAt.comp (f := fun p : E × X => (p.1,Y p)) z (hf.contDiffAt
          ((ht.prod σ.opened).mem_nhds (show (z.1,Y z) ∈ T ×ˢ U from ⟨hz.1,σ.tsupp hy⟩)))
          (contDiffAt_fst.prodMk c)
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [c.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hy)]
        with p (hp : σ.χ (Y p) = 0)
      rw [hp, zero_smul]
  · have c : Continuous (fun p : E × X => ‖reduce p.2‖) :=
      continuous_norm_reduce.comp continuous_snd
    have hz' : 1/4 < ‖reduce z.2‖ := lt_of_lt_of_le (by norm_num) h
    refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
    filter_upwards [(c.tendsto z).eventually (lt_mem_nhds hz')] with p hp
    rw [show σ.χ (Y p) = 0 from σ.outer hp, zero_smul]

lemma extract_joint (σ : Stamp D U) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {f : E → Pair} (h : ContDiffOn ℝ ∞ (uncurry f) (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (uncurry fun t => σ.extract (f t)) (T ×ˢ univ) := by
  have g : ContDiffOn ℝ ∞ (fun z => f z.1 (σ.a⁻¹ • z.2)) (T ×ˢ univ) :=
    h.comp (contDiffOn_fst.prodMk
      ((contDiffOn_const (c := σ.a⁻¹)).smul contDiffOn_snd)) (fun _ hx => ⟨hx.1,trivial⟩)
  exact (σ.smooth.comp contDiff_snd).contDiffOn.smul
    ((Stamp.mark σ.a⁻¹).contDiff.comp_contDiffOn g)

lemma reply [SecondAPI] [Change.API] (σ : Stamp D U)
    (p : σ.Pack Λ₀ w S) (det : Detects Λ₀ w D S)
    {b} (hb : σ.Costs 10 b) :
    SmoothSolves Λ₀ w D U S (p.δ/b) (σ.reply p) := by
  refine ⟨Stamp.solves det p hb, ?_⟩
  intro E _ _ _ T ht Λ v f h hl hv hf
  let i (t) := σ.lift (Λ t) (v t) (f t)
  have hi : Inputs p T i := by
    refine ⟨ht, fun t ht' => Stamp.input p hb (h t ht'), contDiffOn_const.mul hl, ?_, ?_⟩
    · exact (put_joint σ ht (Stamp.mark σ.a) (f := fun t => v t - Data.euclidean)
        (hv.sub contDiffOn_const)).add (contDiffOn_const (c := Data.euclidean 0))
    · exact put_joint σ ht (σ.a^2 • ContinuousLinearMap.id ℝ (VS))
        (hf.mono (prod_mono_right (subset_univ _)))
  exact extract_joint σ (correction hi)

/-- Supported constraint solver with smooth dependence. -/
public theorem solve [SecondAPI] [Change.API] [Ell.API]
    (hd : Region D) (hu : IsOpen U) (sub : D ⊆ U)
    (hw : Good U w) (det : Detects Λ₀ w D S) :
    ∃ δ > 0, ∃ corr, SmoothSolves Λ₀ w D U S δ corr := by
  obtain ⟨σ⟩ := Stamp.get hd hu sub
  obtain ⟨s⟩ := Tor.solver (σ.datum hw) σ.cone (σ.cols det) (σ.density hw det)
  obtain ⟨_, hb⟩ := σ.costs 10
  exact ⟨_, div_pos s.pos hb.pos, _, reply σ s det hb⟩

end SmoothPatch

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert
