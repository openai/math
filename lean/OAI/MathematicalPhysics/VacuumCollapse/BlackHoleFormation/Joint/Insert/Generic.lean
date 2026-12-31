module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Repair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjStatic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Analytic.Uniqueness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant.Sym
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetry breaking for the constraints (§21.3a)

Proof of the generic perturbation API for room insertion. Given a smooth vacuum datum
with absence of adjoint kernel witnessed on a compact set, and any point outside it,
produce smooth vacuum perturbations converging back smoothly, unchanged outside a fixed
compact set. Each perturbation has no adjoint kernel on every subpatch of some neighborhood
of the point. As in the manuscript, the key is that despite needing position-space support
and exact solvability of the constraints, we can still activate a **finite jet** obstruction
to local symmetry:

* Choose affine coordinates normalizing the metric at the point. In units of length `r`,
  the family of zoomed data deforms the flat datum smoothly. Cross this axis with a known
  symmetry-breaking analytic family through the flat datum (tilt conformally by a harmonic
  quadratic times `b`). Repair the approximate family via supported correction mod columns,
  to get joint smoothness and exact vacuum locally (on the inner disk disjoint from columns).
  This preserves both axes as they're already local vacuum.
* Activate an obstruction via `adjoint_criterion` (finite-type prolongation, radial
  transport and nonvanishing of a minor). Even for fixed small nonzero `r`, there is absence
  at arbitrarily small `b`. Thus we get arbitrarily small local vacuum perturbations on a
  fixed disk. Absence holds on all subpatches near the point (how near may depend on `b`).
* Undo zoom and normalization. Use annular gluing to globalize: widen the outer radius
  to enclose the original witness, taking the inner radius tiny.

Thus we do not need a differential rank calculation on very high curvature derivatives
or transversality. This is the targeted version needed here of §21.3a—not its full lemma:
we work at one point at a time, assume a separate witness, work directly with the constraint
adjoint instead of passing to spacetime Killing fields, and don't add any curvature condition.

## Finite-jet criterion

Main result `adjoint_criterion` for a two-parameter family of data:
one axis is analytic and exhibits absence of *germs* in the adjoint constraint kernel,
arbitrarily close to the base point (`TrivialAt`). Then in the nearby parallel families,
which may be merely smooth, we also get absence arbitrarily close to the base point.
Moreover we get absence on *every subpatch* of some spatial neighborhood (`Clean`).

* Abstract setting `System`: a linear PDE already prolonged to finite type
  (here simply: first-order linear connection with linear algebraic constraints).
* A germ of solution is determined by a value in the finite-dimensional fiber:
  try the candidate given by radial transport. Test all spatial jets of its residual
  at the center—linear conditions on the initial value (`test`). With smooth
  coefficients these are necessary; with analytic coefficients they're sufficient,
  since radial transport is analytic too. They also vary smoothly resp. analytically
  with parameters (including the center).
* On the analytic axis, where there is no germ, finitely many tests thus have a nonzero
  minor (determinant, after postcomposing to make the matrix square). By analyticity
  along this axis, some derivative (possibly of high order) of this minor is nonzero at the origin;
  the derivative stays nonzero at nearby parameters by smoothness. Therefore on
  nearby parallel lines we get nonvanishing arbitrarily close (`persistent_sep`).
  Minor nonvanishing persists also at nearby spatial points by continuity, so there
  are no local solutions there either.
* Applied to the PDE `AdjKernel` for this joint system
  of Hessian / symmetrized derivative equations. A solution prolongs to a parallel
  section on the first-jet bundle: `parallel_state`. Conversely, including the vector
  equation of the PDE as algebraic constraint suffices: `solution_of_parallel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Joint.Insert.Generic
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set Function _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section Detector

open SmoothBranching.FiniteType SmoothBranching.FiniteType.Connection

/-! ## From analytic nonvanishing on one axis to smooth-family nonvanishing -/

variable {X E F P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : ℕ∞ω}

lemma chain {x : X} {f : X → E} {g : E → F}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x)) :
    ContDiffAt ℝ m (g ∘ f) x :=
  hg.comp x hf

lemma flat [CompleteSpace F] {f : X → F} {x : X}
    (hf : AnalyticAt ℝ f x)
    (hz : ∀ k v, iteratedFDeriv ℝ k f x v = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p, r, hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  have hh := hp.hasSum_iteratedFDeriv (y := y - x) (by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm_sub, sub_zero] using hy)
  simp only [hz, smul_zero, add_sub_cancel] at hh
  exact hh.unique hasSum_zero

-- Variant of Generic.Optic.cd_iterated_param, at infinite regularity.

lemma cd_iter {f : P → X → F} {q : P × X}
    (hf : ContDiffAt ℝ m (uncurry f) q) (hm : m + 1 ≤ m)
    {k : ℕ} (v : Fin k → X) :
    ContDiffAt ℝ m (fun z => iteratedFDeriv ℝ k (f z.1) z.2 v) q := by
  induction k generalizing F with
  | zero => simp only [iteratedFDeriv_zero_apply]; exact hf
  | succ k ih =>
    simp only [iteratedFDeriv_succ_apply_right]
    exact (ih (cd_der hf hm) _).clm_apply contDiffAt_const

local notation "Param" => ℝ × ℝ

lemma persistent {U : Set ℝ} {a : ℝ} {f : Param × X → ℝ}
    (conn : IsPreconnected U) (zero : 0 ∈ U) (ha : a ∈ U)
    (cd : ContDiffAt ℝ ∞ f 0)
    (an : AnalyticOnNhd ℝ (fun b => f ((0, b), 0)) U)
    (ne : f ((0, a), 0) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ᶠ b in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝 (0 : X), f ((r, b), x) ≠ 0 := by
  let g (r b : ℝ) := f ((r, b), 0)
  obtain ⟨k, v, hv⟩ : ∃ k v, iteratedFDeriv ℝ k (g 0) 0 v ≠ 0 := by
    by_contra! bad
    exact ne (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn zero
      (flat (an _ zero) bad) ha)
  have cg : ContDiffAt ℝ ∞ (uncurry g) (0, 0) :=
    cd.comp (f := fun z => (z, 0)) (0, 0) (contDiffAt_id.prodMk contDiffAt_const)
  have ck : ContinuousAt (fun r => iteratedFDeriv ℝ k (g r) 0 v) 0 :=
    ((cd_iter cg (by decide) v).comp (f := fun z => (z, 0)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  have cf : ∀ᶠ p in 𝓝 ((0, 0) : Param), ContinuousAt f (p, 0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (((cd.of_le (m := 0) (by decide)).eventually (by decide)).mono fun _ h => h.continuousAt)
  rw [nhds_prod_eq] at cf
  filter_upwards [ck.eventually_ne hv, cf.curry] with r hk hfr
  intro bad
  apply hk
  have eq : g r =ᶠ[𝓝 0] 0 := by
    filter_upwards [bad, hfr] with b hb cb
    by_contra hn
    exact hb ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (cb.eventually_ne hn))
  rw [(eq.iteratedFDeriv ℝ k).self_of_nhds]
  simp

/-! Use the lemma on an appropriate minor. -/

variable {ι : Type}

def Separates (B : ι → E →L[ℝ] F) : Prop :=
  ∀ v, (∀ i, B i v = 0) → v = 0

def rows (t : Finset ι) (B : ι → E →L[ℝ] F) : E →L[ℝ] (t → F) :=
  .pi (fun i => B i)

lemma select [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : ι → E →L[ℝ] F} (h : Separates B) :
    ∃ (t : Finset ι) (L : (t → F) →L[ℝ] E), L ∘L rows t B = .id ℝ E := by
  have cover : Metric.sphere 0 1 ⊆ ⋃ i, {v | B i v ≠ 0} := by
    intro v hv
    simp only [mem_iUnion, mem_ofPred_eq]
    by_contra! hn
    simp [h v hn] at hv
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover _
    (fun i => isOpen_ne_fun (B i).continuous continuous_const) cover
  have inj : LinearMap.ker (rows t B).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    by_contra hn
    have norm : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simpa [norm_smul] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    obtain ⟨i, hi, hne⟩ := mem_iUnion₂.mp (ht norm)
    have hz : B i v = 0 := congrFun hv ⟨i, hi⟩
    exact hne (by rw [map_smul, hz, smul_zero])
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  exact ⟨t, L.toContinuousLinearMap,
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v⟩

lemma det_cd [FiniteDimensional ℝ E] :
    ContDiff ℝ m (fun f : E →L[ℝ] E => f.det) := by
  let b := Module.finBasis ℝ E
  let toMat := ((LinearMap.toMatrix b b).symm.trans LinearMap.toContinuousLinearMap).symm
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  exact contDiff_det.comp toMat.toLinearMap.toContinuousLinearMap.contDiff

lemma cd_minor [FiniteDimensional ℝ E]
    {f : P → ι → E →L[ℝ] F} {p : P} (hf : ∀ i, ContDiffAt ℝ m (fun q => f q i) p)
    {t : Finset ι} (L : (t → F) →L[ℝ] E) :
    ContDiffAt ℝ m (fun q => (L ∘L rows t (f q)).det) p :=
  det_cd.contDiffAt.comp p (contDiffAt_const.clm_comp
    ((ContinuousLinearMap.piEquivL ℝ E (fun _ : ↥t => F)).contDiff.contDiffAt.comp p
      (contDiffAt_pi.mpr (fun i => hf i))))

lemma persistent_sep [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set ℝ} {a : ℝ} {B : Param × X → ι → E →L[ℝ] F}
    (conn : IsPreconnected U) (zero : 0 ∈ U) (ha : a ∈ U)
    (cd : ∀ i, ContDiffAt ℝ ∞ (fun q => B q i) 0)
    (an : ∀ b ∈ U, ∀ i, ContDiffAt ℝ ω (fun c => B ((0, c), 0) i) b)
    (sep : Separates (B ((0, a), 0))) :
    ∀ᶠ r in 𝓝 0, ∃ᶠ b in 𝓝 0, ∀ᶠ x in 𝓝 0, Separates (B ((r, b), x)) := by
  obtain ⟨t, L, he⟩ := select sep
  have ne : (L ∘L rows t (B ((0, a), 0))).det ≠ 0 := by
    rw [he]
    change LinearMap.det LinearMap.id ≠ 0
    simp
  refine (persistent conn zero ha (cd_minor cd L) (fun b hb =>
    (cd_minor (f := fun c => B ((0, c), 0)) (an b hb) L).analyticAt) ne).mono fun r hr =>
      hr.mono fun b hb => hb.mono fun x hx v hv => ?_
  let M := L ∘L rows t (B ((r, b), x))
  have ker : LinearMap.ker M.toLinearMap = ⊥ :=
    not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hx)
  apply LinearMap.ker_eq_bot'.mp ker v
  change L _ = 0
  exact (congrArg L (funext fun i => hv i)).trans (map_zero L)

/-! ## Parallel sections (possibly with algebraic constraints) -/

section System

variable (S : X → System X E F)

def Trivial (x : X) : Prop :=
  ∀ f, (∀ᶠ y in 𝓝 x, Parallel S f y) → f x = 0

def residual [FiniteDimensional ℝ E] (x y : X) : E →L[ℝ] (X →L[ℝ] E) × F :=
  ((fderiv ℝ (transport S x) y).flip - (S y).1 ∘L transport S x y).prod
    ((S y).2 ∘L transport S x y)

/-- Loosely: matrix of integrability conditions on the initial value at x. -/
def test [FiniteDimensional ℝ E] (x : X) (w : (k : ℕ) × (Fin k → X)) :=
  iteratedFDeriv ℝ w.1 (residual S x) x w.2

/-- Joint regularity of coefficients. -/
def JointAt (m : ℕ∞ω) (T : P → X → System X E F) (p : P) (x : X) : Prop :=
  ContDiffAt ℝ m (uncurry T) (p, x)

variable {T : P → X → System X E F} {p : P} {x : X}

lemma JointAt.weaken {n : ℕ∞ω} (h : JointAt m T p x) (hn : n ≤ m) :
    JointAt n T p x := h.of_le hn

variable [FiniteDimensional ℝ E]

lemma JointAt.cd_residual (h : JointAt m T p x) (hm : m + 1 ≤ m) :
    ContDiffAt ℝ m (uncurry (fun a : P × X => residual (T a.1) a.2)) ((p, x), x) := by
  have tr : ContDiffAt ℝ m
      (uncurry (fun a : P × X => transport (T a.1) a.2)) ((p, x), x) :=
    transportContDiffAt h
  have d : ContDiffAt ℝ m (fun b => (b.1.1, b.2)) ((p, x), x) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have c := chain d (g := uncurry T) h
  have flip := (ContinuousLinearMap.flipₗᵢ ℝ X E E).contDiff (n := m)
  exact (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.contDiffAt.comp _
    (((flip.contDiffAt.comp _ (cd_der tr hm)).sub
      (c.fst.clm_comp tr)).prodMk (c.snd.clm_comp tr))

lemma JointAt.cd_test (h : JointAt m T p x) (hm : m + 1 ≤ m) (w) :
    ContDiffAt ℝ m (fun a : P × X => test (T a.1) a.2 w) (p, x) :=
  (cd_iter (h.cd_residual hm) hm w.2).comp (f := fun a : P × X => (a, a.2)) (p, x)
    (contDiffAt_id.prodMk contDiffAt_snd)

lemma JointAt.cd_fixed (h : JointAt m T p x) (hm : m + 1 ≤ m) :
    ContDiffAt ℝ m (residual (T p) x) x :=
  (h.cd_residual hm).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma JointAt.test_eval (h : JointAt ∞ T p x) (v : E) (w) :
    test (T p) x w v =
      iteratedFDeriv ℝ w.1 (fun y => residual (T p) x y v) x w.2 := by
  let L := ContinuousLinearMap.apply ℝ ((X →L[ℝ] E) × F) v
  change _ = iteratedFDeriv ℝ _ (L ∘ residual (T p) x) _ _
  rw [L.iteratedFDeriv_comp_left (h.cd_fixed (by decide)) (i := w.1) (by
    exact_mod_cast (show (w.1 : ℕ∞) ≤ ⊤ from le_top))]
  rfl

lemma JointAt.cd_transport (h : JointAt m T p x) :
    ContDiffAt ℝ m (transport (T p) x) x :=
  (transportContDiffAt h).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma residual_zero {S : X → System X E F} {y : X}
    (hd : ContDiffAt ℝ 2 (transport S x) y) (v : E) :
    residual S x y v = 0 ↔ Parallel S (fun z => transport S x z v) y := by
  have d := (hd.differentiableAt (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at d
  constructor
  · intro he
    exact ⟨d.congr_fderiv (sub_eq_zero.mp (congrArg Prod.fst he)),
      congrArg Prod.snd he⟩
  · intro h
    exact Prod.ext (sub_eq_zero.mpr (d.unique h.1)) h.2

omit [FiniteDimensional ℝ E] in
lemma parallel_congr {S : X → System X E F} {f g : X → E}
    (h : Parallel S f x) (he : g =ᶠ[𝓝 x] f) :
    Parallel S g x := by
  unfold Parallel
  rw [he.self_of_nhds]
  exact ⟨h.1.congr_of_eventuallyEq he, h.2⟩

lemma JointAt.trivial (h : JointAt ∞ T p x) (hsep : Separates (test (T p) x)) :
    Trivial (T p) x := by
  intro f hf
  have h₂ := h.weaken (n := 2) (by decide)
  have c : ContDiffAt ℝ 2 (T p) x := h₂.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have eq : (fun y => transport (T p) x y (f x)) =ᶠ[𝓝 x] f :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (recover_local
      (((c.eventually (by decide)).mono fun _ h => h.continuousAt).and hf))
  have hz : (fun y => residual (T p) x y (f x)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf, eq.eventuallyEq_nhds, h₂.cd_transport.eventually (by decide)] with y hy he hd
    exact (residual_zero hd _).mpr (parallel_congr hy he)
  refine hsep _ fun w => ?_
  rw [h.test_eval, (hz.iteratedFDeriv ℝ w.1).self_of_nhds]
  simp

lemma JointAt.sep [CompleteSpace F] (h : JointAt ω T p x) (ht : Trivial (T p) x) :
    Separates (test (T p) x) := by
  intro v hv
  have an : ContDiffAt ℝ ω (fun y => residual (T p) x y v) x :=
    (h.cd_fixed (by decide)).clm_apply contDiffAt_const
  have hz := flat an.analyticAt (fun k w =>
    ((h.weaken (by decide)).test_eval v ⟨k, w⟩).symm.trans (hv _))
  suffices transport (T p) x x v = 0 by rwa [transport_same] at this
  refine ht (fun y => transport _ _ y _) ?_
  filter_upwards [hz, h.cd_transport.eventually (by decide)] with y hy hd
  exact (residual_zero (hd.of_le (by decide)) _).mp hy

/-- Propagate an obstruction from an analytic slice into a smooth family. -/
lemma persist [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]
    {B : Param → X → System X E F}
    (cd : ∀ᶠ r in 𝓝 0, ∀ᶠ b in 𝓝 0, ∀ᶠ z in 𝓝 0, JointAt ∞ B (r, b) z)
    (axis : JointAt ω (fun c => B (0, c)) 0 0)
    (tr : ∃ᶠ a in 𝓝 0, Trivial (B (0, a)) 0) :
    ∀ᶠ r in 𝓝 0, ∃ᶠ b in 𝓝 0, ∀ᶠ z in 𝓝 0, Trivial (B (r, b)) z := by
  have an : ∀ᶠ b in 𝓝 0, JointAt ω (fun c => B (0, c)) b 0 :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (axis.eventually (by decide))
  obtain ⟨ε, he, hu⟩ := Metric.nhds_basis_ball.eventually_iff.mp an
  obtain ⟨a, ht, ha⟩ := (tr.and_eventually (Metric.ball_mem_nhds _ he)).exists
  have h := persistent_sep (B := fun q => test (B q.1) q.2)
    (convex_ball ..).isPreconnected (Metric.mem_ball_self he) ha
    (cd.self_of_nhds.self_of_nhds.self_of_nhds.cd_test (by decide))
    (fun b hb i => ((hu hb).cd_test (by decide) i).comp (f := fun c => (c, 0)) b
      (contDiffAt_id.prodMk contDiffAt_const)) ((hu ha).sep ht)
  filter_upwards [h, cd] with r hr hcr
  exact (hr.and_eventually hcr).mono fun b hb =>
    (hb.2.and hb.1).mono fun _ h => h.1.trivial h.2

end System

/-! ## Adjoint criterion -/

open SmoothBranching.Constraint

variable {x : V 3} {w : Data}

/-- No nonzero solution germ at x. -/
def TrivialAt (w : Data) (x : V 3) : Prop :=
  ∀ (U : Set (V 3)), IsOpen U → x ∈ U → ∀ y, AdjKernel 0 w y U → y =ᶠ[𝓝 x] 0

def prolongAdj (w : Data) := prolong (Adj.systemCoeff 0 w)

lemma trivial_of (ht : TrivialAt w x) (hr : ∀ᶠ z in 𝓝 x, FiniteType.Regular (Adj.systemCoeff 0 w) z) :
    Trivial (prolongAdj w) x := by
  intro f hf
  have sol : ∀ᶠ z in 𝓝 x, Solution (Adj.systemCoeff 0 w) (sectionOf f) z :=
    (hr.and hf.eventually_nhds).mono fun _ h => solution_of_parallel h.1 h.2
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp sol
  rw [← state_section hf.self_of_nhds]
  exact state_zero (ht U ho hx _ ((Adj.kernel_iff_solution ho).mpr (fun _ hz => hs hz)))

/-- Local pointwise exclusion of adjoint solutions. -/
def Clean (w : Data) (x : V 3) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ T ⊆ U, IsOpen T → NoAdj w T

lemma clean_of (h : ∀ᶠ z in 𝓝 x, Trivial (prolongAdj w) z)
    (hr : ∀ᶠ z in 𝓝 x, FiniteType.Regular (Adj.systemCoeff 0 w) z) : Clean w x := by
  refine ⟨_, h.and hr, fun T hs ho y hy z hz => ?_⟩
  have ez := (Adj.kernel_iff_solution ho).mp hy
  have hz' := (hs hz).1 (state y) ((ho.eventually_mem hz).mono fun _ hu =>
    parallel_state (hs hu).2 ((ho.eventually_mem hu).mono ez))
  exact Prod.ext (congrFun hz' (none, none)) (funext fun i => congrFun hz' (some i, none))

variable {u : P → Data} {p : P}

lemma cd_coeffs (hc : ContDiffAt ℝ m (uncurry u) (p, x)) (hd : 0 < (u p x).1.det)
    (hm : m + 1 ≤ m) (i j : Fin 3) (q : Mode 3) :
    ContDiffAt ℝ m (uncurry (fun z => Adj.systemCoeff 0 (u z) i j q)) (p, x) := by
  have enc : ContDiffAt ℝ m (uncurry (fun z => encode (u z))) (p, x) :=
    chain hc ((Change.omega_enc hd).of_le le_top)
  let jets z := Change.jet (encode (u z))
  have cj : ContDiffAt ℝ m (uncurry jets) (p, x) :=
    enc.prodMk (contDiffAt_pi.mpr (fun k =>
      cd_pd (g := fun z => Constraint.fst (encode (u z))) enc.fst hm k))
  have dj : 0 < (jets p x).1.1.det :=
    (Change.det_toH hd).symm ▸ pow_pos hd 2
  exact (chain cj ((Change.omega_lower 0 dj).fderiv_right (m := m) le_top)).clm_apply
    contDiffAt_const

lemma regular (hc : ContDiffAt ℝ ∞ (uncurry u) (p, x)) (hd : 0 < (u p x).1.det) :
    FiniteType.Regular (Adj.systemCoeff 0 (u p)) x :=
  fun i j q => ((cd_coeffs hc hd (by decide) i j q).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)

/-- In a smooth family through a reference datum, suppose one axis
(a comparison family) is analytic and exhibits local symmetry breaking
arbitrarily close by. Then the nearby parallel families also exhibit
local symmetry breaking at arbitrarily small amplitudes. Even stronger:
there are no nontrivial solutions on *any subpatch* of a neighborhood. -/
lemma adjoint_criterion {v : Param → Data}
    (cd : ∀ᶠ r in 𝓝 0, ∀ᶠ b in 𝓝 0, ∀ᶠ z in 𝓝 0,
      ContDiffAt ℝ ∞ (uncurry v) ((r, b), z) ∧ 0 < (v (r, b) z).1.det)
    (an : ContDiffAt ℝ ω (uncurry (fun b => v (0, b))) 0)
    (tr : ∃ᶠ b in 𝓝 0, TrivialAt (v (0, b)) 0) :
    ∀ᶠ r in 𝓝 0, ∃ᶠ b in 𝓝 0, Clean (v (r, b)) 0 := by
  let B p := prolongAdj (v p)
  have joint := cd.mono fun _ h => h.mono fun _ h => h.mono fun _ h =>
    cd_prolong (cd_coeffs h.1 h.2 (by decide)) (by decide)
  have reg := cd.mono fun _ h => h.mono fun _ h => h.mono fun _ h => regular h.1 h.2
  have an' : JointAt ω (fun c => B (0, c)) 0 0 := cd_prolong
    (cd_coeffs an cd.self_of_nhds.self_of_nhds.self_of_nhds.2 (by decide)) (by decide)
  have tr' : ∃ᶠ b in 𝓝 0, Trivial (B (0, b)) 0 :=
    (tr.and_eventually reg.self_of_nhds).mono fun _ h => trivial_of h.1 h.2
  filter_upwards [persist joint an' tr', reg] with r hr hd
  exact (hr.and_eventually hd).mono fun _ h => clean_of h.1 h.2

end Detector

open SmoothBranching.Constraint SmoothBranching.ADS SmoothBranching.ADS.Patch SmoothBranching.ADS.Direct SmoothBranching.ADS.Direct.Implant

local notation "X" => V 3
local notation "P" => ℝ × ℝ

variable {w : Data} {x : X}

/-- Perturbability to locally symmetry-free vacuum data, on some disk. -/
def Local (w : Data) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ v : ℝ → Data, TendsCOn ∞ (𝓝 0) v w U ∧
    (∀ᶠ b in 𝓝 0, SmoothVacOn U (v b)) ∧ (∃ᶠ b in 𝓝 0, Clean (v b) x)

/-! ## Local construction near flat data -/

/-- Tilted time-symmetric family. -/
def tilt (b : ℝ) : Data := Static.data (model 0 b)

lemma model_an : ContDiff ℝ ω (uncurry (model 0)) := by
  unfold uncurry model Implant.mono
  simp only [zero_mul, add_zero]
  exact contDiff_const.add (contDiff_fst.mul (cd_quad.comp contDiff_snd))

lemma tilt_an : ContDiff ℝ ω (uncurry tilt) :=
  ((model_an.pow _).smul contDiff_const).prodMk contDiff_const

lemma tilt_reg (R : ℝ) : ∀ᶠ b in 𝓝 0, ∀ x ∈ disk R, Regular (model 0 b) x := by
  have h : ∀ᶠ b in 𝓝 0, ∀ x ∈ {x : X | rad x ≤ R}, 0 < model 0 b x :=
    (isCompact_rad_le _).eventually_forall_of_forall_eventually fun x _ =>
      model_an.continuous.continuousAt.eventually (lt_mem_nhds (by simp [zero_mass]))
  exact h.mono fun _ hb x hx => regular_model (.inr rfl) (hb x ((show rad x < R from hx).le))

/-- The tilted model is locally symmetry-free at nonzero amplitudes. -/
lemma tilt_trivial [Change.API] [Static.API] {f : ℝ → Data}
    (axis : ∀ᶠ b in 𝓝 0, EqOn (f b) (tilt b) (disk 4)) :
    ∃ᶠ b in 𝓝 0, TrivialAt (f b) 0 := by
  have h : ∃ᶠ b in 𝓝 (0 : ℝ), b ≠ 0 :=
    (eventually_mem_nhdsWithin (s := {0}ᶜ)).frequently.filter_mono nhdsWithin_le_nhds
  refine (h.and_eventually ((tilt_reg 4).and axis)).mono ?_
  rintro b ⟨hb, hr, e⟩ U ho hu y hy
  have hz : (0 : X) ∈ disk 4 := by norm_num [disk]
  obtain ⟨r, hp, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hu) (disk_open.mem_nhds hz))
  have ker := (hy.mono (hs.trans inter_subset_left)).congr Metric.isOpen_ball
    (e.mono (hs.trans inter_subset_right))
  exact (tilted_vanish hb Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun x hx => hr x (hs hx).2) (Metric.mem_ball_self hp) (simple_flat hb)
    ker).eventuallyEq_of_mem (Metric.ball_mem_nhds _ hp)

/-- Approximation extending both the zoom and tilt axes. -/
lemma crossed (hw : w.SmoothVac) (he : w.h 0 = 1) :
    ∃ u : P → Data, (∀ᶠ p in 𝓝 0, Nice u p) ∧ (∀ r, u (r, 0) = w.zoom r) ∧
      ∀ b, EqOn (u (0, b)) (tilt b) (disk 4) := by
  -- Cut off the harmonic tilt (validity of data is required globally).
  obtain ⟨φ, m⟩ := radial_mask (show (4:ℝ) < 5 by norm_num)
  let z x := φ x • x
  have bnd (x) : rad (z x) < 5 := by
    by_cases h : x ∈ disk 5
    · unfold z; rw [rad_smul, abs_of_nonneg (m.range x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (rad_nonneg x) (m.range x).2) h
    have hx : φ x = 0 := (m.zero x h).eq_of_nhds
    norm_num [z, hx]
  let u (p : P) : Data := fun x =>
    (model 0 p.2 (z x) ^ 4 • (w.zoom p.1).h x, (w.zoom p.1).k x)
  have cd : ContDiff ℝ ∞ (uncurry u) := by
    have f : ContDiff ℝ ∞ (fun q : P × X => model 0 q.1.2 (z q.2)) :=
      (model_an.of_le le_top).comp₂ contDiff_fst.snd
        ((m.cd.comp contDiff_snd).smul contDiff_snd)
    have g : ContDiff ℝ ∞ (fun q : P × X => w (q.1.1 • q.2)) :=
      hw.cd.comp (contDiff_fst.fst.smul contDiff_snd)
    exact ((f.pow _).smul g.fst).prodMk (contDiff_fst.fst.smul g.snd)
  refine ⟨u, ?_, fun r => funext fun _ => Prod.ext (by simp [u, zero_mass, Data.h]) rfl, ?_⟩
  · filter_upwards [(continuous_snd.tendsto _).eventually (tilt_reg 5)] with p hp
    refine ⟨⟨(cd.comp₂ contDiff_const contDiff_id).contDiffOn, fun x _ => ?_⟩, fun _ => cd.contDiffAt⟩
    have v := ((hw.zoom p.1).vac x).toValidAt
    exact ⟨v.pos.smul (pow_pos (hp _ (bnd x)).pos 4), v.symm⟩
  · intro b x (hx : rad x < 4)
    have px : φ x = 1 := (m.one _ hx.not_gt).eq_of_nhds
    unfold u tilt Static.data
    rw [Data.h_zoom, Data.k_zoom]
    simp [he, z, px]

section
variable [Change.API] [Patch.API] [Ell.API] [SecondAPI] [Static.API] [CurvatureAPI]

lemma local_zoom (hw : w.SmoothVac) (he : w.h 0 = 1) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Local (w.zoom r) 0 := by
  obtain ⟨u, nice, zoom, tiltAxis⟩ := crossed hw he
  have z : u 0 = Data.euclidean := (zoom 0).trans (by
    funext x
    change (w.h (_ • _), _) = (1, 0)
    simp [he])
  have vz (r) : Res 0 (u (r, 0)) = 0 := by rw [zoom]; exact res_vacuum (hw.zoom r)

  -- Repair on disk; preserves axes.
  obtain ⟨v, hv⟩ := prescribe (r := fun _ => 0) z (vz 0).symm nice
    (.of_forall fun _ _ => contDiffAt_const)
  have axis : ∀ᶠ b in 𝓝 0, EqOn (v (0, b)) (tilt b) (disk 4) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hv,
        tilt_reg 4] with b hb ht
    rw [id_eq] at hb
    rw [hb.2.2]
    · exact tiltAxis b
    intro x hx
    rw [res_congr _ ((tiltAxis b).eventuallyEq_of_mem (disk_open.mem_nhds hx))]
    exact (res_iff (ht x hx).vac.toValidAt).mpr (ht x hx).vac

  rw [show (0 : P) = (0, 0) from rfl, nhds_prod_eq] at hv
  -- Activate finite jet obstruction.
  have clean : ∀ᶠ r in 𝓝 0, ∃ᶠ b in 𝓝 0, Clean (v (r, b)) 0 := by
    refine adjoint_criterion ?_ ?_ (tilt_trivial axis)
    · exact hv.curry.mono fun _ h => h.mono fun _ h =>
        .of_forall fun _ => ⟨h.1.joint _, (h.1.valid _ trivial).pos.det_pos⟩
    · apply tilt_an.contDiffAt.congr_of_eventuallyEq
      have hz : (0 : X) ∈ disk 4 := by norm_num [disk]
      filter_upwards [(continuous_fst.tendsto _).eventually axis,
        (continuous_snd.tendsto _) (disk_open.mem_nhds hz)] with q h hx
      exact h hx

  filter_upwards [clean, hv.curry] with r hc hr
  obtain ⟨g, -, ev⟩ := hr.self_of_nhds
  rw [← zoom, ← ev (vz r ▸ eqOn_refl _ _)]
  refine ⟨disk 2, disk_open, by norm_num [disk], fun b => v (r, b), fun x _ => ?_, ?_, hc⟩
  · apply Implant.joint
    exact (g.joint x).comp (f := fun q => ((r, q.1), q.2)) ((0 : ℝ), x)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  · filter_upwards [hr] with b hb
    exact ⟨hb.1.smooth.mono (subset_univ _), fun x hx =>
      (res_iff (hb.1.valid _ trivial)).mp (hb.2.1 hx)⟩

end

/-! ## Invariance and normalization -/

variable {r : ℝ}

lemma unzoom (w : Data) (hr : r ≠ 0) :
    (w.zoom r).zoom r⁻¹ = w :=
  (dilate_mul _ _ w).symm.trans (by rw [inv_mul_cancel₀ hr, dilate_one])

lemma Clean.zoom (h : Clean w 0) (hr : r ≠ 0) : Clean (w.zoom r) 0 := by
  obtain ⟨U, hu, h⟩ := h
  have t : Tendsto (r • ·) (𝓝 (0 : X)) (𝓝 0) := by
    have h : Continuous (fun x : X => r • x) := continuous_id.const_smul r
    simpa using h.tendsto 0
  refine ⟨_, t hu, fun T hs ho y hy x hx => ?_⟩
  have k := hy.dilate (inv_ne_zero hr)
  rw [mul_zero, show dilatePair _ _ = w from unzoom w hr] at k
  have sub : (r⁻¹ • ·) ⁻¹' T ⊆ U := fun z hz => by
    have hz' : r • r⁻¹ • z ∈ U := hs hz
    rwa [smul_inv_smul₀ hr] at hz'
  have eq : y (r⁻¹ • r • x) = 0 :=
    h _ sub (ho.preimage (continuous_id.const_smul r⁻¹)) _ k
      (show r⁻¹ • r • x ∈ T by rwa [inv_smul_smul₀ hr])
  rwa [inv_smul_smul₀ hr] at eq

lemma Local.zoom (h : Local w 0) (hr : r ≠ 0) : Local (w.zoom r) 0 := by
  obtain ⟨U, ho, hz, v, ht, hv, hc⟩ := h
  have cd : ContDiff ℝ ∞ (fun x : X => r • x) := (contDiff_const (c := r)).smul contDiff_id
  refine ⟨_, ho.preimage cd.continuous, by simpa, fun b => (v b).zoom r, ?_, ?_,
    hc.mono (fun _ h => h.zoom hr)⟩
  · intro x hx
    have t := (cd.contDiffAt (x := x)).tendsCAt.andThen (ht _ hx)
    exact t.fst.prodMk ((contDiffAt_const (c := r)).tendsCAt.smul t.snd)
  · exact hv.mono fun _ h => ⟨fun _ hx => (Data.contDiffAt_zoom
      (h.cd.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt, fun _ hx => (h.vac _ hx).zoom⟩

variable {U : Set X} {e : X ≃ₜ X}

lemma Clean.pullback [Adj.PullAPI] (ho : IsOpen U)
    (he : ContDiff ℝ ∞ (e : X → X)) (hf : ContDiff ℝ ∞ (e.symm : X → X))
    (hw : SmoothVacOn U w) (hx : e x ∈ U)
    (h : Clean w (e x)) : Clean (w.pullback e) x := by
  obtain ⟨S, hs, h⟩ := h
  refine ⟨_, (e.continuous.tendsto x) (inter_mem (ho.mem_nhds hx) hs), fun T sub ht => ?_⟩
  have sub' : e '' T ⊆ U ∩ S := image_subset_iff.mpr sub
  have op := e.isOpenMap _ ht
  have mp : MapsTo e.symm (e '' T) T := by
    rintro _ ⟨z, hz, rfl⟩
    simpa
  have vac := hw.mono (sub'.trans inter_subset_left)
  exact Adj.PullAPI.witness_pullback ht op (mapsTo_image _ _) mp
    (fun z _ => e.symm_apply_apply z) (fun z _ => e.apply_symm_apply z)
    (he.of_le (by decide)).contDiffOn (hf.of_le (by decide)).contDiffOn
    (fun z hz => ⟨(vac.vac z hz).pos, (vac.vac z hz).symm⟩) (vac.cd.of_le (by decide))
    (h _ (sub'.trans inter_subset_right) op)

variable [CurvatureAPI]

lemma vac_pull (ho : IsOpen U) (hw : SmoothVacOn U w)
    (he : ContDiff ℝ ∞ (e : X → X)) (hf : ContDiff ℝ ∞ (e.symm : X → X)) :
    SmoothVacOn (e ⁻¹' U) (w.pullback e) where
  cd := fun _ hx => (Data.contDiffAt_pullback
    (hw.cd.contDiffAt (ho.mem_nhds hx)) (he.contDiffAt.of_le (by decide))).contDiffWithinAt
  vac x hx := by
    have dinv := jacmat_comp ((hf.differentiable (by decide)) (e x))
      ((he.differentiable (by decide)) x)
    rw [show ⇑e.symm ∘ e = id from funext e.symm_apply_apply, jacmat_id] at dinv
    have d : (jacmat e x).det ≠ 0 :=
      right_ne_zero_of_mul (by rw [← Matrix.det_mul, ← dinv, Matrix.det_one]; exact one_ne_zero)
    exact (hw.vac _ hx).pullback ((hw.cd.contDiffAt (ho.mem_nhds hx)).of_le (by decide))
      ((ho.eventually_mem hx).mono fun _ h => (hw.vac _ h).toValidAt)
      (he.contDiffAt.of_le (by decide)) d

lemma Local.pullback [Adj.PullAPI]
    (he : ContDiff ℝ ∞ (e : X → X)) (hf : ContDiff ℝ ∞ (e.symm : X → X))
    (h : Local w (e x)) : Local (w.pullback e) x := by
  obtain ⟨U, ho, hx, v, ht, hv, hc⟩ := h
  refine ⟨_, ho.preimage e.continuous, hx, fun b => (v b).pullback e, ?_,
    hv.mono (fun _ h => vac_pull ho h he hf), (hc.and_eventually hv).mono fun _ h =>
      h.1.pullback ho he hf h.2 hx⟩
  intro z hz
  exact (ht _ hz).data_pullback ((he.contDiffAt.of_le (by decide)).tendsCAt)

omit [CurvatureAPI] in
lemma normalize (hw : w.SmoothVac) (x : X) :
    ∃ e : X ≃ₜ X, ContDiff ℝ ∞ (e : X → X) ∧ ContDiff ℝ ∞ (e.symm : X → X) ∧
      e 0 = x ∧ (w.pullback e).h 0 = 1 := by
  have hp := (hw.vac x).pos
  let C := cholesky (w.h x)
  have hC : IsUnit C.det := isUnit_det_cholesky hp
  have u : IsUnit C⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hC.inv
  let L := (Matrix.toLinearEquiv' C⁻¹ u.invertible).toContinuousLinearEquiv
  let e := L.toHomeomorph.trans (Homeomorph.addLeft x)
  have z : e 0 = x := by change x + L 0 = _; simp
  refine ⟨e, contDiff_const.add L.contDiff,
    L.symm.contDiff.comp ((contDiff_const (c := -x)).add contDiff_id), z, ?_⟩
  have j : jacmat e 0 = C⁻¹ := by
    apply (matCL _ _).injective
    rw [matCL_jacmat]
    exact (L.hasFDerivAt.const_add x).fderiv
  have p : pull 1 C = w.h x := by simpa [pull] using cholesky_spec hp
  change pull (w.h (e 0)) (jacmat e 0) = _
  rw [z, j, ← p, ← pull_mul, Matrix.mul_nonsing_inv _ hC]
  simp [pull]

variable [Adj.PullAPI] [Static.API] [Change.API] [Patch.API] [Ell.API] [SecondAPI]

lemma local_all (hw : w.SmoothVac) (x : X) : Local w x := by
  obtain ⟨e, he, hf, z, h⟩ := normalize hw x
  have hwo : (w.pullback e).SmoothVac := (vac_pull isOpen_univ (hw.on _) he hf).univ
  have undo : (w.pullback e).pullback e.symm = w := by
    funext y
    rw [← Data.pullback_comp _ ((he.differentiable (by decide)) _) ((hf.differentiable (by decide)) y),
      show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Data.pullback_id]
  rw [← undo]
  apply Local.pullback hf he
  rw [← z, e.symm_apply_apply]
  obtain ⟨r, hr, hl⟩ := (eventually_mem_nhdsWithin (s := {0}ᶜ) |>.and
    ((local_zoom hwo h).filter_mono nhdsWithin_le_nhds)).exists
  rw [← unzoom (w.pullback e) (show r ≠ 0 from hr)]
  exact hl.zoom (inv_ne_zero hr)

/-! ## Extension to global perturbations -/

public theorem provider [GlueAPI] : GenericAPI := by
  constructor
  intro w D c hw hD hc wit
  obtain ⟨U, ho, hu, v, ht, hv, freq⟩ := local_all hw c
  -- Arrange shell covering the witness, with inner radius sufficiently small.
  obtain ⟨R, hR, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hu) (hD.isClosed.isOpen_compl.mem_nhds hc))
  have small {x} (h : rad (x - c) < R) : x ∈ U ∩ Dᶜ :=
    hs (by rw [Metric.mem_ball, dist_eq_norm]; exact (norm_le_rad _).trans_lt h)
  obtain ⟨a, ha, haR⟩ := exists_between hR
  have cr : Continuous (fun x => rad (x - c)) :=
    continuous_rad.comp (continuous_id.sub continuous_const)
  obtain ⟨M, hM⟩ := hD.bddAbove_image cr.continuousOn
  let b := max R M
  have hab : a < b := haR.trans_le (le_max_left _ _)
  have wit' : Witness w (Insert.shell c a b) :=
    wit.mono fun x hx => ⟨le_of_not_gt (fun h => (small (h.trans haR)).2 hx),
      (hM (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  -- Extend perturbations, preserving them in the inner disk.
  obtain ⟨z, tz, hz⟩ := GlueAPI.zip ha hab haR hw wit'
    (hv.mono fun _ h => h.mono fun _ hx => (small hx).1)
    (fun _ hx => ht _ (small hx).1)
  obtain ⟨p, tp, hp⟩ := exists_seq_forall_of_frequently (freq.and_eventually hz)
  let B : Ball := ⟨c, b, ha.trans hab⟩
  refine ⟨B.closed, z ∘ p, B.compact_closed, fun x hx => (tz x hx).reindex tp, fun i => ?_⟩
  obtain ⟨⟨S, hS, clean⟩, vac, eqv, eqw⟩ := hp i
  have disk : {x | rad (x - c) < a} ∈ 𝓝 c :=
    cr.continuousAt.eventually (gt_mem_nhds (by simpa))
  refine ⟨vac, fun x hx => eqw (show b < rad (x - c) from lt_of_not_ge hx),
    _, inter_mem hS disk, fun T sub ne => ?_⟩
  refine Witness.congr ?_ (eqv.symm.mono (sub.trans inter_subset_right))
  exact ⟨_, isOpen_interior, ne, interior_subset,
    clean _ (interior_subset.trans (sub.trans inter_subset_left)) isOpen_interior⟩

end Joint.Insert.Generic
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Insert.Generic.provider
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
