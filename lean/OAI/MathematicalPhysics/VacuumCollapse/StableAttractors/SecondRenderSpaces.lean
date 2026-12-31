module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Room
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKPost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Periodic spaces in rendering

We use rooms (see `Room`) of time-periodic paths in various function spaces.
Always work in the common ambient space so it's easy to vary the regularity.

* `PC`: periodic Cᵏ paths, via `CKSpace`. Smooth post-composition, compactness.
* `Room.arc`: the corresponding room construction; inherits `Lin`, `Smooth`, `Bilin`,
  and (with loss) `Compact`.
* `HScale.box` and `HScale.cycle`: single slices and periodic paths in Hilbert scales.
  Intrinsic time derivative (`DOn`, `dot`) and extension from one period.
* Specialize for waves on the 3-torus: slices `Sbox`, `Ybox`, `Fbox` and paths
  `reel`, `traj`, `fields`, respectively.

Here periodic means periodic in time; spatial periodicity is built into the function
spaces at the end. Mainly `Render` and its subnamespaces.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
namespace Render
open Function Filter Set
open scoped Topology ContDiff

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : ℝ} {k j : ℕ}

/-- To show convergence for uniformly bounded operators at converging inputs,
test at the fixed limiting input. -/
theorem cv_apply (A : ℋ (E →L[ℝ] F)) {C} {x : ℋ E} {y z}
    (ha : Ev (‖A‖ ≤ C)) (hx : Cv x y) (hz : Cv (A y) z) : Cv (A x) z := by
  have h : Cv (A (x-y)) 0 := by
    refine squeeze_zero_norm' (ha.mono fun ha => A.le_of_opNorm_le ha (x-y)) ?_
    simpa using (hx.sub_const y).norm.const_mul C
  simpa using h.add hz

theorem based {α : Type} (hL : 0 < L) {u : ℝ → α} (hu : Periodic u L) (t : ℝ) :
    ∃ z ∈ Icc 0 L, u z = u t := by
  change u t ∈ u '' _
  simpa only [← hu.image_Icc hL 0, zero_add] using mem_range_self (f := u) t

/-! ## PC -/

variable (E) in
def perSpace (L : ℝ) (k : ℕ) : Submodule ℝ (CKSpace k (univ : Set ℝ) E) where
  carrier := {x | Periodic x.val L}
  zero_mem' _ := rfl
  add_mem' := Periodic.add
  smul_mem' _ _ h := h.smul _

/-- For positive L: the space of L-periodic Cᵏ paths in E.

A closed subspace of CK, so Banach if E is. API via `path`, not subtype coercions. -/
def PC (L : ℝ) (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(perSpace E L k)

instance : IsClosed (perSpace E L k : Set (CKSpace k (univ : Set ℝ) E)) := by
  change IsClosed {x | ∀ t, (CKSpace.eval [] (t+L)) x = (CKSpace.eval [] t) x}
  rw [ofPred_forall]
  exact isClosed_iInter fun t =>
    isClosed_eq (CKSpace.eval [] (t+L)).continuous (CKSpace.eval [] t).continuous

namespace PC
open Extensions

instance : NormedAddCommGroup (PC L k E) :=
  inferInstanceAs (NormedAddCommGroup ↥(perSpace E L k))
instance : NormedSpace ℝ (PC L k E) :=
  inferInstanceAs (NormedSpace ℝ ↥(perSpace E L k))
instance [CompleteSpace E] : CompleteSpace (PC L k E) :=
  inferInstanceAs (CompleteSpace ↥(perSpace E L k))

/-- Evaluation: `ev t x` is `x.path t`. -/
def ev (t : ℝ) : PC L k E →L[ℝ] E :=
  (CKSpace.eval [] t).comp (perSpace E L k).subtypeL

abbrev path (x : PC L k E) : ℝ → E := x.val.val

theorem ext {x y : PC L k E} (h : ∀ t, x.path t = y.path t) : x = y :=
  Subtype.ext (CKSpace.ext (fun t _ => h t))

theorem per (x : PC L k E) : Periodic x.path L := x.2

theorem smooth (x : PC L k E) : ContDiff ℝ k x.path := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact x.val.cOn t (by simp)

theorem continuous (x : PC L k E) : Continuous x.path := x.smooth.continuous

theorem norm_path (x : PC L k E) (t) : ‖x.path t‖ ≤ ‖x‖ := x.val.bound [] t

private theorem mem (t : ℝ) : t ∈ closure (interior (univ : Set ℝ)) := by simp

def lower (h : j ≤ k) : PC L k E →L[ℝ] PC L j E :=
  ((CKSpace.crop [] h .rfl).comp (perSpace E L k).subtypeL).codRestrict (perSpace E L j)
    fun x t => by
      simp only [ContinuousLinearMap.comp_apply, CKSpace.crop_val _ _ _ _ (mem _)]
      exact per x t

theorem lower_path (h : j ≤ k) (x : PC L k E) : (lower h x).path = x.path :=
  funext fun _ => CKSpace.crop_val _ _ h .rfl (by simp)

-- For differentiation we restrict firstCrop to periodic paths.

private theorem first (x : PC L (k+1) E) :
    (CKSpace.firstCrop () x.val).val = pd () x.path := funext fun t =>
  (CKSpace.crop_val x.val [()] le_rfl .rfl (mem t)).trans
    (x.val.jet_eq_pds [()] (by simp) (by simp))

theorem first_per (x : PC L (k+1) E) :
    Periodic (CKSpace.firstCrop () x.val).val L := by
  rw [first x]
  exact x.per.pd ()

/-- Time derivative. -/
def d : PC L (k+1) E →L[ℝ] PC L k E :=
  ((CKSpace.firstCrop ()).comp (perSpace E L (k+1)).subtypeL).codRestrict
    (perSpace E L k) first_per

theorem deriv (x : PC L (k+1) E) (t : ℝ) :
    HasDerivAt x.path ((d x).path t) t := by
  rw [show (d x).path = _ from first x]
  exact (x.smooth.differentiable (by simp) t).hasDerivAt

/-- Pointwise action (linear). -/
def map (A : E →L[ℝ] F) : PC L k E →L[ℝ] PC L k F :=
  ((CKSpace.map A).comp (perSpace E L k).subtypeL).codRestrict (perSpace F L k)
    fun x t => congrArg A (per x t)

theorem map_path (A : E →L[ℝ] F) (x : PC L k E) (t : ℝ) :
    (map A x).path t = A (x.path t) := rfl

def const : E →L[ℝ] PC L k E :=
  (CKSpace.const k univ).codRestrict (perSpace E L k) fun x t => by
    rw [CKSpace.val_const _ (mem _), CKSpace.val_const _ (mem _)]

theorem const_path (x : E) (t : ℝ) : (const (k := k) (L := L) x).path t = x :=
  CKSpace.val_const _ (mem t)

theorem norm_succ {x : PC L (k+1) E} {r : ℝ}
    (hb : ∀ t, ‖x.path t‖ ≤ r) (hx : ‖d x‖ ≤ r) : ‖x‖ ≤ r :=
  x.val.norm_jet_succ ((norm_nonneg _).trans hx) (fun t _ => hb t) (fun _ => hx)

variable (hL : 0 < L)
include hL

/-- Together with `smooth` and `per`, PC represents exactly the desired maps.
Jet bounds are automatic because of periodicity. -/
theorem of_smooth {f : ℝ → E} (k : ℕ) (hp : Periodic f L)
    (h : ContDiff ℝ k f) : ∃ x : PC L k E, x.path = f := by
  obtain ⟨_, hx⟩ := CBd.exists_of_pds h fun w hw => by
    have hc := (hp.pds w).compact_of_continuous hL.ne' (CBd.continuous_pds h hw)
    simpa only [forall_mem_range] using hc.isBounded.exists_norm_le
  obtain ⟨x, _, he⟩ := hx.ckBd univ
  have e : f = x.val := funext fun t => he (mem t)
  subst f
  exact ⟨⟨x, hp⟩, rfl⟩

/-! ### Convergence

For positive L we have inductive convergence tests `cv_base`,
`cv_succ`. We can test C⁰ convergence at converging times. This implies uniform
convergence thanks to periodicity (`cv_unif`, stated with "interior" only to fit
CK's convergence API).
-/

omit hL in
private theorem cv_iff {x : ℋ (PC L k E)} {y} : Cv x y ↔ Cv x.val y.val := tendsto_subtype_rng

omit hL in
theorem cv_path {x : ℋ (PC L k E)} {y} (hx : Cv x y)
    {t : ℋ ℝ} {s} (ht : Cv t s) : Cv (x.path t) (y.path s) := by
  refine cv_apply (ev t) (C := 1) (Ev.all ?_) hx (ht.post y.continuous.continuousAt)
  exact (ev t).opNorm_le_bound zero_le_one fun z => (one_mul ‖z‖).symm ▸ z.norm_path t

private theorem cv_unif {x : ℋ (PC L k E)} {y}
    (h : ∀ (t : ℋ ℝ) s, Cv t s → Cv (x.path t) (y.path s)) (ε : ℝ) (hε : 0 < ε) :
    Ev (∀ t ∈ interior univ, ‖(x-y).path t‖ ≤ ε) := by
  refine Ev.forall_iff.mpr fun t => ?_
  choose r hr he using fun (_ : Cur) => based hL (x-y).per t
  obtain ⟨s, _, hs⟩ := exists_cv_mem isCompact_Icc (Ev.all (hr _))
  have hx := ((h _ _ hs).sub (hs.post y.continuous.continuousAt)).norm
  rw [sub_self, norm_zero] at hx
  filter_upwards [hx.eventually (ge_mem_nhds hε)] with _ h'
  rw [← he]
  exact fun _ => h'

theorem cv_base {x : ℋ (PC L 0 E)} {y}
    (h : ∀ (t : ℋ ℝ) s, Cv t s → Cv (x.path t) (y.path s)) : Cv x y :=
  cv_iff.mpr (CKSpace.tendsto_jet_zero (cv_unif hL h))

theorem cv_succ {x : ℋ (PC L (k+1) E)} {y}
    (h : ∀ (t : ℋ ℝ) s, Cv t s → Cv (x.path t) (y.path s))
    (hd : Cv (d x) (d y)) : Cv x y :=
  cv_iff.mpr (CKSpace.tendsto_jet_succ (cv_unif hL h) (fun _ => cv_iff.mp hd))

omit hL

/-! ### Smooth postcomposition

We need postcomposition on PC. This is closely related to `CKSpace.cAt_post`,
but it doesn't follow immediately: that's for CK on **relatively compact** domains,
whereas here PC is a subspace on a noncompact domain. We give the argument for
PC using the same ingredients:

* pointwise application `app` (bilinear), restricted from CK;
* continuity by induction in k, chain rule `d_post`, convergence tested as above;
* differentiability and then smoothness via the derivative formula and probing
  principle, just as in CK (a little simpler with our global assumptions).
-/

variable (E F L k) in
/-- Pointwise operator application. -/
def app : PC L k (E →L[ℝ] F) →L[ℝ] PC L k E →L[ℝ] PC L k F :=
  -- Restrict CK application to the periodic subspaces
  let A := CKSpace.app (s := (univ : Set ℝ)) (k := k) (F := E) (G := F)
  let B : PC L k (E →L[ℝ] F) →ₗ[ℝ] PC L k E →ₗ[ℝ] PC L k F :=
    LinearMap.mk₂ ℝ (fun f x => (⟨CKSpace.app f.val x.val, fun t => by
      rw [CKSpace.app_val _ _ (mem _), CKSpace.app_val _ _ (mem _)]
      exact congrArg₂ (fun (a : E →L[ℝ] F) y => a y) (f.per t) (x.per t)⟩ : PC L k F))
      (fun _ _ _ => Subtype.ext (A.map_add₂ _ _ _))
      (fun _ _ _ => Subtype.ext (A.map_smul₂ _ _ _))
      (fun _ _ _ => Subtype.ext ((A _).map_add _ _))
      (fun _ _ _ => Subtype.ext ((A _).map_smul _ _))
  B.mkContinuous₂ ‖A‖ (fun f x => A.le_opNorm₂ f.val x.val)

theorem app_path (f : PC L k (E →L[ℝ] F)) (x : PC L k E) (t) :
    (app E F L k f x).path t = (f.path t) (x.path t) :=
  CKSpace.app_val _ _ (mem _)

/-- Pointwise action (nonlinear); use for smooth f with L positive (`post_path`). -/
def post (f : E → F) (x : PC L k E) : PC L k F :=
  Classical.epsilon fun y => y.path = f ∘ x.path

section
variable {f : E → F} (hf : ContDiff ℝ ∞ f)
include hL hf

theorem post_path (x : PC L k E) (t) : (post f x).path t = f (x.path t) :=
  congrFun (Classical.epsilon_spec
    (of_smooth hL k (x.per.comp f) ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).comp x.smooth))) t

theorem d_post (x : PC L (k+1) E) :
    d (post f x) = app E F L k (post (fderiv ℝ f) (lower (Nat.le_succ _) x)) (d x) := by
  refine ext fun t => ((post f x).deriv t).unique ?_
  rw [app_path, post_path hL (hf.fderiv_right (by simp)), lower_path, funext (post_path hL hf x)]
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (x.deriv t)

private theorem cv_post_path {x : ℋ (PC L k E)} {y} (hx : Cv x y)
    (t : ℋ ℝ) (s) (ht : Cv t s) :
    Cv ((post f x).path t) ((post f y).path s) := by
  simp only [post_path hL hf]
  exact (cv_path hx ht).post hf.continuous.continuousAt

private theorem cv_post {x : ℋ (PC L k E)} {y} (hx : Cv x y) : Cv (post f x) (post f y) := by
  induction k generalizing F with
  | zero => exact cv_base hL (cv_post_path hL hf hx)
  | succ k ih =>
    refine cv_succ hL (cv_post_path hL hf hx) ?_
    simp only [d_post hL hf]
    have h := ih (hf.fderiv_right (by simp))
      (hx.post (lower (Nat.le_succ _)).continuous.continuousAt)
    exact (Cv.post (h.prodMk_nhds (hx.post d.continuous.continuousAt))
      (app E F L k).continuous₂.continuousAt :)

theorem post_cont : Continuous (post (L := L) (k := k) f) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_of_follows fun _ => cv_post hL hf

variable [CompleteSpace F]

/-- Derivative of the postcomposition operator on PC.

On a variation y, simply apply the derivative of f pointwise. As a map in x,
this derivative is in turn postcomposition followed by a CLM. -/
theorem post_hasDeriv (x : PC L k E) :
    HasFDerivAt (post f) (app E F L k (post (fderiv ℝ f) x)) x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine hasFDerivAt_of_probes (D := fun y => app E F L k (post (fderiv ℝ f) y)) ev
    (fun _ _ h => ext h)
    (Eventually.of_forall fun _ => ((app E F L k).continuous.comp (post_cont hL hd)).continuousAt)
    (Eventually.of_forall fun y t => ?_)
  -- Probe by evaluation. The derivative formula is just pointwise after evaluation.
  have e : (ev t).comp (app E F L k (post (fderiv ℝ f) y)) =
      (fderiv ℝ f (ev t y)).comp (ev t) := by
    apply ContinuousLinearMap.ext
    intro z
    change (app E F L k _ z).path t = _
    rw [app_path, post_path hL hd]
    rfl
  rw [e]
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp y (ev t).hasFDerivAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun z => post_path hL hf z t)

theorem post_smooth : ContDiff ℝ ∞ (post (L := L) (k := k) f) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing F with
  | zero => simpa using post_cont (k := k) hL hf
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, (app E F L k).contDiff.comp (ih (hf.fderiv_right (by simp))), post_hasDeriv hL hf⟩

end
end PC

/-! ### Compactness

A compact linear operator acts compactly from periodic Cᵏ to periodic Cʲ for
strictly lower order j. For j zero, restrict isometrically to a period and
use Arzelà–Ascoli; pointwise precompactness comes from the compact operator,
uniform Lipschitz bound from the spare derivative. Then induct: precompactness
in PC at the next order follows from precompactness of both paths and their
derivatives at the previous order, via closed embedding (using completeness
of the target).
-/

namespace PC

open BoundedContinuousFunction in
private theorem base_compact [CompleteSpace E] (hL : 0 < L) {s : Set (PC L 0 E)}
    {K : Set E} (hc : IsCompact K) (M : NNReal)
    (hs : ∀ x ∈ s, (∀ t, x.path t ∈ K) ∧ LipschitzWith M x.path) :
    IsCompact (closure s) := by
  let J : PC L 0 E → (Icc 0 L →ᵇ E) :=
    fun x => mkOfCompact ⟨fun t => x.path t, x.continuous.comp continuous_subtype_val⟩
  have hJ : Isometry J := by
    refine isometry_iff_dist_eq.mpr fun x y => le_antisymm ?_ ?_
    · exact (dist_le dist_nonneg).mpr fun t => x.val.dist_jet_le _ [] t
    rw [dist_eq_norm x]
    refine (x-y).val.norm_le_of_interior dist_nonneg ?_
    intro w hw t _
    simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff] at hw
    subst w
    obtain ⟨r, hr, eq⟩ := based hL (x-y).per t
    change ‖(x-y).path t‖ ≤ _
    rw [← eq]
    exact (dist_eq_norm ..).symm.trans_le (dist_coe_le_dist (f := J x) (g := J y) ⟨r, hr⟩)
  have him : IsCompact (closure (J '' s)) := by
    refine arzela_ascoli K hc _ ?_ ?_
    · rintro _ t ⟨x, hx, rfl⟩
      exact (hs x hx).1 t
    refine (LipschitzWith.uniformEquicontinuous _ M ?_).equicontinuous
    rintro ⟨_, x, hx, rfl⟩
    exact (hs x hx).2.restrict _
  exact (hJ.isClosedEmbedding.isCompact_preimage him).closure_of_subset
    fun _ hx => subset_closure (mem_image_of_mem J hx)

private theorem succ_compact [CompleteSpace E] (s : Set (PC L (j+1) E))
    (hl : IsCompact (closure (lower (Nat.le_succ _) '' s)))
    (hd : IsCompact (closure (d '' s))) : IsCompact (closure s) := by
  let J : PC L (j+1) E →L[ℝ] _ := (lower (Nat.le_succ _)).prod d
  have hJ : AntilipschitzWith 1 J := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul, Prod.norm_def]
    refine norm_succ (fun t => ?_) (le_max_right ..)
    rw [← lower_path (Nat.le_succ _)]
    exact ((lower (Nat.le_succ _) (x-y)).norm_path t).trans (le_max_left ..)
  have he := hJ.isClosedEmbedding J.uniformContinuous
  refine (he.isCompact_preimage (hl.prod hd)).closure_of_subset fun x hx => ?_
  exact ⟨subset_closure ⟨_, hx, rfl⟩, subset_closure ⟨_, hx, rfl⟩⟩

theorem d_norm (x : PC L (k+1) E) : ‖d x‖ ≤ ‖x‖ :=
  ((CKSpace.crop [()] le_rfl .rfl).le_opNorm x.val).trans
    (mul_le_of_le_one_left (norm_nonneg _) (CKSpace.norm_crop ..))

open scoped NNReal in
/-- For the induction, phrase in terms of a subset of PC such that each x is
the pointwise image under A of some y in the higher-order unit ball. -/
private theorem image_compact (hL : 0 < L) [CompleteSpace F] (h : j < k)
    (A : E →L[ℝ] F) (hc : IsCompactOperator A)
    (s : Set (PC L j F)) (hs : ∀ x ∈ s, ∃ y : PC L k E, ‖y‖ < 1 ∧ x.path = A ∘ y.path) :
    IsCompact (closure s) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ k =>
      refine base_compact hL (hc.isCompact_closure_image_ball 1) (‖A‖₊ * 1) fun x hx => ?_
      obtain ⟨y, hy, e⟩ := hs x hx
      rw [e]
      constructor
      · exact fun t => subset_closure
          ⟨_, mem_ball_zero_iff.mpr ((y.norm_path t).trans_lt hy), rfl⟩
      refine A.lipschitzWith.comp <| lipschitzWith_of_nnnorm_deriv_le
        (fun t => (y.deriv t).differentiableAt) fun t => ?_
      rw [(y.deriv t).deriv]
      exact NNReal.coe_le_coe.mp (((d y).norm_path t).trans ((d_norm y).trans hy.le))
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      refine succ_compact _ (ih (k := k+1) (by omega) _ ?_) (ih (k := k) (by omega) _ ?_)
      · rintro _ ⟨x, hx, rfl⟩
        rw [lower_path]
        exact hs x hx
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := hs x hx
      refine ⟨d y, (d_norm y).trans_lt hy, funext fun t => (x.deriv t).unique ?_⟩
      rw [e]
      exact A.hasFDerivAt.comp_hasDerivAt _ (y.deriv t)

/-- A compact linear operator induces a compact operator on PC with loss. -/
theorem lift_compact (hL : 0 < L) [CompleteSpace F] (h : j < k)
    (A : E →L[ℝ] F) (hc : IsCompactOperator A) :
    IsCompactOperator ((lower (L := L) h.le).comp (map A)) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball _ zero_lt_one).mpr
    (image_compact hL h A hc _ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, mem_ball_zero_iff.mp hx, lower_path h.le (map A x)⟩

end PC

/-! ## Arcs -/

namespace Room

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {X : Room V} {Y : Room W}

/-- Periodic Cᵏ paths in a room. -/
def arc (X : Room V) (L : ℝ) (k : ℕ) : Room (ℝ → V) where
  B := PC L k X.B
  val := LinearMap.pi fun t => X.val.comp (PC.ev t).toLinearMap
  inj := fun _ _ h => PC.ext fun t => X.inj (congrFun h t)

instance [CompleteSpace X.B] : CompleteSpace (X.arc L k).B :=
  inferInstanceAs (CompleteSpace (PC L k X.B))

variable (X L k)

theorem time (t : ℝ) : (X.arc L k).Lin X (fun u => u t) :=
  ⟨PC.ev t, fun _ => rfl⟩

theorem shorter (h : j ≤ k) : (X.arc L k).Lin (X.arc L j) (fun u => u) :=
  ⟨PC.lower h, fun x => funext fun t => congrArg X.val (congrFun (PC.lower_path h x) t)⟩

variable {X} {f : V → W}

theorem Lin.arc (h : X.Lin Y f) :
    (X.arc L k).Lin (Y.arc L k) (fun u t => f (u t)) :=
  ⟨PC.map h.clm, fun _ => funext fun _ => h.val _⟩

variable (X Y) in
theorem pair_arc :
    ((X.arc L k).prod (Y.arc L k)).Lin ((X.prod Y).arc L k)
      (fun u t => (u.1 t, u.2 t)) := by
  let i := (X.refl.pair (X.lin_zero Y)).arc L k
  let j := ((Y.lin_zero X).pair Y.refl).arc L k
  refine (((fst _ _).trans i).add ((snd _ _).trans j)).congr fun _ _ => ?_
  funext; simp

variable {L}

/-- Smooth operators act smoothly on periodic paths. -/
theorem Smooth.arc [CompleteSpace Y.B] (hL : 0 < L)
    {df} (h : X.Smooth Y f df) :
    (X.arc L k).Smooth (Y.arc L k) (fun u t => f (u t)) (fun u v t => df (u t) (v t)) := by
  obtain ⟨A, ha, he, hd⟩ := h
  refine ⟨PC.post A, PC.post_smooth hL ha,
    fun x => funext fun t => (congrArg Y.val (PC.post_path hL ha x t)).trans (he _),
    fun x y => funext fun t => ?_⟩
  change Y.val (PC.path (fderiv ℝ (PC.post A) x y) t) = _
  erw [(PC.post_hasDeriv hL ha x).fderiv, PC.app_path,
    PC.post_path hL (ha.fderiv_right (by simp))]
  exact hd _ _

theorem Bilin.arc {U : Type} [AddCommGroup U] [Module ℝ U] {Z : Room U}
    {b : V → W → U} (h : X.Bilin Y Z b) (L : ℝ) (k : ℕ) :
    (X.arc L k).Bilin (Y.arc L k) (Z.arc L k) (fun u v t => b (u t) (v t)) := by
  obtain ⟨B, hb⟩ := h
  exact ⟨(PC.app Y.B Z.B L k).comp (PC.map B), fun x y => funext fun t =>
    (congrArg Z.val (PC.app_path (PC.map B x) y t)).trans (hb _ _)⟩

variable {k} {u v : ℝ → V} {w z : ℋ (ℝ → V)}

theorem arc_slope (x : (X.arc L (k+1)).B) (t) :
    X.Slope ((X.arc L (k+1)).val x) ((X.arc L k).val (PC.d x) t) t :=
  ⟨_, _, PC.deriv x t, Eventually.of_forall fun _ => rfl, rfl⟩

namespace Has

theorem slice (h : (X.arc L k).Has u) (t) : X.Has (u t) := (X.time L k t).has h

theorem per (h : (X.arc L k).Has u) : Periodic u L := by
  obtain ⟨x, rfl⟩ := h
  exact fun t => congrArg X.val (PC.per x t)

theorem path (h : (X.arc L k).Has u) (t) :
    PC.path ((X.arc L k).pack u) t = X.pack (u t) :=
  X.inj ((congrFun h.val t).trans (h.slice t).val.symm)

theorem of_smooth (hL : 0 < L) (hp : Periodic u L)
    (h : ∀ t, X.Has (u t)) (hc : ContDiff ℝ k fun t => X.pack (u t)) :
    (X.arc L k).Has u := by
  obtain ⟨x, he⟩ := PC.of_smooth hL k (hp.comp X.pack) hc
  exact ⟨x, funext fun t => (congrArg X.val (congrFun he t)).trans (h t).val⟩

theorem base (hL : 0 < L) (hp : Periodic u L)
    (h : ∀ t, X.Has (u t)) (hc : Continuous fun t => X.pack (u t)) :
    (X.arc L 0).Has u :=
  of_smooth hL hp h (by simpa only [Nat.cast_zero, contDiff_zero])

theorem step (hL : 0 < L) (hu : (X.arc L 0).Has u) (hv : (X.arc L k).Has v)
    (hd : ∀ t, X.Slope u (v t) t) :
    (X.arc L (k+1)).Has u := by
  refine of_smooth hL hu.per hu.slice ?_
  rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun t => (hd t).pack.deriv)]
  refine ⟨fun t => (hd t).pack.differentiableAt, by simp, ?_⟩
  rw [← funext hv.path]
  exact PC.smooth _

theorem d_pack (hu : (X.arc L (k+1)).Has u) (hv : (X.arc L k).Has v)
    (hd : ∀ t, X.Slope u (v t) t) :
    PC.d ((X.arc L (k+1)).pack u) = (X.arc L k).pack v := by
  refine PC.ext fun t => (PC.deriv _ t).unique ?_
  rw [funext hu.path, hv.path]
  exact (hd t).pack

end Has

namespace Con

theorem slice (h : (X.arc L k).Con w u) {t : ℋ ℝ} {s} (ht : Cv t s) :
    X.Con (w t) (u s) :=
  X.con_intro (PC.cv_path h.cv ht)
    (by evt [h.val] with hv; exact congrFun hv _) (congrFun h.has.val _)

private theorem cv_path (heu : (X.arc L k).Has u) (hew : Ev ((X.arc L k).Has w))
    (h : ∀ (t : ℋ ℝ) s, Cv t s → X.Con (w t) (u s)) (t : ℋ ℝ) (s) (ht : Cv t s) :
    Cv (PC.path ((X.arc L k).pack w) t) (PC.path ((X.arc L k).pack u) s) := by
  rw [heu.path]
  exact (h _ _ ht).cv.congr_ev (by evt [hew] with h; exact (h.path _).symm)

theorem base (hL : 0 < L) (hu : (X.arc L 0).Has u) (hw : Ev ((X.arc L 0).Has w))
    (h : ∀ (t : ℋ ℝ) s, Cv t s → X.Con (w t) (u s)) : (X.arc L 0).Con w u :=
  ⟨hu, hw, PC.cv_base hL (cv_path hu hw h)⟩

theorem step (hL : 0 < L) (h : (X.arc L 0).Con w u) (hz : (X.arc L k).Con z v)
    (hd : Ev (∀ t, X.Slope w (z t) t))
    (hd' : ∀ t, X.Slope u (v t) t) :
    (X.arc L (k+1)).Con w u := by
  have hu := h.has.step hL hz.has hd'
  have hw : Ev ((X.arc L (k+1)).Has w) := by
    evt [h.ev, hz.ev, hd] with h hz hd; exact h.step hL hz hd
  refine ⟨hu, hw, PC.cv_succ hL (cv_path hu hw (fun _ _ ht => h.slice ht)) ?_⟩
  rw [hu.d_pack hz.has hd']
  refine hz.cv.congr_ev ?_
  evt [hw, hz.ev, hd] with h hz hd
  exact (h.d_pack hz hd).symm

end Con

theorem Compact.arc [CompleteSpace Y.B] (hL : 0 < L) (h : j < k) (hc : X.Compact Y f) :
    (X.arc L k).Compact (Y.arc L j) (fun u t => f (u t)) := by
  obtain ⟨A, ha, he⟩ := hc
  exact ⟨_, PC.lift_compact hL h A ha, fun x => funext fun t =>
    (congrArg Y.val (congrFun (PC.lower_path h.le (PC.map A x)) t)).trans (he _)⟩

end Render.Room
end

/-! ## Cycles -/

open Set Filter
open Render

namespace HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {S : HScale E} {L s r : ℝ} {k j : ℕ} {I : Set ℝ}

/-- One space of the scale as a room. -/
abbrev box (S : HScale E) (s : ℝ) : Room E where
  B := S.Space s
  val := ⟨⟨Space.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  inj := fun _ _ => Space.ext

/-- Time-periodic paths in a Hilbert scale. Parameters:
period L, number k of continuous time derivatives, regularity level s. -/
abbrev cycle (S : HScale E) (L : ℝ) (k : ℕ) (s : ℝ) := (S.box s).arc L k

theorem box_lower (S : HScale E) (hrs : r ≤ s) :
    (S.box s).Lin (S.box r) (fun u => u) :=
  ⟨(S.incl hrs).restrictScalars ℝ, fun _ => rfl⟩

theorem cycle_lower (S : HScale E) (L : ℝ) (h : j ≤ k) (hrs : r ≤ s) :
    (S.cycle L k s).Lin (S.cycle L j r) (fun u => u) :=
  ((S.box_lower hrs).arc L k).trans ((S.box r).shorter L k h)

theorem box_compact (S : HScale E) (hp : S.Proper) (hrs : r < s) :
    (S.box s).Compact (S.box r) (fun u => u) :=
  ⟨(S.incl hrs.le).restrictScalars ℝ, hp.compact_incl hrs, fun _ => rfl⟩

theorem cycle_compact (S : HScale E) (hp : S.Proper) (hL : 0 < L) (h : j < k) (hrs : r < s) :
    (S.cycle L k s).Compact (S.cycle L j r) (fun u => u) :=
  Room.Compact.arc hL h (S.box_compact hp hrs)

variable {u v : ℝ → E}

/-- v gives the derivative of u on I, coefficientwise.
Gives a strong derivative in a scale space with appropriate continuity (see `box_deriv`). -/
def DOn (S : HScale E) (u v : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ i, ∀ t ∈ I, HasDerivWithinAt (fun z => S.read (u z) i) (S.read (v t) i) I t

/-- Time derivative, independent of level. At positive time order in `cycle` it takes values
in the space at one less time order, does indeed give the derivative (see `Has.dOn`), and
acts as a bounded linear map (`cycle_dot`). -/
def dot (S : HScale E) (u : ℝ → E) : ℝ → E :=
  Classical.epsilon fun v => S.DOn u v univ

theorem DOn.dot (h : S.DOn u v univ) : S.dot u = v :=
  have d : S.DOn u (S.dot u) univ := Classical.epsilon_spec (p := fun v => S.DOn u v univ) ⟨_, h⟩
  funext fun t => S.read_injective (funext fun i =>
    (hasDerivWithinAt_univ.mp (d i t trivial)).unique
      (hasDerivWithinAt_univ.mp (h i t trivial)))

theorem box_has {x} : (S.box s).Has x ↔ S.Has s x :=
  ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

private theorem Has.box_pack {x} (h : S.Has s x) : (S.box s).pack x = S.pack s x :=
  Space.ext ((box_has.mpr h).val.trans h.pack_val.symm)

theorem ContOn.box_continuous (h : S.ContOn s u I) :
    ContinuousOn (fun t => (S.box s).pack (u t)) I :=
  h.pack.congr fun _ ht => (h.has ht).box_pack

theorem DOn.prim (hd : S.DOn u v I) (ho : I.OrdConnected) (hv : S.ContOn s v I) :
    S.Prim u v I := S.prim_of_deriv ho hv.read hd

theorem DOn.box_deriv (h : S.DOn u v I) (ho : I.OrdConnected)
    (hu : S.ContOn s u I) (hv : S.ContOn s v I) {t} (ht : t ∈ I) :
    HasDerivWithinAt (fun t => (S.box s).pack (u t)) ((S.box s).pack (v t)) I t := by
  rw [(hv.has ht).box_pack]
  exact ((h.prim ho hv).deriv hv ho ht (hu.has ht)).congr
    (fun _ ht => (hu.has ht).box_pack) (hu.has ht).box_pack

theorem dOn_val {x y : ℝ → S.Space s} (h : ∀ t ∈ I, HasDerivWithinAt x (y t) I t) :
    S.DOn (fun t => (x t).val) (fun t => (y t).val) I :=
  fun i t ht => ((S.coord s i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

theorem DOn.mono (hd : S.DOn u v I) {J : Set ℝ} (h : J ⊆ I) : S.DOn u v J :=
  fun i t ht => (hd i t (h ht)).mono h

theorem DOn.congr (hd : S.DOn u v I) {u' v'} (hu : EqOn u' u I) (hv : EqOn v' v I) :
    S.DOn u' v' I := by
  intro i t ht
  rw [hv ht]
  exact (hd i t ht).congr (fun _ hs => by rw [hu hs]) (by rw [hu ht])

theorem Prim.dOn (hd : S.Prim u v I) (ho : I.OrdConnected)
    (hu : S.ContOn s u I) (hv : S.ContOn s v I) : S.DOn u v I :=
  (dOn_val (fun _ ht => hd.deriv hv ho ht (hu.has ht))).congr
    (fun _ ht => (hu.has ht).pack_val.symm) (fun _ ht => (hv.has ht).pack_val.symm)

end HScale

namespace Render.Room
open HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {S : HScale E} {L s r : ℝ} {k j : ℕ}
    {u v : ℝ → E} {w z : ℋ (ℝ → E)}

theorem slope_cont (h : ∀ t, ∃ a, (S.box s).Slope u a t) :
    S.ContOn s u univ := by
  choose a ha using h
  have hc := continuous_iff_continuousAt.mpr fun t => (ha t).pack.continuousAt
  exact (contOn_val_iff.mpr hc.continuousOn).congr (fun t _ => (ha t).here.val.symm)

theorem slope_dOn (h : ∀ t, (S.box s).Slope u (v t) t) :
    S.DOn u v univ :=
  (dOn_val (fun t _ => (h t).pack.hasDerivWithinAt)).congr
    (fun t _ => (h t).here.val.symm) (fun t _ => (h t).has.val.symm)

theorem Has.lower (h : (S.cycle L k s).Has u) (hj : j ≤ k) (hr : r ≤ s) :
    (S.cycle L j r).Has u :=
  (S.cycle_lower _ hj hr).has h

theorem Con.lower (h : (S.cycle L k s).Con w u) (hj : j ≤ k) (hr : r ≤ s) :
    (S.cycle L j r).Con w u :=
  (S.cycle_lower _ hj hr).con h

theorem Has.cont (h : (S.cycle L k s).Has u) : S.ContOn s u univ := by
  obtain ⟨x, rfl⟩ := h
  exact contOn_val_iff.mpr (PC.continuous x).continuousOn

theorem has_cycle (hL : 0 < L) (hp : Function.Periodic u L) (hc : S.ContOn s u univ) :
    (S.cycle L 0 s).Has u :=
  .base hL hp (fun _ => box_has.mpr (hc.has (mem_univ _))) (continuousOn_univ.mp hc.box_continuous)

theorem dot_val (x : (S.cycle L (k+1) s).B) :
    S.dot ((S.cycle L (k+1) s).val x) = (S.cycle L k s).val (PC.d x) :=
  (slope_dOn (arc_slope x)).dot

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.cycle_dot (S : HScale E) (L : ℝ) (k : ℕ) (s : ℝ) :
    (S.cycle L (k+1) s).Lin (S.cycle L k s) S.dot :=
  ⟨PC.d, fun x => (dot_val x).symm⟩

theorem Has.slope (h : (S.cycle L (k+1) s).Has u) : ∀ t, (S.box s).Slope u (S.dot u t) t := by
  obtain ⟨x, rfl⟩ := h
  rw [dot_val]
  exact arc_slope x

theorem Has.dOn (h : (S.cycle L (k+1) s).Has u) : S.DOn u (S.dot u) univ :=
  slope_dOn h.slope

theorem Has.dot (h : (S.cycle L (k+1) s).Has u) : (S.cycle L k s).Has (S.dot u) :=
  (S.cycle_dot ..).has h

private theorem diff_on (hu : (S.cycle L 0 s).Has u)
    (hd : S.DOn u v univ) (hv : (S.cycle L k s).Has v) (t : ℝ) :
    (S.box s).Slope u (v t) t :=
  ⟨_, _, hasDerivWithinAt_univ.mp (hd.box_deriv ordConnected_univ hu.cont hv.cont (mem_univ _)),
    Eventually.of_forall fun t => (hu.slice t).val, (hv.slice t).val⟩

/-- To gain time regularity for u, exhibit a coefficientwise derivative with the
required regularity. -/
theorem Has.succ (hL : 0 < L) (hu : (S.cycle L 0 s).Has u)
    (hd : S.DOn u v univ) (hv : (S.cycle L k s).Has v) :
    (S.cycle L (k+1) s).Has u :=
  hu.step hL hv (diff_on hu hd hv)

/-- Convergence at the next level given convergence for the derivatives. -/
theorem Con.succ (hL : 0 < L) (hu : (S.cycle L 0 s).Con w u)
    (hd : Ev (S.DOn w z univ)) (hd₀ : S.DOn u v univ)
    (hv : (S.cycle L k s).Con z v) :
    (S.cycle L (k+1) s).Con w u :=
  hu.step hL hv (by evt [hu.ev, hd, hv.ev] with hu hd hv; exact diff_on hu hd hv)
    (diff_on hu.has hd₀ hv.has)

variable {F : Type} [AddCommGroup F] [Module ℂ F] {T : HScale F} {I : Set ℝ} {f : E → F}

theorem box_re (S : HScale E) (s : ℝ) : (S.box s).Lin (S.box s) S.re :=
  ⟨S.reCLM s, fun _ => rfl⟩

theorem Lin.hscale (hf : (S.box s).Lin (T.box r) f) {x}
    (hx : S.Has s x) : T.Has r (f x) :=
  box_has.mp (hf.has (box_has.mpr hx))

theorem Lin.cont (hf : (S.box s).Lin (T.box r) f)
    (hu : S.ContOn s u I) : T.ContOn r (fun t => f (u t)) I :=
  (contOn_val_iff.mpr (hf.clm.continuous.comp_continuousOn hu.box_continuous)).congr
    (fun _ ht => (hf.val_pack (box_has.mpr (hu.has ht))).symm)

theorem Lin.dOn (hf : (S.box s).Lin (T.box r) f) (ho : I.OrdConnected)
    (hd : S.DOn u v I) (hu : S.ContOn s u I) (hv : S.ContOn s v I) :
    T.DOn (fun t => f (u t)) (fun t => f (v t)) I :=
  (dOn_val (fun t ht => hf.clm.hasFDerivAt.comp_hasDerivWithinAt t
    (hd.box_deriv ho hu hv ht))).congr
    (fun _ ht => (hf.val_pack (box_has.mpr (hu.has ht))).symm)
    (fun _ ht => (hf.val_pack (box_has.mpr (hv.has ht))).symm)

theorem box_con_zero (x : ℋ E) :
    (S.box s).Con x 0 ↔ Ev (S.Has s x) ∧ Cv (S.norm s x) 0 := by
  simp only [← box_has]
  constructor
  · intro h
    refine ⟨h.ev, ?_⟩
    have hh := h.cv.norm
    rw [pack_zero, _root_.norm_zero] at hh
    exact Cv.congr_ev hh (by evt [h.val] with e; exact congrArg (S.norm s) e)
  · rintro ⟨he, h⟩
    refine ⟨has_zero _, he, ?_⟩
    rw [pack_zero]
    exact squeeze_zero_norm' (by
      filter_upwards [he] with _ he; exact (congrArg (S.norm s) he.val).le) h

end Render.Room

/-! ## Extension from one period -/

namespace Render
open Function

variable {α : Type} {L : ℝ}

theorem exists_periodic (hL : 0 < L) (u : ℝ → α) (h : u L = u 0) :
    ∃ v : ℝ → α, Periodic v L ∧ EqOn v u (Icc 0 L) := by
  let v t := u (toIcoMod hL 0 t)
  have hp : Periodic v L := fun t => congrArg u (toIcoMod_add_right _ _ _)
  have he : EqOn v u (Ico 0 L) := fun t ht => congrArg u (by
    rw [toIcoMod_eq_self]
    simpa using ht)
  refine ⟨v, hp, fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | hlt
  · simpa using (hp 0).trans ((he ⟨le_rfl, hL⟩).trans h.symm)
  exact he ⟨ht.1, hlt⟩

-- Glue periodic regularity across the endpoints. Each t has a neighborhood covered by two
-- translates, both containing t (one for the right neighborhood, one for the left).

private def slab (L : ℝ) (n : ℤ) := (· + n • L) ⁻¹' Icc 0 L

open scoped Topology in
private theorem cov (hL : 0 < L) (t : ℝ) :
    ∃ m n, t ∈ slab L m ∧ t ∈ slab L n ∧ slab L m ∪ slab L n ∈ 𝓝 t := by
  obtain ⟨m, ⟨hl, hr⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hL t 0
  obtain ⟨n, ⟨hl', hr'⟩, _⟩ := existsUnique_add_zsmul_mem_Ioc hL t 0
  rw [zero_add] at hr hr'
  refine ⟨m, n, ⟨hl, hr.le⟩, ⟨hl'.le, hr'⟩, ?_⟩
  filter_upwards [(continuousAt_id.add_const (m • L)).eventually (ge_mem_nhds hr),
    (continuousAt_id.add_const (n • L)).eventually (le_mem_nhds hl')] with y hr hl'
  rcases le_total t y with h | h
  · exact .inl ⟨hl.trans (add_le_add_left h _), hr⟩
  · exact .inr ⟨hl', (add_le_add_left h _).trans hr'⟩

theorem per_cont [TopologicalSpace α] (hL : 0 < L) {u : ℝ → α} (hp : Periodic u L)
    (h : ContinuousOn u (Icc 0 L)) : Continuous u := by
  have hh (n : ℤ) : ContinuousOn u (slab L n) := by
    have hc := h.comp (continuous_id.add_const (n • L)).continuousOn
      (show MapsTo _ (slab L n) _ from fun _ ht => ht)
    exact hc.congr fun t _ => (hp.zsmul n t).symm
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨m, n, hm, hn, h⟩ := cov hL t
  exact ((hh m t hm).union (hh n t hn)).continuousAt h

theorem per_d [NormedAddCommGroup α] [NormedSpace ℝ α] (hL : 0 < L)
    {u v : ℝ → α} (hu : Periodic u L) (hv : Periodic v L)
    (h : ∀ t ∈ Icc 0 L, HasDerivWithinAt u (v t) (Icc 0 L) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have hh (n : ℤ) (ht : t ∈ slab L n) : HasDerivWithinAt u (v t) (slab L n) t := by
    have d := (h _ ht).scomp t (h := (· + n • L))
      ((hasDerivAt_id' t).add_const _).hasDerivWithinAt
      (show MapsTo _ (slab L n) _ from fun _ ht => ht)
    rw [one_smul, hv.zsmul n t] at d
    exact d.congr (fun y _ => (hu.zsmul n y).symm) (hu.zsmul n t).symm
  obtain ⟨m, n, hm, hn, h⟩ := cov hL t
  exact ((hh m hm).union (hh n hn)).hasDerivAt h

open HScale

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E} {s : ℝ}

theorem dOn_univ (hL : 0 < L)
    {u v : ℝ → E} (hu : Periodic u L) (hv : Periodic v L)
    (h : S.DOn u v (Icc 0 L)) : S.DOn u v univ :=
  fun i t _ =>
    (per_d hL (hu.comp fun x => S.read x i) (hv.comp fun x => S.read x i) (h i) t).hasDerivWithinAt

theorem has_cycle_Icc (hL : 0 < L) {u : ℝ → E} (hu : Periodic u L) (hc : S.ContOn s u (Icc 0 L)) :
    (S.cycle L 0 s).Has u :=
  .base hL hu (fun t => by
    obtain ⟨_, hz, e⟩ := based hL hu t
    rw [← e]
    exact box_has.mpr (hc.has hz))
    (per_cont hL (hu.comp (S.box s).pack) hc.box_continuous)

/-- Convergence to zero at time order zero; test smallness on the period. -/
theorem con_cycle_Icc (hL : 0 < L) {w : ℋ (ℝ → E)}
    (hw : Ev ((S.cycle L 0 s).Has w))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Cv (S.norm s (w t)) 0) :
    (S.cycle L 0 s).Con w 0 := by
  refine .base hL (Room.has_zero _) hw (fun t _ _ => (Room.box_con_zero _).mpr ⟨?_, ?_⟩)
  · evt [hw]; exact box_has.mp (hw.slice _)
  have he : Ev (∃ z ∈ Icc 0 L, w z = w t) := by
    evt [hw]; exact based hL hw.per t
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp he
  exact (h _ (Ev.and_iff.mp hz).1).congr_ev (by evt [hz]; rw [hz.2])

end Render

/-! ## Applications to waves and fields

Use torus distributions even for real waves modulo the exterior. The linear wave step will
bake real-part projection and universal extension into the solver itself, so it is simpler
to use spaces unconstrained by these projections. See `Packet`.
-/

namespace Render
open Torus Wave

/-- Single slice: a raw Fourier distribution per component. -/
abbrev Strip (ι : Type) := ι → D 3
/-- A strip for each time. -/
abbrev Reel (ι : Type) := ℝ → Strip ι

variable {ι : Type} [Fintype ι]

/-- Single slice in Hˢ. -/
abbrev Sbox (s : ℝ) := (Wave.Acc ι).box s
/-- Wave state in Hˢ × Hˢ⁻¹. -/
abbrev Ybox (s : ℝ) := (Y ι).box s

/-- The displacement/force space at spatial level s and time order k. -/
abbrev reel (L : ℝ) (k : ℕ) (s : ℝ) := (Wave.Acc ι).cycle L k s

/-- Periodic trajectory of wave states at spatial level s and time order k. -/
abbrev traj (L : ℝ) (k : ℕ) (s : ℝ) := (Y ι).cycle L k s

abbrev dot : Reel ι → Reel ι := (Wave.Acc ι).dot

/-- Pair with time derivative to get wave states. -/
def duo (u : Reel ι) (t : ℝ) : State ι := (u t, dot u t)

/-- Spatial field, as an actual function (see `Torus.Has`, `Torus.Fld`). -/
abbrev Fbox (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) :
    Room (X 3 → E) where
  B := Fld 3 s E
  val := Fld.valLinear
  inj := Fld.val_injective

/-- Periodic path of fields at spatial level s and time order k. -/
abbrev fields (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (k : ℕ) (s : ℝ) := (Fbox E s).arc L k

variable {L s r : ℝ} {k j : ℕ}
variable (ι)
theorem Yfst (s : ℝ) : (Ybox (ι := ι) s).Lin (Sbox s) Prod.fst :=
  ⟨Y.fst.restrictScalars ℝ, fun _ => rfl⟩

theorem Ysnd (s : ℝ) : (Ybox (ι := ι) s).Lin (Sbox (s-1)) Prod.snd :=
  ⟨Y.snd.restrictScalars ℝ, fun _ => rfl⟩

theorem Ypair (h : s-1 ≤ r) : ((Sbox s).prod (Sbox r)).Lin (Ybox (ι := ι) s) (fun x => x) :=
  ⟨(Y.pair h).restrictScalars ℝ, fun _ => rfl⟩

theorem cycle_pair (L : ℝ) (k : ℕ) (h : s-1 ≤ r) :
    ((reel L k s).prod (reel L k r)).Lin (traj (ι := ι) L k s)
      (fun x t => (x.1 t, x.2 t)) :=
  (Room.pair_arc _ _ _ _).trans ((Ypair ι h).arc L k)

theorem lin_duo (L : ℝ) (k : ℕ) (s : ℝ) :
    (reel L (k+1) s).Lin (traj (ι := ι) L k s) duo :=
  (((Wave.Acc ι).cycle_lower L (Nat.le_succ _) le_rfl).pair ((Wave.Acc ι).cycle_dot L k s)).trans
    (cycle_pair _ _ _ (sub_le_self _ zero_le_one))

theorem compact_reel (hL : 0 < L) (hk : j < k) (hr : r < s) :
    (reel L k s).Compact (reel (ι := ι) L j r) (fun u => u) :=
  (Wave.Acc ι).cycle_compact ((proper_tor _).pi _) hL hk hr

theorem embed3 (h : 2 ≤ s) : ((3 : ℕ) : ℝ)/2 < s := lt_of_lt_of_le (by norm_num) h

theorem syn_lin (hs : 2 ≤ s) : (Sbox s).Lin (Fbox (ι → ℝ) s) synrPi :=
  ⟨synrPiCLM (embed3 hs), fun _ => rfl⟩

theorem fcr_lin (s : ℝ) : (Fbox (ι → ℝ) s).Lin (Sbox s) fcrPi :=
  ⟨fcrPiCLM, fun _ => rfl⟩

variable {ι}

theorem dOn_pair {x y : ℝ → State ι} {I : Set ℝ} :
    (Y ι).DOn x y I ↔
      (Wave.Acc ι).DOn (fun t => (x t).1) (fun t => (y t).1) I ∧
      (Wave.Acc ι).DOn (fun t => (x t).2) (fun t => (y t).2) I := by
  let c (i : (Wave.Acc ι).Idx) := (Wave.Acc ι).w i ^ (-1 : ℝ)
  constructor
  · intro h
    refine ⟨fun i => h (.inl i), fun i t ht => ?_⟩
    have hc : 0 < c i := Real.rpow_pos_of_pos ((Wave.Acc ι).w_pos i) _
    have d := h (.inr i) t ht
    change HasDerivWithinAt (c i • fun z => (Wave.Acc ι).read (x z).2 i)
      (c i • (Wave.Acc ι).read (y t).2 i) I t at d
    simpa only [inv_smul_smul₀ hc.ne'] using d.const_smul (c i)⁻¹
  · intro h i t ht; cases i with
    | inl i => exact h.1 i t ht
    | inr i => exact (h.2 i t ht).const_smul (c i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fbox_has {u : X 3 → E} : (Fbox E s).Has u ↔ Has s u :=
  ⟨by rintro ⟨x, rfl⟩; exact x.has, fun h => ⟨⟨_, h⟩, rfl⟩⟩

theorem fbox_lower (h : r ≤ s) : (Fbox E s).Lin (Fbox E r) (fun u => u) :=
  ⟨Fld.lower h, fun _ => rfl⟩

variable (E L) in
theorem fields_lower (hj : j ≤ k) (h : r ≤ s) :
    (fields E L k s).Lin (fields E L j r) (fun u => u) :=
  ((fbox_lower h).arc L k).trans ((Fbox E r).shorter L k hj)

variable (E) in
theorem fbox_complete [CompleteSpace E] (h : 2 ≤ s) : CompleteSpace (Fbox E s).B :=
  Fld.complete (embed3 h)

end Render

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
