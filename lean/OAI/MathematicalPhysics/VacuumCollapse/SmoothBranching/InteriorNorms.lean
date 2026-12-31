module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Interior wave norms on a torus

The full norm of order m is sup_time L²_space of the size of the
spacetime jet. In particular this controls the two levels m, m−1 of
the Cauchy pair at any slice. It also controls sup jets of order m−2.

For the norms we keep the outer L² gauge available for comparisons:
e.g. `Regular.full_ball` gets a ball with radius `full` for each
slice; `full_le_ball` gets an upper bound on `full` from slice-wise
balls (the latter direction doesn't require regularity).

Also some calculus of the spatial gradient system (`gradSp`).

The bulk norm uses the outer L² gauge on a closed centered fundamental
cube times a time range. By Fubini this is also L² in time of the slice
norm (for regular fields). The use of the **centered** cube in `bulk`
is convenient for localization; note the slice norm was defined using
a different fundamental cube.

`Regular.bulk_le`: full norm controls bulk. Conversely
`Regular.full_le_bulk`: on a positive length compact interval,
control of bulk one order higher suffices for full, by the fundamental
theorem of calculus in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology
open scoped FastInstances

namespace Interior
open SmoothBranching.Extensions
open Gauge PDE

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m n k : ℕ} {t C : ℝ}

local notation "X" => V 4
local notation "Y" => V 3

variable {I J : Set ℝ} {u v : X → E} {z : X → F} {x : X} {y : Y}
  {f g : Y → E} {p : Y → F} {d e : State E}

/-! ## Gradient and slicing -/

/-- Spatial part of the gradient on spacetime. -/
def gradSp (u : X → E) (x : X) (i : Fin 3) : E := pd i.succ u x

/-- Take spatial gradient of a state pair. -/
def gradState (d : State E) : State (Fin 3 → E) := (grad d.1, grad d.2)

lemma jnorm_grad {w : V n → E} {a : V n} (hw : ContDiffAt ℝ (m+1) w a) :
    jnorm m (grad w) a ≤ jnorm (m+1) w a :=
  (jnorm_pi_le_iff (hw.grad le_rfl) (jnorm_nonneg ..)).mpr fun i => jnorm_pd hw i

lemma jnorm_succ_grad {w : V n → E} {a : V n} (hw : ContDiffAt ℝ (m+1) w a) :
    jnorm (m+1) w a ≤ jnorm 0 w a + n * jnorm m (grad w) a := by
  rw [jnorm_zero]
  refine (jnorm_succ_le_of_pd fun i => hw.pd i le_rfl).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (jnorm_nonneg ..))
  refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => jnorm_apply (hw.grad le_rfl) i)

lemma Extensions.ContDiffAt.gradSp {j l : ℕ∞ω} (hu : ContDiffAt ℝ l u x)
    (h : j+1 ≤ l) : ContDiffAt ℝ j (gradSp u) x :=
  contDiffAt_pi.mpr fun i => hu.pd i.succ h

open Interior.Extensions

lemma jnorm_gradSp (hu : ContDiffAt ℝ (m+1) u x) :
    jnorm m (gradSp u) x ≤ jnorm (m+1) u x :=
  (jnorm_pi_le_iff (hu.gradSp le_rfl) (jnorm_nonneg ..)).mpr fun i => jnorm_pd hu i.succ

lemma pd_gradSp (hu : ContDiffAt ℝ 2 u x) (i : Fin 4) :
    pd i (gradSp u) x = gradSp (pd i u) x := by
  funext j
  have hd := (hu.gradSp (j := 1) (by norm_num)).differentiableAt (by simp)
  exact (pd_apply hd j).symm.trans (pd_comm hu i j.succ)

lemma grad_slice (hu : DifferentiableAt ℝ u (tx t y)) :
    grad (slice u t) y = gradSp u (tx t y) :=
  funext fun i => pd_tx_right hu i

lemma jnorm_slice (hu : ContDiffAt ℝ m u (tx t y)) :
    jnorm m (slice u t) y ≤ jnorm m u (tx t y) := by
  let L : Y →L[ℝ] X := (txCLE 3).toContinuousLinearMap.comp (.inr ..)
  let b : X := tx t 0
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    change ‖tx 0 a‖ ≤ _
    rw [norm_tx, one_mul, norm_zero, max_eq_right (norm_nonneg _)]
  have e (a : Y) : L a + b = tx t a := by
    change tx 0 a + tx t 0 = _
    rw [← tx_add, zero_add, add_zero]
  have he : slice u t = fun a => (fun x => u (x+b)) (L a) :=
    funext fun a => congrArg u (e a).symm
  rw [← e] at hu

  have hc : ContDiffAt ℝ m (fun x => u (x+b)) (L y) :=
    hu.comp (L y) (contDiffAt_id.add contDiffAt_const)
  rw [he]
  refine (jnorm_comp_clm L hc).trans_eq ?_
  rw [max_eq_left hL, one_pow, one_mul, jnorm_comp_add_right, e]

/-! ## Regularity helpers -/

/-- A spatially periodic smooth field. -/
structure Reg (f : Y → E) : Prop where
  per : IsPeriodic f
  smooth : ContDiff ℝ ∞ f

/-- Ambient time range I and compact testing range J. -/
structure Range (I J : Set ℝ) : Prop where
  isOpen : IsOpen I
  compact : IsCompact J
  ne : J.Nonempty
  subset : J ⊆ I

lemma Range.slab (hJ : Range I J) : slab J ⊆ slab I := slab_mono hJ.subset

lemma toInfty : (m : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma toInftySucc : (m : ℕ∞ω) + 1 ≤ ∞ := by
  rw [← Nat.cast_succ]
  exact toInfty

namespace Reg

lemma const (a : E) : Reg (fun _ => a) := ⟨isPeriodic_const a, contDiff_const⟩

lemma zero : Reg (0 : Y → E) := const 0

lemma add (hf : Reg f) (hg : Reg g) : Reg (f + g) :=
  ⟨hf.per.add hg.per, hf.smooth.add hg.smooth⟩

lemma neg (hf : Reg f) : Reg (-f) :=
  ⟨hf.per.comp (-·), hf.smooth.neg⟩

lemma sub (hf : Reg f) (hg : Reg g) : Reg (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma prodMk (hf : Reg f) (hp : Reg p) : Reg (fun y => (f y, p y)) :=
  ⟨hf.per.prodMk hp.per, hf.smooth.prodMk hp.smooth⟩

lemma smul {c : Y → ℝ} (hc : Reg c) (hf : Reg f) : Reg (c • f) :=
  ⟨(hc.per.prodMk hf.per).comp (fun z => z.1 • z.2), hc.smooth.smul hf.smooth⟩

lemma const_smul (hf : Reg f) (a : ℝ) : Reg (a • f) :=
  (const a).smul hf

lemma clm (hf : Reg f) (L : E →L[ℝ] F) : Reg (fun y => L (f y)) :=
  ⟨hf.per.comp L, L.contDiff.comp hf.smooth⟩

lemma cd (hf : Reg f) (y : Y) : ContDiffAt ℝ m f y :=
  hf.smooth.contDiffAt.of_le toInfty

lemma cd_succ (hf : Reg f) (y : Y) : ContDiffAt ℝ (m+1) f y :=
  hf.smooth.contDiffAt.of_le toInftySucc

protected lemma pd (hf : Reg f) (i : Fin 3) : Reg (pd i f) :=
  ⟨hf.per.pd i, hf.smooth.pd i (by simp)⟩

protected lemma grad (hf : Reg f) : Reg (grad f) :=
  ⟨fun y n => funext fun i => (hf.pd i).per y n, contDiff_pi.mpr fun i => (hf.pd i).smooth⟩

lemma continuous_jnorm (hf : Reg f) : Continuous (jnorm m f) :=
  continuous_iff_continuousAt.mpr fun y => (hf.cd y).continuousAt_jnorm

lemma per_jnorm (hf : Reg f) : IsPeriodic (jnorm m f) := by
  intro y n
  rw [← jnorm_comp_add_right]
  exact jnorm_congr (.of_forall fun _ => hf.per _ n)

lemma bound (hf : Reg f) (m : ℕ) : ∃ C, ∀ y, jnorm m f y ≤ C := by
  obtain ⟨C, h⟩ := (isCompact_cube.image (hf.continuous_jnorm (m := m))).bddAbove
  refine ⟨C, fun y => ?_⟩
  obtain ⟨z, hz, e⟩ := (hf.per_jnorm (m := m)).exists_mem_cube y
  exact h ⟨z, hz, e⟩

end Reg

namespace GoodState

lemma fst (hd : GoodState d) : Reg d.1 := ⟨hd.per₁, hd.smooth₁⟩

lemma snd (hd : GoodState d) : Reg d.2 := ⟨hd.per₂, hd.smooth₂⟩

lemma intro (h : Reg d.1) (k : Reg d.2) : GoodState d :=
  ⟨h.per, k.per, h.smooth, k.smooth⟩

lemma zero : GoodState (0 : State E) := intro .zero .zero

lemma add (hd : GoodState d) (he : GoodState e) : GoodState (d + e) :=
  intro (hd.fst.add he.fst) (hd.snd.add he.snd)

lemma neg (hd : GoodState d) : GoodState (-d) := intro hd.fst.neg hd.snd.neg

lemma sub (hd : GoodState d) (he : GoodState e) : GoodState (d - e) :=
  intro (hd.fst.sub he.fst) (hd.snd.sub he.snd)

lemma smul (hd : GoodState d) (a : ℝ) : GoodState (a • d) :=
  intro (hd.fst.const_smul a) (hd.snd.const_smul a)

protected lemma cut (hd : GoodState d) {χ : Y → ℝ} (hχ : Reg χ) : GoodState (cut χ d) :=
  intro (hχ.smul hd.fst) (hχ.smul hd.snd)

protected lemma grad (hd : GoodState d) : GoodState (gradState d) :=
  intro hd.fst.grad hd.snd.grad

end GoodState

namespace Regular

lemma mono (hu : Regular I u) (h : J ⊆ I) : Regular J u :=
  ⟨hu.per.mono h, hu.smooth.mono (slab_mono h)⟩

lemma congr (hu : Regular I u) (h : EqOn v u (slab I)) : Regular I v :=
  ⟨hu.per.congr h, hu.smooth.congr h⟩

lemma const (a : E) : Regular I (fun _ => a) :=
  ⟨PerOn.const a, contDiffOn_const⟩

lemma zero : Regular I (0 : X → E) := const 0

lemma add (hu : Regular I u) (hv : Regular I v) : Regular I (u + v) :=
  ⟨hu.per.add hv.per, hu.smooth.add hv.smooth⟩

lemma neg (hu : Regular I u) : Regular I (-u) :=
  ⟨hu.per.neg, hu.smooth.neg⟩

lemma sub (hu : Regular I u) (hv : Regular I v) : Regular I (u - v) :=
  ⟨hu.per.sub hv.per, hu.smooth.sub hv.smooth⟩

lemma prodMk (hu : Regular I u) (hz : Regular I z) :
    Regular I (fun x => (u x, z x)) :=
  ⟨hu.per.prodMk hz.per, hu.smooth.prodMk hz.smooth⟩

lemma smul {a : X → ℝ} (ha : Regular I a) (hu : Regular I u) :
    Regular I (a • u) :=
  ⟨ha.per.smul hu.per, ha.smooth.smul hu.smooth⟩

lemma const_smul (hu : Regular I u) (a : ℝ) : Regular I (a • u) :=
  (const a).smul hu

lemma comp (hu : Regular I u) {φ : E → F}
    (h : ∀ x ∈ slab I, ContDiffAt ℝ ∞ φ (u x)) :
    Regular I (fun x => φ (u x)) :=
  ⟨hu.per.comp φ, fun x hx => (h x hx).comp_contDiffWithinAt x (hu.smooth x hx)⟩

lemma clm (hu : Regular I u) (L : E →L[ℝ] F) :
    Regular I (fun x => L (u x)) :=
  hu.comp fun _ _ => L.contDiff.contDiffAt

lemma bilinear (hu : Regular I u) (hz : Regular I z) (L : E →L[ℝ] F →L[ℝ] G) :
    Regular I (fun x => L (u x) (z x)) :=
  ⟨hu.per.comp₂ hz.per (fun a b => L a b), (hu.clm L).smooth.clm_apply hz.smooth⟩

lemma pi {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, NormedAddCommGroup (A i)]
    [∀ i, NormedSpace ℝ (A i)] {w : X → ∀ i, A i}
    (h : ∀ i, Regular I (fun x => w x i)) :
    Regular I w :=
  ⟨PerOn.pi (fun i => (h i).per), contDiffOn_pi.mpr fun i => (h i).smooth⟩

protected lemma slice (hu : Regular I u) (ht : t ∈ I) : Reg (slice u t) := by
  refine ⟨hu.per t ht, ?_⟩
  exact hu.smooth.comp_contDiff (contDiff_const.tx contDiff_id) (fun _ => ht)

lemma cdAt (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) :
    ContDiffAt ℝ ∞ u x :=
  hu.smooth.contDiffAt ((isOpen_slab hI).mem_nhds hx)

lemma cd (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) :
    ContDiffAt ℝ m u x :=
  (hu.cdAt hI hx).of_le toInfty

lemma cd_succ (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) :
    ContDiffAt ℝ (m+1) u x :=
  (hu.cdAt hI hx).of_le toInftySucc

lemma diff (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) :
    DifferentiableAt ℝ u x :=
  (hu.cdAt hI hx).differentiableAt (by simp)

protected lemma fderiv (hu : Regular I u) (hI : IsOpen I) : Regular I (fderiv ℝ u) :=
  ⟨hu.per.fderiv hI, hu.smooth.fderiv_of_isOpen (isOpen_slab hI) (by simp)⟩

protected lemma pd (hu : Regular I u) (hI : IsOpen I) (i : Fin 4) :
    Regular I (pd i u) :=
  ⟨hu.per.pd hI i, hu.smooth.pd (isOpen_slab hI) i (by simp)⟩

protected lemma grad (hu : Regular I u) (hI : IsOpen I) : Regular I (grad u) :=
  pi fun i => hu.pd hI i

protected lemma gradSp (hu : Regular I u) (hI : IsOpen I) : Regular I (gradSp u) :=
  pi fun i => hu.pd hI i.succ

protected lemma state (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) :
    GoodState (state u t) :=
  .intro (hu.slice ht) ((hu.pd hI 0).slice ht)

lemma state_gradSp (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) :
    state (gradSp u) t = gradState (state u t) := by
  apply Prod.ext
  · exact funext fun y => (grad_slice (hu.diff hI (x := tx t y) ht)).symm
  · exact funext fun y => (pd_gradSp ((hu.cdAt hI (x := tx t y) ht).of_le (by decide)) 0).trans
      (grad_slice ((hu.pd hI 0).diff hI ht)).symm

lemma per_jnorm (hu : Regular I u) (hI : IsOpen I) : PerOn I (jnorm m u) :=
  PerOn.mk fun _ hx n =>
    (jnorm_comp_add_right ..).symm.trans (jnorm_congr (hu.per.eventuallyEq hI hx n))

lemma continuousOn_jnorm (hu : Regular I u) (hI : IsOpen I) :
    ContinuousOn (jnorm m u) (slab I) :=
  fun _ hx => (hu.cd hI hx).continuousAt_jnorm.continuousWithinAt

lemma bound (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    ∃ C, ∀ x ∈ slab J, jnorm m u x ≤ C := by
  have h : IsCompact (jnorm m u '' slab J) :=
    ((hu.per_jnorm hJ.isOpen).mono hJ.subset).isCompact_image hJ.compact
      ((hu.continuousOn_jnorm hJ.isOpen).mono hJ.slab)
  exact h.bddAbove.imp fun _ hc x hx => hc ⟨x, hx, rfl⟩

end Regular

/-! ## Majorant helpers

The following style is particularly useful for PDE estimates. To bound
a norm, give an L²-ball whose function majorizes the jet sizes:
`spNorm_le_of`, `atNorm_le_of`. Can combine majorants cheaply by
`ladd` and `lcmul`.
-/

omit [NormedSpace ℝ E] in
lemma vol_bound {φ : Y → E} (h : ∀ y, ‖φ y‖ ≤ C) : L2 vol φ C := by
  have hC := (norm_nonneg _).trans (h 0)
  simpa [OneTwo.root] using
    (ball.lbound (μ := vol) (p := OneTwo.two) hC (.of_forall h))

lemma vol_const (hC : 0 ≤ C) : L2 vol (fun _ => C) C :=
  vol_bound fun _ => (abs_of_nonneg hC).le

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.ball.lcmul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {p : OneTwo} {r : ℝ}
    (h : L p μ φ r) (hC : 0 ≤ C) : L p μ (fun x => C * φ x) (C * r) := by
  simpa only [abs_of_nonneg hC] using! L_valid.smul C h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.ball.ldom_ae_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ ψ : α → ℝ} {p : OneTwo}
    (h : L p μ φ C) (le : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ φ x) : L p μ ψ C :=
  h.ldom_ae (le.mono fun _ ⟨hn, hl⟩ => (abs_of_nonneg hn).le.trans (hl.trans (le_abs_self _)))

lemma spNorm_nonneg (m : ℕ) (f : Y → E) : 0 ≤ spNorm m f :=
  L_valid.norm_nonneg _

lemma atNorm_nonneg (m : ℕ) (u : X → E) (t : ℝ) : 0 ≤ atNorm m u t :=
  L_valid.norm_nonneg _

lemma full_nonneg (J : Set ℝ) (m : ℕ) (u : X → E) : 0 ≤ full J m u :=
  Real.sSup_nonneg (forall_mem_image.mpr fun _ _ => atNorm_nonneg ..)

lemma spNorm_le_ball (h : L2 vol (jnorm m f) C) : spNorm m f ≤ C :=
  L_valid.norm_le h

lemma atNorm_le_ball (h : L2 vol (slice (jnorm m u) t) C) : atNorm m u t ≤ C :=
  L_valid.norm_le h

lemma full_le (hne : J.Nonempty) (h : ∀ t ∈ J, atNorm m u t ≤ C) : full J m u ≤ C :=
  csSup_le (hne.image _) (forall_mem_image.mpr h)

lemma full_le_ball (hne : J.Nonempty) (h : ∀ t ∈ J, L2 vol (slice (jnorm m u) t) C) :
    full J m u ≤ C :=
  full_le hne fun t ht => atNorm_le_ball (h t ht)

lemma spNorm_le_of {φ : Y → ℝ} (h : L2 vol φ C) (le : ∀ y, jnorm m f y ≤ φ y) :
    spNorm m f ≤ C :=
  spNorm_le_ball (h.ldom_ae_real (.of_forall fun y => ⟨jnorm_nonneg .., le y⟩))

lemma atNorm_le_of {φ : Y → ℝ} (h : L2 vol φ C) (le : ∀ y, jnorm m u (tx t y) ≤ φ y) :
    atNorm m u t ≤ C :=
  atNorm_le_ball (h.ldom_ae_real (.of_forall fun y => ⟨jnorm_nonneg .., le y⟩))

lemma spNorm_le_bound (h : ∀ y, jnorm m f y ≤ C) : spNorm m f ≤ C :=
  spNorm_le_of (vol_const ((jnorm_nonneg ..).trans (h 0))) h

lemma atNorm_le_bound (h : ∀ y, jnorm m u (tx t y) ≤ C) : atNorm m u t ≤ C :=
  atNorm_le_of (vol_const ((jnorm_nonneg ..).trans (h 0))) h

lemma full_le_bound (hne : J.Nonempty) (h : ∀ x ∈ slab J, jnorm m u x ≤ C) :
    full J m u ≤ C :=
  full_le hne fun _ ht => atNorm_le_bound fun _ => h _ ht

@[simp] lemma spNorm_zero (m : ℕ) : spNorm m (0 : Y → E) = 0 :=
  le_antisymm (spNorm_le_bound fun _ => jnorm_zero_fun.le) (spNorm_nonneg ..)

@[simp] lemma atNorm_zero (m : ℕ) (t : ℝ) : atNorm m (0 : X → E) t = 0 :=
  le_antisymm (atNorm_le_bound fun _ => jnorm_zero_fun.le) (atNorm_nonneg ..)

@[simp] lemma full_zero (J : Set ℝ) (m : ℕ) : full J m (0 : X → E) = 0 :=
  le_antisymm (Real.sSup_le
    (forall_mem_image.mpr fun _ _ => (atNorm_zero ..).le) le_rfl) (full_nonneg ..)

lemma spNorm_neg (m : ℕ) (f : Y → E) : spNorm m (-f) = spNorm m f :=
  congrArg (L2 vol).norm (funext fun _ => jnorm_neg)

lemma atNorm_neg (m : ℕ) (u : X → E) (t : ℝ) : atNorm m (-u) t = atNorm m u t :=
  congrArg (L2 vol).norm (funext fun _ => jnorm_neg)

lemma full_neg (J : Set ℝ) (m : ℕ) (u : X → E) : full J m (-u) = full J m u := by
  rw [full, funext (atNorm_neg m u)]
  rfl

lemma atNorm_congr (h : ∀ y, u =ᶠ[𝓝 (tx t y)] v) : atNorm m u t = atNorm m v t :=
  congrArg (L2 vol).norm (funext fun y => jnorm_congr (h y))

lemma full_congr (h : ∀ x ∈ slab J, u =ᶠ[𝓝 x] v) : full J m u = full J m v :=
  congrArg sSup (image_congr fun _ ht => atNorm_congr fun _ => h _ ht)

omit [NormedSpace ℝ E] in
private lemma vol_self₀ {φ : Y → E} (h : Continuous φ) :
    (L2 vol).mem φ :=
  ⟨_, ball.lof_integrable_sq (integrable_vol (h.norm.pow 2))⟩

lemma vol_sq {φ : Y → ℝ} (h : Continuous φ) :
    (L2 vol).norm φ ^ 2 = ∫ y, φ y ^ 2 ∂vol := by
  rw [L2_norm_sq (integrable_vol (h.norm.pow 2))]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Universal spatial Sobolev constant, for jets of smooth fields. -/
def emb : ℝ := embConst * 2 ^ 2

lemma emb_pos : 0 < emb := mul_pos embConst_pos (by norm_num)

/-! ## Spatial estimates -/

namespace Reg

lemma spNorm_ball (hf : Reg f) (m : ℕ) : L2 vol (jnorm m f) (spNorm m f) :=
  L_valid.self (vol_self₀ hf.continuous_jnorm)

lemma spNorm_sq (hf : Reg f) (m : ℕ) :
    spNorm m f ^ 2 = ∫ y, jnorm m f y ^ 2 ∂vol :=
  vol_sq hf.continuous_jnorm

lemma spNorm_mono (hf : Reg f) (h : k ≤ m) : spNorm k f ≤ spNorm m f :=
  spNorm_le_of (hf.spNorm_ball m) fun _ => jnorm_mono h

lemma spNorm_add (hf : Reg f) (hg : Reg g) (m : ℕ) :
    spNorm m (f + g) ≤ spNorm m f + spNorm m g :=
  spNorm_le_of ((hf.spNorm_ball m).ladd (hg.spNorm_ball m))
    fun y => jnorm_add (hf.cd y) (hg.cd y)

lemma spNorm_sub (hf : Reg f) (hg : Reg g) (m : ℕ) :
    spNorm m (f - g) ≤ spNorm m f + spNorm m g := by
  simpa only [sub_eq_add_neg, spNorm_neg] using hf.spNorm_add hg.neg m

lemma spNorm_const_smul (hf : Reg f) (a : ℝ) (m : ℕ) :
    spNorm m (a • f) = |a| * spNorm m f := by
  have h : jnorm m (a • f) = |a| • jnorm m f :=
    funext fun y => jnorm_const_smul a (hf.cd y)
  rw [spNorm, h, L_valid.norm_smul _ ⟨_, hf.spNorm_ball m⟩, abs_abs]
  rfl

lemma spNorm_clm (hf : Reg f) (L : E →L[ℝ] F) (m : ℕ) :
    spNorm m (fun y => L (f y)) ≤ ‖L‖ * spNorm m f :=
  spNorm_le_of ((hf.spNorm_ball m).lcmul (norm_nonneg _)) fun y => jnorm_clm_comp L (hf.cd y)

lemma spNorm_grad (hf : Reg f) (m : ℕ) :
    spNorm m (grad f) ≤ spNorm (m+1) f :=
  spNorm_le_of (hf.spNorm_ball _) fun y => jnorm_grad (hf.cd_succ y)

lemma spNorm_succ (hf : Reg f) (m : ℕ) :
    spNorm (m+1) f ≤ spNorm 0 f + 3 * spNorm m (grad f) :=
  spNorm_le_of ((hf.spNorm_ball 0).ladd ((hf.grad.spNorm_ball m).lcmul (by norm_num)))
    fun y => by simpa only [Nat.cast_ofNat] using jnorm_succ_grad (hf.cd_succ (m := m) y)

protected lemma fderiv (hf : Reg f) : Reg (fderiv ℝ f) :=
  ⟨hf.per.fderiv, hf.smooth.fderiv_right (by simp)⟩

lemma hBall (hf : Reg f) (m : ℕ) : HBall m f (2^m * spNorm m f) := by
  apply hBall_of_iteratedFDeriv_l2 hf.per (hf.smooth.of_le toInfty) (spNorm_nonneg ..)
  intro k hk
  exact ball.lintegral_sq ((hf.spNorm_ball m).ldom fun _ =>
    (iteratedFDeriv_le_jnorm hk).trans (le_abs_self _))

lemma eq_zero (hf : Reg f) (h : spNorm m f ≤ 0) : f = 0 :=
  ((hf.hBall m).mono (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)).eq_zero

lemma norm_le (hf : Reg f) (y : Y) (h : 2 ≤ m) : ‖f y‖ ≤ emb * spNorm m f :=
  calc
    _ ≤ embConst * (2 ^ 2 * spNorm 2 f) := (hf.hBall 2).norm_le le_rfl y
    _ = emb * spNorm 2 f := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.spNorm_mono h) emb_pos.le

lemma jnorm_le (hf : Reg f) (y : Y) (h : k+2 ≤ m) : jnorm k f y ≤ emb * spNorm m f := by
  induction k generalizing E m with
  | zero => exact jnorm_zero.le.trans (hf.norm_le y h)
  | succ k ih =>
    rw [jnorm_succ']
    refine max_le (hf.norm_le y (by omega)) ((ih (m := k+2) hf.fderiv le_rfl).trans ?_)
    exact mul_le_mul_of_nonneg_left (spNorm_le_of (hf.spNorm_ball m) fun _ =>
      jnorm_fderiv_le.trans (jnorm_mono (by omega))) emb_pos.le

lemma spNorm_smul {χ : Y → ℝ} (hχ : Reg χ) (hf : Reg f) (b : ∀ y, jnorm m χ y ≤ C) :
    spNorm m (χ • f) ≤ 2^m * C * spNorm m f := by
  have := (jnorm_nonneg ..).trans (b 0)
  refine spNorm_le_of ((hf.spNorm_ball m).lcmul (by positivity)) fun y =>
    (jnorm_smul (hχ.cd y) (hf.cd y)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b y) (by positivity))
    (jnorm_nonneg ..)

end Reg

/-! ## Slices -/

namespace Regular

lemma slice_cont (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) :
    Continuous (slice (jnorm m u) t) :=
  (hu.continuousOn_jnorm hI).comp_continuous (continuous_const.tx continuous_id) fun _ => ht

lemma atNorm_ball (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    L2 vol (slice (jnorm m u) t) (atNorm m u t) :=
  L_valid.self (vol_self₀ (hu.slice_cont hI ht))

lemma atNorm_sq (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm m u t ^ 2 = ∫ y, jnorm m u (tx t y) ^ 2 ∂vol :=
  vol_sq (hu.slice_cont hI ht)

lemma spNorm_slice (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    spNorm m (slice u t) ≤ atNorm m u t :=
  spNorm_le_of (hu.atNorm_ball hI ht m) fun _ => jnorm_slice (hu.cd hI ht)

lemma atNorm_mono (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (h : k ≤ m) :
    atNorm k u t ≤ atNorm m u t :=
  atNorm_le_of (hu.atNorm_ball hI ht m) fun _ => jnorm_mono h

lemma atNorm_add (hu : Regular I u) (hv : Regular I v)
    (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm m (u+v) t ≤ atNorm m u t + atNorm m v t :=
  atNorm_le_of ((hu.atNorm_ball hI ht m).ladd (hv.atNorm_ball hI ht m))
    fun _ => jnorm_add (hu.cd hI ht) (hv.cd hI ht)

lemma atNorm_sub (hu : Regular I u) (hv : Regular I v)
    (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm m (u-v) t ≤ atNorm m u t + atNorm m v t := by
  simpa only [sub_eq_add_neg, atNorm_neg] using hu.atNorm_add hv.neg hI ht m

lemma atNorm_const_smul (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (a : ℝ) (m : ℕ) :
    atNorm m (a • u) t = |a| * atNorm m u t := by
  have h : slice (jnorm m (a • u)) t = |a| • slice (jnorm m u) t :=
    funext fun _ => jnorm_const_smul a (hu.cd hI ht)
  rw [atNorm, h, L_valid.norm_smul _ ⟨_, hu.atNorm_ball hI ht m⟩, abs_abs]
  rfl

lemma atNorm_clm (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (L : E →L[ℝ] F) (m : ℕ) :
    atNorm m (fun x => L (u x)) t ≤ ‖L‖ * atNorm m u t :=
  atNorm_le_of ((hu.atNorm_ball hI ht m).lcmul (norm_nonneg _))
    fun _ => jnorm_clm_comp L (hu.cd hI ht)

lemma atNorm_pd (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (i : Fin 4) (m : ℕ) :
    atNorm m (pd i u) t ≤ atNorm (m+1) u t :=
  atNorm_le_of (hu.atNorm_ball hI ht _) fun _ => jnorm_pd (hu.cd_succ hI ht) i

lemma atNorm_grad (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm m (grad u) t ≤ atNorm (m+1) u t :=
  atNorm_le_of (hu.atNorm_ball hI ht _) fun _ => jnorm_grad (hu.cd_succ hI ht)

lemma atNorm_gradSp (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm m (gradSp u) t ≤ atNorm (m+1) u t :=
  atNorm_le_of (hu.atNorm_ball hI ht _) fun _ => jnorm_gradSp (hu.cd_succ hI ht)

lemma atNorm_succ (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (m : ℕ) :
    atNorm (m+1) u t ≤ atNorm 0 u t + 4 * atNorm m (grad u) t :=
  atNorm_le_of
    ((hu.atNorm_ball hI ht 0).ladd (((hu.grad hI).atNorm_ball hI ht m).lcmul (by norm_num)))
    fun y => by
      have h := jnorm_succ_grad (hu.cd_succ hI (x := tx t y) (m := m) ht)
      rwa [Nat.cast_ofNat] at h

lemma atNorm_le_full (hu : Regular I u) (hJ : Range I J) (ht : t ∈ J) (m : ℕ) :
    atNorm m u t ≤ full J m u := by
  refine le_csSup ?_ (mem_image_of_mem _ ht)
  obtain ⟨C, h⟩ := hu.bound hJ m
  exact ⟨C, forall_mem_image.mpr fun _ hi => atNorm_le_bound fun _ => h _ hi⟩

lemma full_ball (hu : Regular I u) (hJ : Range I J) (ht : t ∈ J) (m : ℕ) :
    L2 vol (slice (jnorm m u) t) (full J m u) :=
  (hu.atNorm_ball hJ.isOpen (hJ.subset ht) m).lmono (hu.atNorm_le_full hJ ht m)

lemma norm_le_at (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) (h : 2 ≤ m) :
    ‖u x‖ ≤ emb * atNorm m u (x 0) := by
  rw [← slice_sp u x]
  exact ((hu.slice hx).norm_le _ h).trans
    (mul_le_mul_of_nonneg_left (hu.spNorm_slice hI hx m) emb_pos.le)

lemma jnorm_le_at (hu : Regular I u) (hI : IsOpen I) (hx : x ∈ slab I) (h : k+2 ≤ m) :
    jnorm k u x ≤ emb * atNorm m u (x 0) := by
  induction k generalizing E m with
  | zero => exact jnorm_zero.le.trans (hu.norm_le_at hI hx h)
  | succ k ih =>
    rw [jnorm_succ']
    refine max_le (hu.norm_le_at hI hx (by omega)) ((ih (m := k+2) (hu.fderiv hI) le_rfl).trans ?_)
    exact mul_le_mul_of_nonneg_left (atNorm_le_of (hu.atNorm_ball hI hx m) fun _ =>
      jnorm_fderiv_le.trans (jnorm_mono (by omega))) emb_pos.le

lemma jnorm_le (hu : Regular I u) (hJ : Range I J) (hx : x ∈ slab J) (h : k+2 ≤ m) :
    jnorm k u x ≤ emb * full J m u :=
  (hu.jnorm_le_at hJ.isOpen (hJ.slab hx) h).trans
    (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ hx m) emb_pos.le)

lemma continuousOn_atNorm (hu : Regular I u) (hI : IsOpen I) (m : ℕ) :
    ContinuousOn (atNorm m u) I := by
  let f (t : I) (y : Y) := jnorm m u (tx t y) ^ 2
  have hf : Continuous (Function.uncurry f) :=
    ((hu.continuousOn_jnorm hI).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).tx continuous_snd)
      (fun z : I × Y => z.1.property)).pow 2
  have := hI.locallyCompactSpace
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_parametric_integral_of_continuous (μ := volume) hf
      isCompact_cube).sqrt.congr fun t => ?_)
  exact (congrArg Real.sqrt (hu.atNorm_sq hI t.property m).symm).trans
    (Real.sqrt_sq (atNorm_nonneg ..))

lemma full_attains (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    ∃ t ∈ J, full J m u = atNorm m u t := by
  obtain ⟨t, ht, h⟩ := hJ.compact.exists_isMaxOn hJ.ne
    ((hu.continuousOn_atNorm hJ.isOpen m).mono hJ.subset)
  exact ⟨t, ht, le_antisymm (full_le hJ.ne fun _ hs => h hs) (hu.atNorm_le_full hJ ht m)⟩

lemma full_subset (hu : Regular I u) (hJ : Range I J) {K : Set ℝ}
    (h : K ⊆ J) (m : ℕ) : full K m u ≤ full J m u :=
  Real.sSup_le (forall_mem_image.mpr fun _ ht => hu.atNorm_le_full hJ (h ht) m)
    (full_nonneg ..)

lemma full_mono (hu : Regular I u) (hJ : Range I J) (h : k ≤ m) : full J k u ≤ full J m u :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_mono hJ.isOpen (hJ.subset ht) h).trans (hu.atNorm_le_full hJ ht _)

lemma full_add (hu : Regular I u) (hv : Regular I v) (hJ : Range I J) (m : ℕ) :
    full J m (u+v) ≤ full J m u + full J m v :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_add hv hJ.isOpen (hJ.subset ht) m).trans
      (add_le_add (hu.atNorm_le_full hJ ht m) (hv.atNorm_le_full hJ ht m))

lemma full_sub (hu : Regular I u) (hv : Regular I v) (hJ : Range I J) (m : ℕ) :
    full J m (u-v) ≤ full J m u + full J m v := by
  simpa only [sub_eq_add_neg, full_neg] using hu.full_add hv.neg hJ m

lemma full_const_smul (hu : Regular I u) (hJ : Range I J) (a : ℝ) (m : ℕ) :
    full J m (a • u) = |a| * full J m u := by
  apply le_antisymm
  · exact full_le hJ.ne fun _ ht =>
      (hu.atNorm_const_smul hJ.isOpen (hJ.subset ht) a m).le.trans
        (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ ht m) (abs_nonneg _))
  · obtain ⟨t, ht, he⟩ := hu.full_attains hJ m
    rw [he, ← hu.atNorm_const_smul hJ.isOpen (hJ.subset ht)]
    exact (hu.const_smul a).atNorm_le_full hJ ht m

lemma full_prodMk (hu : Regular I u) (hz : Regular I z) (hJ : Range I J) (m : ℕ) :
    full J m (fun x => (u x, z x)) ≤ full J m u + full J m z := by
  refine full_le hJ.ne fun t ht =>
    atNorm_le_of ((hu.full_ball hJ ht m).ladd (hz.full_ball hJ ht m)) fun y => ?_
  have hx : tx t y ∈ slab I := hJ.subset ht
  exact (jnorm_prodMk (hu.cd hJ.isOpen hx) (hz.cd hJ.isOpen hx)).le.trans
    (max_le (le_add_of_nonneg_right (jnorm_nonneg ..)) (le_add_of_nonneg_left (jnorm_nonneg ..)))

lemma full_clm (hu : Regular I u) (hJ : Range I J) (L : E →L[ℝ] F) (m : ℕ) :
    full J m (fun x => L (u x)) ≤ ‖L‖ * full J m u :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_clm hJ.isOpen (hJ.subset ht) L m).trans
      (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ ht m) (norm_nonneg _))

lemma full_pd (hu : Regular I u) (hJ : Range I J) (i : Fin 4) (m : ℕ) :
    full J m (pd i u) ≤ full J (m+1) u :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_pd hJ.isOpen (hJ.subset ht) i m).trans (hu.atNorm_le_full hJ ht _)

lemma full_grad (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    full J m (grad u) ≤ full J (m+1) u :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_grad hJ.isOpen (hJ.subset ht) m).trans (hu.atNorm_le_full hJ ht _)

lemma full_gradSp (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    full J m (gradSp u) ≤ full J (m+1) u :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_gradSp hJ.isOpen (hJ.subset ht) m).trans (hu.atNorm_le_full hJ ht _)

lemma full_succ (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    full J (m+1) u ≤ full J 0 u + 4 * full J m (grad u) :=
  full_le hJ.ne fun _ ht =>
    (hu.atNorm_succ hJ.isOpen (hJ.subset ht) m).trans
      (add_le_add (hu.atNorm_le_full hJ ht _)
        (mul_le_mul_of_nonneg_left ((hu.grad hJ.isOpen).atNorm_le_full hJ ht _) (by norm_num)))

end Regular

/-! ## States -/

lemma state_congr (h : ∀ y, u =ᶠ[𝓝 (tx t y)] v) : state u t = state v t :=
  Prod.ext (funext fun y => (h y).eq_of_nhds)
    (funext fun y => congrFun (grad_congr (h y)) 0)

@[simp] lemma state_zero (t : ℝ) : state (0 : X → E) t = 0 :=
  Prod.ext rfl (funext fun _ => pd_const 0)

lemma state_neg (u : X → E) (t : ℝ) : state (-u) t = -state u t :=
  Prod.ext rfl (funext fun _ => pd_neg)

lemma Regular.state_add (hu : Regular I u) (hv : Regular I v)
    (hI : IsOpen I) (ht : t ∈ I) :
    state (u+v) t = state u t + state v t :=
  Prod.ext rfl (funext fun _ => pd_add (hu.diff hI ht) (hv.diff hI ht))

lemma Regular.state_sub (hu : Regular I u) (hv : Regular I v)
    (hI : IsOpen I) (ht : t ∈ I) :
    state (u-v) t = state u t - state v t :=
  Prod.ext rfl (funext fun _ => pd_sub (hu.diff hI ht) (hv.diff hI ht))

lemma state_const_smul (a : ℝ) (u : X → E) (t : ℝ) : state (a • u) t = a • state u t :=
  Prod.ext rfl (funext fun _ => pd_const_smul a)

@[simp] lemma cut_zero (χ : Y → ℝ) : cut χ (0 : State E) = 0 :=
  Prod.ext (smul_zero χ) (smul_zero χ)

lemma cut_add (χ : Y → ℝ) (d e : State E) : cut χ (d+e) = cut χ d + cut χ e :=
  Prod.ext (smul_add ..) (smul_add ..)

lemma cut_neg (χ : Y → ℝ) (d : State E) : cut χ (-d) = -cut χ d :=
  Prod.ext (smul_neg ..) (smul_neg ..)

lemma cut_sub (χ : Y → ℝ) (d e : State E) : cut χ (d-e) = cut χ d - cut χ e :=
  Prod.ext (smul_sub ..) (smul_sub ..)

lemma cut_smul (χ : Y → ℝ) (a : ℝ) (d : State E) : cut χ (a • d) = a • cut χ d :=
  Prod.ext (smul_comm ..) (smul_comm ..)

lemma energy_nonneg (m : ℕ) (d : State E) : 0 ≤ energy m d :=
  add_nonneg (spNorm_nonneg ..) (spNorm_nonneg ..)

lemma fst_le_energy (m : ℕ) (d : State E) : spNorm m d.1 ≤ energy m d :=
  le_add_of_nonneg_right (spNorm_nonneg ..)

lemma snd_le_energy (m : ℕ) (d : State E) : spNorm (m-1) d.2 ≤ energy m d :=
  le_add_of_nonneg_left (spNorm_nonneg ..)

@[simp] lemma energy_zero (m : ℕ) : energy m (0 : State E) = 0 := by simp [energy]

lemma energy_neg (m : ℕ) (d : State E) : energy m (-d) = energy m d :=
  congrArg₂ (· + ·) (spNorm_neg ..) (spNorm_neg ..)

lemma energy_sub_comm (m : ℕ) (d e : State E) : energy m (d-e) = energy m (e-d) := by
  rw [← energy_neg, neg_sub]

namespace GoodState

lemma energy_mono (hd : GoodState d) (h : k ≤ m) : energy k d ≤ energy m d :=
  add_le_add (hd.fst.spNorm_mono h) (hd.snd.spNorm_mono (Nat.sub_le_sub_right h _))

lemma eq_zero (hd : GoodState d) (h : energy m d ≤ 0) : d = 0 :=
  Prod.ext (hd.fst.eq_zero ((fst_le_energy _ _).trans h)) (hd.snd.eq_zero ((snd_le_energy _ _).trans h))

lemma energy_add (hd : GoodState d) (he : GoodState e) (m : ℕ) :
    energy m (d+e) ≤ energy m d + energy m e :=
  (add_le_add (hd.fst.spNorm_add he.fst m) (hd.snd.spNorm_add he.snd (m-1))).trans_eq
    (add_add_add_comm ..)

lemma energy_sub (hd : GoodState d) (he : GoodState e) (m : ℕ) :
    energy m (d-e) ≤ energy m d + energy m e := by
  simpa only [sub_eq_add_neg, energy_neg] using hd.energy_add he.neg m

lemma energy_tri (hd : GoodState d) (he : GoodState e) (m : ℕ) :
    energy m d ≤ energy m e + energy m (d-e) := by
  simpa only [add_sub_cancel] using he.energy_add (hd.sub he) m

lemma energy_smul (hd : GoodState d) (a : ℝ) (m : ℕ) :
    energy m (a • d) = |a| * energy m d :=
  (congrArg₂ (· + ·) (hd.fst.spNorm_const_smul a m)
    (hd.snd.spNorm_const_smul a (m-1))).trans (mul_add ..).symm

lemma energy_grad (hd : GoodState d) (hm : 1 ≤ m) :
    energy m (gradState d) ≤ energy (m+1) d :=
  add_le_add (hd.fst.spNorm_grad m)
    ((hd.snd.spNorm_grad (m-1)).trans (hd.snd.spNorm_mono (by omega)))

lemma energy_succ (hd : GoodState d) (m : ℕ) :
    energy (m+1) d ≤ energy 0 d + 3 * energy m (gradState d) := by
  unfold energy
  rw [mul_add, add_add_add_comm _ (spNorm (0-1) d.2)]
  exact add_le_add (hd.fst.spNorm_succ m)
    ((hd.snd.spNorm_mono (by omega)).trans (hd.snd.spNorm_succ (m-1)))

lemma energy_cut (hd : GoodState d) {χ : Y → ℝ} (hχ : Reg χ) (b : ∀ y, jnorm m χ y ≤ C) :
    energy m (Interior.cut χ d) ≤ 2^m * C * energy m d := by
  unfold energy
  rw [mul_add]
  refine add_le_add (hχ.spNorm_smul hd.fst b)
    ((hχ.spNorm_smul hd.snd fun y => (jnorm_mono (Nat.sub_le ..)).trans (b y)).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..))
    ((jnorm_nonneg ..).trans (b 0))) (spNorm_nonneg ..)

end GoodState

lemma Reg.grad_mul_sub {χ : Y → ℝ} (hχ : Reg χ) (hf : Reg f)
    (b : ∀ y, jnorm (m+1) χ y ≤ C) (hk : k ≤ m) :
    spNorm k (grad (χ • f) - χ • grad f) ≤ 2^m * C * spNorm k f := by
  have hc := (jnorm_nonneg ..).trans (b 0)
  refine spNorm_le_of ((hf.spNorm_ball k).lcmul (by positivity)) fun y => ?_
  refine (jnorm_pi_le_iff (((hχ.smul hf).grad.sub (hχ.smul hf.grad)).cd y)
    (mul_nonneg (by positivity) (jnorm_nonneg ..))).mpr fun i => ?_
  have e : (fun z => (grad (χ • f) - χ • grad f) z i) = pd i χ • f := by
    funext z
    exact congrFun (sub_eq_iff_eq_add'.mpr (grad_smul
      (hχ.smooth.differentiable (by simp) z) (hf.smooth.differentiable (by simp) z))) i
  rw [e]
  refine (jnorm_smul ((hχ.pd i).cd y) (hf.cd y)).trans
    (mul_le_mul_of_nonneg_right ?_ (jnorm_nonneg ..))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
    ((jnorm_mono hk).trans ((jnorm_pd (hχ.cd_succ y) i).trans (b y)))
    (jnorm_nonneg ..) (by positivity)

lemma GoodState.grad_cut (hd : GoodState d) {χ : Y → ℝ}
    (hχ : Reg χ) (b : ∀ y, jnorm (m+1) χ y ≤ C) :
    energy m (gradState (cut χ d) - cut χ (gradState d)) ≤ 2^m * C * energy m d := by
  unfold energy
  rw [mul_add]
  exact add_le_add (hχ.grad_mul_sub hd.fst b le_rfl)
    (hχ.grad_mul_sub hd.snd b (Nat.sub_le ..))

lemma Regular.energy_le (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) (hm : 1 ≤ m) :
    energy m (state u t) ≤ 2 * atNorm m u t := by
  rw [two_mul]
  exact add_le_add (hu.spNorm_slice hI ht m)
    (((hu.pd hI 0).spNorm_slice hI ht (m-1)).trans ((hu.atNorm_pd hI ht 0 (m-1)).trans
      (hu.atNorm_mono hI ht (by omega))))

lemma Regular.energy_full (hu : Regular I u) (hJ : Range I J) (ht : t ∈ J) (hm : 1 ≤ m) :
    energy m (state u t) ≤ 2 * full J m u :=
  (hu.energy_le hJ.isOpen (hJ.subset ht) hm).trans
    (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ ht m) (by norm_num))

/-! ## Tame estimates

Bulk slab estimates here work for smooth fields. For compositions, derivatives
through half the level can appear with high powers; derivatives strictly
above half the level appear only linearly.
-/

/-- Multiplicity bound for the composition estimate. -/
def mult (m : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.Iic m, (Fintype.card (OrderedFinpartition n) : ℝ)

lemma mult_pos (m : ℕ) : 0 < mult m :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

private lemma prod_aux (c : OrderedFinpartition n) (hn : n ≤ m)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (a : Fin c.length → ℝ) (ha : ∀ i, 0 ≤ a i)
    (lo : ∀ i, c.partSize i ≤ m/2 → a i ≤ A)
    (hi : ∀ i, a i ≤ B) :
    ∏ i, a i ≤ A^m * B := by
  have aux (s : Finset (Fin c.length)) (h : ∀ i ∈ s, c.partSize i ≤ m/2) :
      ∏ i ∈ s, a i ≤ A^m := by
    have kle := (s.card_le_univ.trans_eq (Fintype.card_fin _)).trans (c.length_le.trans hn)
    refine le_trans ?_ (pow_le_pow_right₀ hA kle)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => ha i) fun i hi => lo i (h i hi)
  have hp : 0 ≤ A^m := pow_nonneg (zero_le_one.trans hA) m
  by_cases h : ∀ i, c.partSize i ≤ m/2
  · exact (aux _ fun i _ => h i).trans (le_mul_of_one_le_right hp hB)
  obtain ⟨i, hi'⟩ := not_forall.mp h
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine mul_le_mul (aux _ fun j hj => ?_) (hi i) (ha i) hp
  have hs : ∑ k, c.partSize k = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hle : c.partSize j + c.partSize i ≤ n :=
    (Nat.add_le_add_right (Finset.single_le_sum (f := c.partSize) (by intros; exact Nat.zero_le _) hj)
      _).trans_eq ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans hs)
  omega

lemma jnorm_comp_tame {w : E → F} {φ : F → G} {x : E}
    (hφ : ContDiffAt ℝ m φ (w x)) (hw : ContDiffAt ℝ m w x)
    (b : jnorm m φ (w x) ≤ C)
    {A : ℝ} (hA : 1 ≤ A) (lo : jnorm (m/2) w x ≤ A) :
    jnorm m (φ ∘ w) x ≤ mult m * C * A^m * (1 + jnorm m w x) := by
  have b0 := (jnorm_nonneg ..).trans b
  have j1 : 1 ≤ 1 + jnorm m w x := le_add_of_nonneg_right (jnorm_nonneg ..)
  refine jnorm_le_iff.mpr fun n hn => ?_
  rw [iteratedFDeriv_comp hφ hw (Nat.cast_le.mpr hn)]
  have hc : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ mult m :=
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_Iic.mpr hn))
  rw [FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le ..).trans ?_
  rw [mul_assoc, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc
    (mul_nonneg b0 (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (zero_le_one.trans j1))))
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  refine (c.norm_compAlongOrderedFinpartition_le
    (iteratedFDeriv ℝ _ φ (w x)) (fun _ => iteratedFDeriv ℝ _ w x)).trans ?_
  exact mul_le_mul ((iteratedFDeriv_le_jnorm (c.length_le.trans hn)).trans b)
    (prod_aux c hn hA j1 _ (fun _ => norm_nonneg _)
      (fun _ hi => (iteratedFDeriv_le_jnorm hi).trans lo)
      (fun i => (iteratedFDeriv_le_jnorm ((c.partSize_le i).trans hn)).trans
        (le_add_of_nonneg_left zero_le_one)))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) b0

lemma jnorm_bilinear_tame {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : E →L[ℝ] F →L[ℝ] G) {u : D → E} {z : D → F} {x : D}
    (hu : ContDiffAt ℝ m u x) (hz : ContDiffAt ℝ m z x)
    (h : m ≤ k+n+1) {A B : ℝ} (a : jnorm k u x ≤ A) (b : jnorm n z x ≤ B) :
    jnorm m (fun y => L (u y) (z y)) x ≤
      ‖L‖ * 2^m * (A * jnorm m z x + B * jnorm m u x) := by
  have a0 := (jnorm_nonneg ..).trans a
  have b0 := (jnorm_nonneg ..).trans b
  have az := mul_nonneg a0 (jnorm_nonneg m z x)
  have bu := mul_nonneg b0 (jnorm_nonneg m u x)
  refine jnorm_le_iff.mpr fun j hj => ?_
  have jl : (j : ℕ∞ω) ≤ m := Nat.cast_le.mpr hj
  rw [mul_assoc]
  refine (norm_iteratedFDeriv_bilinear_le L (hu.of_le jl) (hz.of_le jl)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
    (add_nonneg az bu))
  have hs : (2:ℝ)^j = ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [hs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases ik : i ≤ k
  · exact le_add_of_le_of_nonneg (mul_le_mul
      ((iteratedFDeriv_le_jnorm ik).trans a)
      (iteratedFDeriv_le_jnorm (by omega)) (norm_nonneg _) a0) bu
  rw [mul_comm]
  rw [Finset.mem_range] at hi
  exact le_add_of_nonneg_of_le az (mul_le_mul
    ((iteratedFDeriv_le_jnorm (by omega)).trans b)
    (iteratedFDeriv_le_jnorm (by omega)) (norm_nonneg _) b0)

/-- Bound derivatives of an outer function on its compact argument range. -/
lemma outer_bound {K : Set E} (hK : IsCompact K) {φ : E → F}
    (hφ : ∀ y ∈ K, ContDiffAt ℝ m φ y) :
    ∃ C > 0, ∀ y ∈ K, jnorm m φ y ≤ C := by
  obtain ⟨C, h⟩ := (hK.image_of_continuousOn fun y hy =>
    (hφ y hy).continuousAt_jnorm.continuousWithinAt).bddAbove
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun y hy => (h ⟨y, hy, rfl⟩).trans (le_max_right ..)⟩

namespace Regular

lemma atNorm_comp_tame (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I)
    {φ : E → F} (hφ : ∀ y, ContDiffAt ℝ m φ (u (tx t y)))
    (b : ∀ y, jnorm m φ (u (tx t y)) ≤ C)
    {A : ℝ} (hA : 1 ≤ A) (lo : ∀ y, jnorm (m/2) u (tx t y) ≤ A) :
    atNorm m (φ ∘ u) t ≤ mult m * C * A^m * (1 + atNorm m u t) := by
  have c0 := (jnorm_nonneg ..).trans (b 0)
  have cost := mul_nonneg (mul_nonneg (mult_pos m).le c0)
    (pow_nonneg (zero_le_one.trans hA) m)
  refine atNorm_le_of (((vol_const zero_le_one).ladd (hu.atNorm_ball hI ht m)).lcmul cost)
    fun y => jnorm_comp_tame (hφ y) (hu.cd hI ht) (b y) hA (lo y)

lemma full_comp_tame (hu : Regular I u) (hJ : Range I J)
    {φ : E → F} (hφ : ∀ x ∈ slab J, ContDiffAt ℝ m φ (u x))
    (b : ∀ x ∈ slab J, jnorm m φ (u x) ≤ C)
    {A : ℝ} (hA : 1 ≤ A) (lo : ∀ x ∈ slab J, jnorm (m/2) u x ≤ A) :
    full J m (φ ∘ u) ≤ mult m * C * A^m * (1 + full J m u) := by
  refine full_le hJ.ne fun t ht => ?_
  have c0 := (jnorm_nonneg ..).trans (b (tx t 0) ht)
  have cost := mul_nonneg (mul_nonneg (mult_pos m).le c0)
    (pow_nonneg (zero_le_one.trans hA) m)
  exact (hu.atNorm_comp_tame hJ.isOpen (hJ.subset ht) (fun _ => hφ _ ht)
    (fun _ => b _ ht) hA (fun _ => lo _ ht)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (hu.atNorm_le_full hJ ht m) 1) cost)

lemma atNorm_bilinear_tame (hu : Regular I u) (hz : Regular I z)
    (L : E →L[ℝ] F →L[ℝ] G) (hI : IsOpen I) (ht : t ∈ I)
    (h : m ≤ k+n+1)
    {A B : ℝ} (a : ∀ y, jnorm k u (tx t y) ≤ A) (b : ∀ y, jnorm n z (tx t y) ≤ B) :
    atNorm m (fun x => L (u x) (z x)) t ≤
      ‖L‖ * 2^m * (A * atNorm m z t + B * atNorm m u t) := by
  have a0 := (jnorm_nonneg ..).trans (a 0)
  have b0 := (jnorm_nonneg ..).trans (b 0)
  exact atNorm_le_of
    ((((hz.atNorm_ball hI ht m).lcmul a0).ladd
      ((hu.atNorm_ball hI ht m).lcmul b0)).lcmul (by positivity))
    fun y => jnorm_bilinear_tame L (hu.cd hI ht) (hz.cd hI ht) h (a y) (b y)

lemma full_bilinear_tame (hu : Regular I u) (hz : Regular I z)
    (L : E →L[ℝ] F →L[ℝ] G) (hJ : Range I J)
    (h : m ≤ k+n+1)
    {A B : ℝ} (a : ∀ x ∈ slab J, jnorm k u x ≤ A) (b : ∀ x ∈ slab J, jnorm n z x ≤ B) :
    full J m (fun x => L (u x) (z x)) ≤
      ‖L‖ * 2^m * (A * full J m z + B * full J m u) := by
  refine full_le hJ.ne fun t ht => ?_
  have a0 := (jnorm_nonneg ..).trans (a (tx t 0) ht)
  have b0 := (jnorm_nonneg ..).trans (b (tx t 0) ht)
  exact (hu.atNorm_bilinear_tame hz L hJ.isOpen (hJ.subset ht)
    h (fun _ => a _ ht) (fun _ => b _ ht)).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hz.atNorm_le_full hJ ht m) a0)
      (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ ht m) b0)) (by positivity))

lemma atNorm_bilinear (hu : Regular I u) (hz : Regular I z)
    (L : E →L[ℝ] F →L[ℝ] G) (hI : IsOpen I) (ht : t ∈ I) (hm : 3 ≤ m) :
    atNorm m (fun x => L (u x) (z x)) t ≤
      ‖L‖ * 2^m * (2 * emb) * atNorm m u t * atNorm m z t := by
  have h : m/2+2 ≤ m := by omega
  refine (hu.atNorm_bilinear_tame hz L hI ht (by omega)
    (A := emb * atNorm m u t) (B := emb * atNorm m z t)
    (fun _ => hu.jnorm_le_at hI ht h) (fun _ => hz.jnorm_le_at hI ht h)).trans_eq ?_
  ring

lemma full_bilinear (hu : Regular I u) (hz : Regular I z)
    (L : E →L[ℝ] F →L[ℝ] G) (hJ : Range I J) (hm : 3 ≤ m) :
    full J m (fun x => L (u x) (z x)) ≤
      ‖L‖ * 2^m * (2 * emb) * full J m u * full J m z := by
  have h : m/2+2 ≤ m := by omega
  refine (hu.full_bilinear_tame hz L hJ (by omega)
    (fun _ hx => hu.jnorm_le hJ hx h) (fun _ hx => hz.jnorm_le hJ hx h)).trans_eq ?_
  ring

lemma atNorm_bilinear_left (hz : Regular I z) (L : E →L[ℝ] F →L[ℝ] G)
    (hI : IsOpen I) (ht : t ∈ I) (hu : ∀ y, ContDiffAt ℝ m u (tx t y))
    (b : ∀ y, jnorm m u (tx t y) ≤ C) :
    atNorm m (fun x => L (u x) (z x)) t ≤
      ‖L‖ * 2^m * C * atNorm m z t := by
  have c0 := (jnorm_nonneg ..).trans (b 0)
  refine atNorm_le_of ((hz.atNorm_ball hI ht m).lcmul (by positivity)) fun y =>
    (jnorm_bilinear L (hu y) (hz.cd hI ht)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b y) (by positivity))
    (jnorm_nonneg ..)

lemma full_bilinear_left (hz : Regular I z) (L : E →L[ℝ] F →L[ℝ] G)
    (hJ : Range I J) (hu : ∀ x ∈ slab J, ContDiffAt ℝ m u x)
    (b : ∀ x ∈ slab J, jnorm m u x ≤ C) :
    full J m (fun x => L (u x) (z x)) ≤
      ‖L‖ * 2^m * C * full J m z := by
  refine full_le hJ.ne fun t ht => ?_
  have c0 := (jnorm_nonneg ..).trans (b (tx t 0) ht)
  exact (hz.atNorm_bilinear_left L hJ.isOpen (hJ.subset ht)
    (fun _ => hu _ ht) (fun _ => b _ ht)).trans
    (mul_le_mul_of_nonneg_left (hz.atNorm_le_full hJ ht m) (by positivity))

end Regular

lemma full_comp {K : Set E} (hK : IsCompact K) {φ : E → F}
    (hφ : ∀ y ∈ K, ContDiffAt ℝ m φ y) (hm : 3 ≤ m) :
    ∃ C > 0, ∀ ⦃I J⦄, Range I J → ∀ ⦃u⦄, Regular I u →
      MapsTo u (slab J) K → full J m (φ ∘ u) ≤ C * (1 + full J m u)^(m+1) := by
  obtain ⟨C, c, b⟩ := outer_bound hK hφ
  have hm0 := mult_pos m
  have e0 := emb_pos
  refine ⟨mult m * C * (1+emb)^m, by positivity, fun I J hJ u hu he => ?_⟩
  have a := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right e0.le)
    (le_add_of_nonneg_right (full_nonneg J m u))
  have lo (x) (hx : x ∈ slab J) : jnorm (m/2) u x ≤ (1 + emb) * (1 + full J m u) :=
    (hu.jnorm_le hJ hx (m := m) (by omega)).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (le_add_of_nonneg_left zero_le_one) (full_nonneg ..) (by positivity))
  refine (hu.full_comp_tame hJ (fun _ hx => hφ _ (he hx))
    (fun _ hx => b _ (he hx)) a lo).trans_eq ?_
  rw [mul_pow, pow_succ (1+full J m u)]
  simp only [mul_assoc]

/-! ## Centered cube and spacetime volume -/

variable {a b : ℝ}

/-- Centered cube. -/
def cell : Set Y := {y | ‖y‖ ≤ 1/2}

/-- Volume on centered cube. -/
def vol₀ : Measure Y := volume.restrict cell

lemma compact_cell : IsCompact cell := by
  simpa only [Metric.closedBall, dist_zero_right] using! isCompact_closedBall (0 : Y) (1/2)

lemma mem_slabReps : x ∈ slabReps I ↔ x 0 ∈ I ∧ sp x ∈ cell := Iff.rfl

lemma tx_mem_slabReps : tx t y ∈ slabReps I ↔ t ∈ I ∧ y ∈ cell := by
  rw [mem_slabReps, tx_zero, sp_tx]

lemma slabReps_mono (h : J ⊆ I) : slabReps J ⊆ slabReps I :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma mp_tx : MeasurePreserving (fun z : ℝ × Y => tx z.1 z.2) volume volume := by
  let e := (txCLE 3).toHomeomorph.toMeasurableEquiv.symm
  refine MeasurePreserving.symm e ?_
  have he : (e : X → ℝ × Y) = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 := by
    funext x
    exact Prod.ext rfl (funext fun i => congrArg x (Fin.zero_succAbove i).symm)
  rw [he]
  exact volume_preserving_piFinSuccAbove _ _

lemma mp_reps (h : IsCompact J) :
    MeasurePreserving (fun z : ℝ × Y => tx z.1 z.2)
      ((volume.restrict J).prod vol₀) (volume.restrict (slabReps J)) := by
  have mp := mp_tx.restrict_preimage (isCompact_slabReps h).measurableSet
  rw [show (fun z : ℝ × Y => tx z.1 z.2) ⁻¹' slabReps J = J ×ˢ cell from
    Set.ext fun _ => tx_mem_slabReps] at mp
  rw [vol₀, Measure.prod_restrict]
  exact mp

lemma mp_center :
    MeasurePreserving (fun y : Y => y + (fun _ => -(1/2))) vol vol₀ := by
  let a : Y := fun _ => -(1/2)
  have h : (fun y : Y => y+a) ⁻¹' cell = cube := by
    ext y
    change ‖y+a‖ ≤ 1/2 ↔ 0 ≤ y ∧ y ≤ 1
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    change (∀ i, |y i + -(1/2)| ≤ 1/2) ↔ (∀ i, 0 ≤ y i) ∧ ∀ i, y i ≤ 1
    rw [← forall_and]
    refine forall_congr' fun i => ?_
    rw [abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [vol, ← h]
  exact (measurePreserving_add_right volume a).restrict_preimage compact_cell.measurableSet

instance : IsProbabilityMeasure vol₀ :=
  ⟨(mp_center.measure_preimage MeasurableSet.univ.nullMeasurableSet).symm.trans measure_univ⟩

lemma volume_reps (h : IsCompact J) : volume (slabReps J) = volume J := by
  have e := ((mp_reps h).measure_preimage MeasurableSet.univ.nullMeasurableSet).symm
  rw [Measure.restrict_apply_univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, measure_univ (μ := vol₀), mul_one, Measure.restrict_apply_univ] at e
  exact e

lemma real_reps (h : IsCompact J) :
    (volume.restrict (slabReps J)).real univ = volume.real J := by
  rw [Measure.real, Measure.restrict_apply_univ, volume_reps h]
  rfl

lemma integral_vol₀ (hf : IsPeriodic f) :
    ∫ y, f y ∂vol₀ = ∫ y, f y ∂vol :=
  (mp_center.integral_comp (Homeomorph.addRight _).measurableEmbedding f).symm.trans
    (hf.integral_translate _)

lemma ball_vol₀ (hf : IsPeriodic f) (hc : Continuous f) :
    L2 vol₀ f C ↔ L2 vol f C := by
  have hi₀ : Integrable (fun y => ‖f y‖^2) vol₀ :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact compact_cell
  have hi := integrable_vol (hc.norm.pow 2)
  have m₀ : (L2 vol₀).mem f := ⟨_, ball.lof_integrable_sq hi₀⟩
  have m : (L2 vol).mem f := ⟨_, ball.lof_integrable_sq hi⟩
  rw [L_valid.ball_iff, L_valid.ball_iff, and_iff_right m₀, and_iff_right m,
    L_norm hi₀, L_norm hi, integral_vol₀ (hf.comp (fun z => OneTwo.two.pow ‖z‖))]

lemma Reg.sp_cell (hf : Reg f) :
    L2 vol₀ (jnorm m f) C ↔ spNorm m f ≤ C := by
  rw [ball_vol₀ hf.per_jnorm hf.continuous_jnorm]
  exact ⟨spNorm_le_ball, (hf.spNorm_ball m).lmono⟩

lemma Regular.at_cell (hu : Regular I u) (hI : IsOpen I) (ht : t ∈ I) :
    L2 vol₀ (slice (jnorm m u) t) C ↔ atNorm m u t ≤ C := by
  rw [ball_vol₀ (hu.per_jnorm hI t ht) (hu.slice_cont hI ht)]
  exact ⟨atNorm_le_ball, (hu.atNorm_ball hI ht m).lmono⟩

/-! ## Bulk and slice norms -/

def bulk (J : Set ℝ) (m : ℕ) (u : X → E) : ℝ :=
  (L2 (volume.restrict (slabReps J))).norm (jnorm m u)

lemma bulk_nonneg (J : Set ℝ) (m : ℕ) (u : X → E) : 0 ≤ bulk J m u :=
  L_valid.norm_nonneg _

lemma bulk_le_ball (h : L2 (volume.restrict (slabReps J)) (jnorm m u) C) :
    bulk J m u ≤ C :=
  L_valid.norm_le h

lemma bulk_le_of (hJ : IsCompact J) {φ : X → ℝ}
    (h : L2 (volume.restrict (slabReps J)) φ C) (le : ∀ x ∈ slabReps J, jnorm m u x ≤ φ x) :
    bulk J m u ≤ C :=
  bulk_le_ball (h.ldom_ae_real ((ae_restrict_mem (isCompact_slabReps hJ).measurableSet).mono
    fun x hx => ⟨jnorm_nonneg .., le x hx⟩))

@[simp] lemma bulk_zero (J : Set ℝ) (m : ℕ) : bulk J m (0 : X → E) = 0 :=
  (congrArg (L2 (volume.restrict (slabReps J))).norm
    (show jnorm m (0 : X → E) = 0 from funext fun _ => jnorm_zero_fun)).trans L_valid.norm_zero

lemma bulk_neg (J : Set ℝ) (m : ℕ) (u : X → E) : bulk J m (-u) = bulk J m u :=
  congrArg (L2 _).norm (funext fun _ => jnorm_neg)

namespace Regular

lemma integrable_bulk (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    Integrable (fun x => ‖jnorm m u x‖^2) (volume.restrict (slabReps J)) :=
  (((hu.continuousOn_jnorm hJ.isOpen).mono
    (inter_subset_left.trans hJ.slab)).norm.pow 2).integrableOn_compact
      (isCompact_slabReps hJ.compact)

lemma bulk_ball (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    L2 (volume.restrict (slabReps J)) (jnorm m u) (bulk J m u) :=
  L_valid.self ⟨_, ball.lof_integrable_sq (hu.integrable_bulk hJ m)⟩

lemma bulk_sq (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    bulk J m u ^ 2 = ∫ x in slabReps J, jnorm m u x ^ 2 := by
  rw [bulk, L2_norm_sq (hu.integrable_bulk hJ m)]
  simp only [Real.norm_eq_abs, sq_abs]

lemma bulk_sq_time (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    bulk J m u ^ 2 = ∫ t in J, atNorm m u t ^ 2 := by
  let f := fun x => jnorm m u x ^ 2
  have hi : Integrable f (volume.restrict (slabReps J)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.integrable_bulk hJ m
  have mp := mp_reps hJ.compact
  have hij : Integrable (fun z : ℝ × Y => f (tx z.1 z.2)) ((volume.restrict J).prod vol₀) :=
    (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [hu.bulk_sq hJ]
  refine (mp.integral_comp (txCLE 3).toHomeomorph.measurableEmbedding f).symm.trans
    ((integral_prod _ hij).trans ?_)
  refine setIntegral_congr_fun hJ.compact.measurableSet fun t ht => ?_
  exact (integral_vol₀ ((hu.per_jnorm hJ.isOpen t (hJ.subset ht)).comp (· ^ 2))).trans
    (hu.atNorm_sq hJ.isOpen (hJ.subset ht) m).symm

lemma bulk_time (hu : Regular I u) (hJ : Range I J) :
    L2 (volume.restrict J) (atNorm m u) C ↔ bulk J m u ≤ C := by
  have hi : Integrable (fun t => ‖atNorm m u t‖^2) (volume.restrict J) :=
    (((hu.continuousOn_atNorm hJ.isOpen m).mono hJ.subset).norm.pow 2).integrableOn_compact
      hJ.compact
  rw [L_valid.ball_iff, and_iff_right (show (L2 (volume.restrict J)).mem (atNorm m u) from
    ⟨_, ball.lof_integrable_sq hi⟩)]
  have eq : (L2 (volume.restrict J)).norm (atNorm m u) = bulk J m u := by
    apply (sq_eq_sq₀ (L_valid.norm_nonneg _) (bulk_nonneg ..)).mp
    rw [L2_norm_sq hi, hu.bulk_sq_time hJ]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [eq]

lemma bulk_time_ball (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    L2 (volume.restrict J) (atNorm m u) (bulk J m u) :=
  (hu.bulk_time hJ).mpr le_rfl

lemma bulk_le (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    bulk J m u ≤ Real.sqrt (volume.real J) * full J m u := by
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hJ.compact.measure_lt_top⟩
  apply (hu.bulk_time hJ).mp
  rw [← measureReal_restrict_apply_univ]
  exact ball.lbound (full_nonneg ..) ((ae_restrict_mem hJ.compact.measurableSet).mono fun t ht =>
    (Real.norm_of_nonneg (atNorm_nonneg ..)).le.trans (hu.atNorm_le_full hJ ht _))

lemma bulk_mono (hu : Regular I u) (hJ : Range I J) (h : k ≤ m) :
    bulk J k u ≤ bulk J m u :=
  bulk_le_of hJ.compact (hu.bulk_ball hJ m) fun _ _ => jnorm_mono h

lemma bulk_subset (hu : Regular I u) (hJ : Range I J) {K : Set ℝ} (h : K ⊆ J) (m : ℕ) :
    bulk K m u ≤ bulk J m u :=
  bulk_le_ball ((hu.bulk_ball hJ m).lsubset (slabReps_mono h))

end Regular

/-! ## Time estimates -/

private lemma ftc {f : ℝ → E} {B : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (he : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ B t)
    (hc : ContinuousOn B (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ ‖f s‖ + ∫ z in Icc a b, B z := by
  refine (norm_le_insert' ..).trans (add_le_add_right ?_ _)
  suffices h : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      ‖f v - f u‖ ≤ ∫ z in Icc a b, B z by
    rcases le_total s t with st|ts
    · exact h _ hs _ ht st
    · exact (norm_sub_rev ..).le.trans (h _ ht _ hs ts)
  intro u hu v hv huv
  have sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hf : DifferentiableOn ℝ f (Icc u v) :=
    fun z hz => (hd z (sub hz)).differentiableWithinAt
  refine (norm_sub_le_integral_of_norm_deriv_le_of_le huv hf.continuousOn
    (hf.mono Ioo_subset_Icc_self)
    (.of_forall fun z hz => he z (sub (Ioo_subset_Icc_self hz)))
    ((hc.mono sub).intervalIntegrable_of_Icc huv)).trans ?_
  rw [intervalIntegral.integral_of_le huv]
  exact setIntegral_mono_set (hc.integrableOn_compact isCompact_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun z hz => (norm_nonneg _).trans (he z hz))
    (.of_forall fun _ hz => sub (Ioc_subset_Icc_self hz))

lemma jnorm_ftc (smooth : ∀ z ∈ Icc a b, ContDiffAt ℝ (↑(m+1 : ℕ)) u (tx z y))
    {s : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    jnorm m u (tx t y) ≤ jnorm m u (tx s y) + ∫ z in Icc a b, jnorm (m+1) u (tx z y) := by
  refine jnorm_le_iff.mpr fun k hk => ?_
  let F := iteratedFDeriv ℝ k u
  have hd (z) (hz : z ∈ Icc a b) : HasDerivAt (fun v => F (tx v y)) (pd 0 F (tx z y)) z :=
    hasDerivAt_tx_left ((smooth z hz).differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le hk)))
  refine (ftc (fun z hz => (hd z hz).differentiableAt)
    (B := fun z => jnorm (m+1) u (tx z y)) ?_ ?_ hs ht).trans
    (add_le_add_left (iteratedFDeriv_le_jnorm hk) _)
  · intro z hz
    rw [(hd z hz).deriv]
    exact (norm_pd_le ..).trans
      (norm_fderiv_iteratedFDeriv.le.trans (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hk)))
  · exact fun z hz => ((smooth z hz).continuousAt_jnorm.comp (f := fun t => tx t y)
      (continuousAt_id.tx continuousAt_const)).continuousWithinAt

namespace Regular

lemma bulk_column (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    L2 vol₀ (fun y => ∫ t in J, jnorm m u (tx t y))
      (Real.sqrt (volume.real J) * bulk J m u) := by
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hJ.compact.measure_lt_top⟩
  obtain ⟨b, hb, he⟩ := ((hu.bulk_ball hJ m).lmp (mp_reps hJ.compact)).lswap.lslice
  rw [← measureReal_restrict_apply_univ]
  exact (hb.lcmul (Real.sqrt_nonneg _)).ldom_ae (he.mono fun _ h =>
    h.lto1.lintegral.trans (le_abs_self _))

lemma full_from_slice (hu : Regular I u) (hJ : Range I (Icc a b)) (m : ℕ)
    (ht : t ∈ Icc a b) :
    full (Icc a b) m u ≤ atNorm m u t +
      Real.sqrt (volume.real (Icc a b)) * bulk (Icc a b) (m+1) u := by
  have h₁ := (hu.at_cell hJ.isOpen (hJ.subset ht) (m := m)).mpr le_rfl
  refine full_le hJ.ne fun s hs => (hu.at_cell hJ.isOpen (hJ.subset hs)).mp ?_
  exact (h₁.ladd (hu.bulk_column hJ (m+1))).ldom_ae_real
    (.of_forall fun y => ⟨jnorm_nonneg ..,
      jnorm_ftc (fun z hz => hu.cd hJ.isOpen (hJ.subset hz)) ht hs⟩)

lemma bulk_find_slice (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    ∃ t ∈ J, Real.sqrt (volume.real J) * atNorm m u t ≤ bulk J m u := by
  have hc := (hu.continuousOn_atNorm hJ.isOpen m).mono hJ.subset
  obtain ⟨t, ht, h⟩ := hJ.compact.exists_isMinOn hJ.ne hc
  refine ⟨t, ht, le_of_sq_le_sq ?_ (bulk_nonneg ..)⟩
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, hu.bulk_sq_time hJ]
  simpa only [setIntegral_const, smul_eq_mul] using!
    setIntegral_mono_on (continuousOn_const.integrableOn_compact hJ.compact)
      ((hc.pow 2).integrableOn_compact hJ.compact) hJ.compact.measurableSet
      (fun _ hs => pow_le_pow_left₀ (atNorm_nonneg ..) (h hs) 2)

lemma full_le_bulk (hu : Regular I u) (hJ : Range I (Icc a b)) (hab : a < b) (m : ℕ) :
    full (Icc a b) m u ≤ ((Real.sqrt (b-a))⁻¹ + Real.sqrt (b-a)) *
      bulk (Icc a b) (m+1) u := by
  obtain ⟨t, ht, h⟩ := hu.bulk_find_slice hJ m
  refine (hu.full_from_slice hJ m ht).trans ?_
  have v : volume.real (Icc a b) = b-a := Real.volume_real_Icc_of_le hab.le
  rw [v] at h ⊢
  rw [add_mul]
  exact add_le_add_left ((le_inv_mul_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hab))).mpr
    (h.trans (hu.bulk_mono hJ (Nat.le_succ m)))) _

/-! ## Bulk estimates -/

lemma bulk_add (hu : Regular I u) (hv : Regular I v) (hJ : Range I J) (m : ℕ) :
    bulk J m (u+v) ≤ bulk J m u + bulk J m v :=
  bulk_le_of hJ.compact ((hu.bulk_ball hJ m).ladd (hv.bulk_ball hJ m)) fun _ hx =>
    jnorm_add (hu.cd hJ.isOpen (hJ.slab hx.1)) (hv.cd hJ.isOpen (hJ.slab hx.1))

lemma bulk_sub (hu : Regular I u) (hv : Regular I v) (hJ : Range I J) (m : ℕ) :
    bulk J m (u-v) ≤ bulk J m u + bulk J m v := by
  simpa only [sub_eq_add_neg, bulk_neg] using hu.bulk_add hv.neg hJ m

lemma bulk_prodMk (hu : Regular I u) (hz : Regular I z) (hJ : Range I J) (m : ℕ) :
    bulk J m (fun x => (u x, z x)) ≤ bulk J m u + bulk J m z :=
  bulk_le_of hJ.compact ((hu.bulk_ball hJ m).ladd (hz.bulk_ball hJ m)) fun _ hx =>
    (jnorm_prodMk (hu.cd hJ.isOpen (hJ.slab hx.1)) (hz.cd hJ.isOpen (hJ.slab hx.1))).le.trans
      (max_le (le_add_of_nonneg_right (jnorm_nonneg ..)) (le_add_of_nonneg_left (jnorm_nonneg ..)))

lemma bulk_clm (hu : Regular I u) (hJ : Range I J) (L : E →L[ℝ] F) (m : ℕ) :
    bulk J m (fun x => L (u x)) ≤ ‖L‖ * bulk J m u :=
  bulk_le_of hJ.compact ((hu.bulk_ball hJ m).lcmul (norm_nonneg _)) fun _ hx =>
    jnorm_clm_comp L (hu.cd hJ.isOpen (hJ.slab hx.1))

lemma bulk_const_smul (hu : Regular I u) (hJ : Range I J) (a : ℝ) (m : ℕ) :
    bulk J m (a • u) = |a| * bulk J m u := by
  apply (sq_eq_sq₀ (bulk_nonneg ..) (mul_nonneg (abs_nonneg _) (bulk_nonneg ..))).mp
  rw [(hu.const_smul a).bulk_sq_time hJ, mul_pow, hu.bulk_sq_time hJ, ← integral_const_mul]
  exact setIntegral_congr_fun hJ.compact.measurableSet fun _ ht =>
    (congrArg (· ^ 2) (hu.atNorm_const_smul hJ.isOpen (hJ.subset ht) a m)).trans (mul_pow ..)

lemma bulk_pd (hu : Regular I u) (hJ : Range I J) (i : Fin 4) (m : ℕ) :
    bulk J m (pd i u) ≤ bulk J (m+1) u :=
  bulk_le_of hJ.compact (hu.bulk_ball hJ _) fun _ hx =>
    jnorm_pd (hu.cd_succ hJ.isOpen (hJ.slab hx.1)) i

lemma bulk_grad (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    bulk J m (grad u) ≤ bulk J (m+1) u :=
  bulk_le_of hJ.compact (hu.bulk_ball hJ _) fun _ hx =>
    jnorm_grad (hu.cd_succ hJ.isOpen (hJ.slab hx.1))

lemma bulk_gradSp (hu : Regular I u) (hJ : Range I J) (m : ℕ) :
    bulk J m (gradSp u) ≤ bulk J (m+1) u :=
  bulk_le_of hJ.compact (hu.bulk_ball hJ _) fun _ hx =>
    jnorm_gradSp (hu.cd_succ hJ.isOpen (hJ.slab hx.1))

lemma bulk_bilinear (hu : Regular I u) (hz : Regular I z)
    (L : E →L[ℝ] F →L[ℝ] G) (hJ : Range I J) (hm : 3 ≤ m) :
    bulk J m (fun x => L (u x) (z x)) ≤
      ‖L‖ * 2^m * (2 * emb) * full J m u * bulk J m z := by
  apply ((hu.bilinear hz L).bulk_time hJ).mp
  have := full_nonneg J m u
  have := emb_pos
  refine ((hz.bulk_time_ball hJ m).lcmul (by positivity)).ldom_ae_real ?_
  filter_upwards [ae_restrict_mem hJ.compact.measurableSet] with t ht
  exact ⟨atNorm_nonneg .., (hu.atNorm_bilinear hz L hJ.isOpen (hJ.subset ht) hm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu.atNorm_le_full hJ ht m)
      (by positivity)) (atNorm_nonneg ..))⟩

lemma bulk_bilinear_left (hz : Regular I z) (L : E →L[ℝ] F →L[ℝ] G)
    (hJ : Range I J) (hu : ∀ x ∈ slab J, ContDiffAt ℝ m u x)
    (b : ∀ x ∈ slab J, jnorm m u x ≤ C) :
    bulk J m (fun x => L (u x) (z x)) ≤
      ‖L‖ * 2^m * C * bulk J m z := by
  obtain ⟨t, ht⟩ := hJ.ne
  have c0 := (jnorm_nonneg ..).trans (b (tx t 0) ht)
  refine bulk_le_of hJ.compact ((hz.bulk_ball hJ m).lcmul (by positivity)) fun x hx =>
    (jnorm_bilinear L (hu x hx.1) (hz.cd hJ.isOpen (hJ.slab hx.1))).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b x hx.1) (by positivity))
    (jnorm_nonneg ..)

end Regular

lemma bulk_congr (hJ : IsCompact J) (h : ∀ x ∈ slab J, u =ᶠ[𝓝 x] v) :
    bulk J m u = bulk J m v := by
  have he : jnorm m u =ᵐ[volume.restrict (slabReps J)] jnorm m v :=
    (ae_restrict_mem (isCompact_slabReps hJ).measurableSet).mono fun x hx => jnorm_congr (h x hx.1)
  unfold bulk Gauge.norm
  exact congrArg sInf (Set.ext fun _ =>
    ⟨fun h' => ball.lcongr h' he, fun h' => ball.lcongr h' he.symm⟩)

/-! ## Plant range and reset -/

local notation "Z" => V 10
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Plant
variable (s : Plant P)

lemma isOpen_I : IsOpen s.I := isOpen_Ioo

lemma J_compact : IsCompact s.J := isCompact_Icc

lemma J_sub (ho : 0 < s.o) : s.J ⊆ s.I :=
  fun _ hx => ⟨lt_of_lt_of_le (by linarith only [ho]) hx.1,
    lt_of_le_of_lt hx.2 (by linarith only [ho])⟩

lemma zero_mem_J (ho : 0 < s.o) (hT : 4*s.o < s.T) : (0 : ℝ) ∈ s.J :=
  ⟨by linarith only [ho], by linarith only [ho, hT]⟩

lemma T_mem_J (ho : 0 < s.o) (hT : 4*s.o < s.T) : s.T ∈ s.J :=
  ⟨by linarith only [ho, hT], by linarith only [ho]⟩

protected lemma range (ho : 0 < s.o) (hT : 4*s.o < s.T) : Range s.I s.J :=
  ⟨s.isOpen_I, s.J_compact, ⟨_, s.zero_mem_J ho hT⟩, s.J_sub ho⟩

@[simp] lemma reset_zero : s.reset 0 = 0 := by simp [reset]

lemma reset_neg (w : X → Z) : s.reset (-w) = -s.reset w := by
  simp only [reset, state_neg, cut_neg]

lemma reset_const_smul (c : ℝ) (w : X → Z) : s.reset (c • w) = c • s.reset w := by
  simp only [reset, state_const_smul, cut_smul]

end Plant

namespace Regular
variable {s : Plant P} {w w' : X → Z}

protected lemma reset (hw : Regular s.I w) (ht : s.T ∈ s.I) (hχ : Reg s.χ) :
    GoodState (s.reset w) :=
  (hw.state s.isOpen_I ht).cut hχ

lemma reset_add (hw : Regular s.I w) (hw' : Regular s.I w') (ht : s.T ∈ s.I) :
    s.reset (w+w') = s.reset w + s.reset w' := by
  simp only [Plant.reset, hw.state_add hw' s.isOpen_I ht, cut_add]

lemma reset_sub (hw : Regular s.I w) (hw' : Regular s.I w') (ht : s.T ∈ s.I) :
    s.reset (w-w') = s.reset w - s.reset w' := by
  simp only [Plant.reset, hw.state_sub hw' s.isOpen_I ht, cut_sub]

end Regular

end Interior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
