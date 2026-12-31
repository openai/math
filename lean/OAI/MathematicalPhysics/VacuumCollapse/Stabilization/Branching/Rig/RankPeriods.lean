module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Bridge variations in the optical rank test

This is part of the periodic-ray calculation sketched,
for Md4–5. Uses actual flight insertions and contact invariance.
As throughout we work directly with dotted variations at a
hypothetical rank-test covector. Nothing here moves the metric
while preserving optical readings; the perturbing-and-preserving
iteration comes later, with finite regularity budgets.

* Generalities on block invariants and eigenvalues.
* Parabolic center step equations (`Axis`).
* `Arch`: application to Hb cells. Unstable plane calculations,
  and detuning and exponent response.
* `Play.detect`: shear tests chosen using caustic theory.
* `Match.bridges`: the bridge stage. After removing link and
  phase costs, detect bridge costs and rate rows one by one.

We use the canonical unit-momentum direction projection of full
phase throughout. Avoids quantitative return-map estimates or
comparisons across bridge charts.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
section
namespace Probe
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Bichar Filter Set
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Rig.Probe.FastFinite
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

-- Shortcuts for instance synthesis on cell spaces.

@[reducible] local instance (priority := 1001) : NormedSpace ℝ Hb.Side := by infer_instance
local instance (priority := 1001) : FiniteDimensional ℝ Hb.Side := by infer_instance

/-! ## Dotted log determinant -/
section

variable {M E : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : M} {D : Dot m}

lemma Dot.Has.log {x : M → ℝ} {dx : ℝ} (h : D.Has x dx) (hx : x m ≠ 0) :
    D.Has (fun z => Real.log (x z)) ((x m)⁻¹ * dx) := by
  have r := h.post (Real.contDiffAt_log.mpr hx)
  rw [(Real.hasDerivAt_log hx).hasFDerivAt.fderiv] at r
  rw [mul_comm]
  exact r

lemma Dot.Has.matrix_logdet {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {B C : Matrix ι ι ℝ}
    (h : D.Has A (A m * (B + C) - C * A m))
    (ha : (A m).det ≠ 0) :
    D.Has (fun z => Real.log (A z).det) B.trace := by
  have r := (h.post contDiff_det.contDiffAt).log ha
  have hi := isUnit_iff_ne_zero.mpr ha
  erw [fderiv_det_apply_of_ne_zero ha, inv_mul_cancel_left₀ ha, mul_sub,
      ← mul_assoc, Matrix.nonsing_inv_mul _ hi, one_mul, Matrix.trace_sub, Matrix.trace_add,
      ← mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hi, one_mul,
      add_sub_cancel_right] at r
  exact r

/-- If a block has variation induced by a rank-one transvection,
up to a commutator, its log determinant reads out the trace. -/
lemma Dot.Has.logdet {A : M → E →L[ℝ] E} {dA : E →L[ℝ] E}
    (h : D.Has A dA) (ha : (A m).det ≠ 0)
    (C : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (u : E)
    (eq : ∀ v, dA v = A m (ℓ v • u + C v) - C (A m v)) :
    D.Has (fun z => Real.log |(A z).det|) (ℓ u) := by
  let B := ℓ.smulRight u
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ] Matrix _ _ ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => LinearMap.toMatrix b b f.toLinearMap
        map_add' := fun f g => map_add (LinearMap.toMatrix b b) f.toLinearMap g.toLinearMap
        map_smul' := fun c f => map_smul (LinearMap.toMatrix b b) c f.toLinearMap }
  have comp (f g) : T (ContinuousLinearMap.comp f g) = T f * T g :=
    LinearMap.toMatrix_comp b b b f.toLinearMap g.toLinearMap
  have det (f) : (T f).det = f.det := LinearMap.det_toMatrix b f.toLinearMap
  have trace : (T B).trace = ℓ u := by
    apply Eq.trans _ (congrArg ℓ (b.sum_repr u))
    change (LinearMap.toMatrix b b B.toLinearMap).trace = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change (b.repr (ℓ (b i) • u)) i = _
    rw [map_smul, Finsupp.smul_apply, map_smul, smul_eq_mul, mul_comm, smul_eq_mul]
  have eq' : dA = (A m).comp (B + C) - C.comp (A m) := ContinuousLinearMap.ext eq
  have t : D.Has (fun z => T (A z)) (T dA) := h.clm T
  rw [eq', map_sub, comp, comp, map_add] at t
  simpa only [trace, det, Real.log_abs] using t.matrix_logdet (by rwa [det])

lemma Dot.Has.eval {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : M → E →L[ℝ] F} {dX}
    (h : D.Has X dX) (v : E) :
    D.Has (fun z => X z v) (dX v) :=
  h.clm (ContinuousLinearMap.apply ℝ _ v)

/-- Track the volume expansion of a block of right columns. `A` is
the monodromy (or other endomorphism of interest), `X` these columns,
`P` matching left rows at baseline. `A` times `X` gives `X` times a block
`B`. This identity is true to first order, as follows: near the baseline
we instead have A X = Y B where Y agrees with X to dotted order.
The dot of A is the effect of composing with a shear. -/
lemma Dot.Has.volume {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : M → F →L[ℝ] F} {X Y : M → E →L[ℝ] F} {B : M → E →L[ℝ] E} {dA dX}
    (hA : D.Has A dA) (hX : D.Has X dX) (hY : D.Has Y dX) (hy : Y m = X m)
    (hB : ContDiffAt ℝ 2 B m) (hb : (B m).det ≠ 0)
    (eq : ∀ᶠ z in 𝓝 m, ∀ v, A z (X z v) = Y z (B z v))
    (P : F →L[ℝ] E) (px : ∀ v, P (X m v) = v)
    (pa : ∀ v, P (A m v) = B m (P v))
    (ℓ : E →L[ℝ] ℝ) (u : F)
    (shear : ∀ v, dA (X m v) = ℓ v • A m u) :
    D.Has (fun z => Real.log |(B z).det|) (ℓ (P u)) := by
  have h := D.has hB
  apply h.logdet hb (P.comp dX)
  intro v
  have he : Y m (D.on B v) + dX (B m v) = A m (dX v) + dA (X m v) :=
    (hY.clm_apply (h.eval v)).unique <| (hA.clm_apply (hX.eval v)).congr
      (eq.mono fun z hz => (hz v).symm)
  rw [hy, shear] at he
  replace he := congrArg P he
  rw [map_add, px, map_add, pa, map_smul, pa, ← map_smul, add_comm (B m _), ← map_add] at he
  exact eq_sub_of_add_eq he

/-- Eigenvector version. -/
lemma Dot.Has.eigen
    {A : M → E →L[ℝ] E} {X : M → E} {r : M → ℝ} {dA}
    (hA : D.Has A dA)
    (hX : ContDiffAt ℝ 2 X m) (hr : ContDiffAt ℝ 2 r m)
    (eq : ∀ᶠ z in 𝓝 m, A z (X z) = Real.exp (r z) • X z)
    (P : E →L[ℝ] ℝ) (px : P (X m) = 1)
    (pa : ∀ v, P (A m v) = Real.exp (r m) * P v)
    (c : ℝ) (u : E) (shear : dA (X m) = c • A m u) :
    D.Has r (c * P u) := by
  let a z := Real.exp (r z)
  have ha : ContDiffAt ℝ 2 a m := hr.exp
  have hx := D.has hX
  have he : a m • D.on X + D.on a • X m = A m (D.on X) + dA (X m) :=
    ((D.has ha).smul hx).unique <| (hA.clm_apply hx).congr <| eq.mono fun _ h => h.symm
  replace he := congrArg P he
  rw [map_add, map_smul, map_smul, px, smul_eq_mul, smul_eq_mul, mul_one,
      shear, map_add, pa, map_smul, pa] at he
  have eq' : D.on a = a m * (c * P u) :=
    (add_left_cancel he).trans (mul_left_comm ..)
  have ha0 : a m ≠ 0 := Real.exp_ne_zero _
  have t := (D.has ha).log ha0
  rw [eq', inv_mul_cancel_left₀ ha0] at t
  simpa only [a, Real.log_exp] using t

end

lemma Joint.der {M E : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : M} {n : ℕ} {t : ℝ} {X : M → ℝ → E}
    (h : Joint (n+1) X m t) : Joint n (fun z => deriv (X z)) m t :=
  h.fd.clm_apply contDiffAt_const

/-! ## Parabolic center calculation

The axial curve `X(z)` has step map `f` under projective return `A`.
We use two rows of the step equation: value and first derivative at
axial parameter 0, where the derivative of `f` is 1 even off the
solution. When dot return is stationary on the orbit but changes the
linearization, we need to rule out motion of the center itself.
-/
section

variable {M E : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : M} {D : Dot m}

/-- Step along an axial curve, with parabolic simplicity. -/
structure Axis (m : M) (A : M → E → E) (X : M → ℝ → E)
    (f : M → ℝ → ℝ) (ℓ : E →L[ℝ] ℝ) : Prop where
  ret : Joint 3 A m (X m 0)
  curve : Joint 3 X m 0
  step : Joint 2 f m 0
  eq : ∀ᶠ z in 𝓝 m, ∀ᶠ t in 𝓝 0, A z (X z t) = X z (f z t)
  center : f m 0 = 0
  linear : ∀ᶠ z in 𝓝 m, deriv (f z) 0 = 1
  quadratic : deriv (deriv (f m)) 0 ≠ 0
  nonzero : ℓ (deriv (X m) 0) ≠ 0
  left : ∀ v, ℓ (fderiv ℝ (A m) (X m 0) v) = ℓ v
  simple : ∀ v, fderiv ℝ (A m) (X m 0) v = v → ∃ a : ℝ, v = a • deriv (X m) 0

namespace Axis

variable {A : M → E → E} {X : M → ℝ → E} {f : M → ℝ → ℝ} {ℓ : E →L[ℝ] ℝ}
    (h : Axis m A X f ℓ)

include h

private lemma value {x' : E} {d' : ℝ} {a' : E}
    (hx : D.Has (fun z => X z 0) x')
    (hd : D.Has (fun z => f z 0) d')
    (ha : D.Has (fun z => A z (X m 0)) a') :
    a' + fderiv ℝ (A m) (X m 0) x' = x' + d' • deriv (X m) 0 := by
  have hc : Joint 2 X m (f m 0) := by rw [h.center]; exact h.curve.trim (by decide)
  have hc := hd.chain hc (v' := x') (by simpa only [h.center])
  rw [h.center] at hc
  rw [← fderiv_apply_one_eq_deriv]
  have ht := hx.chain (h.ret.trim (by decide)) ha
  rw [← map_smul, smul_eq_mul, mul_one]
  exact ht.unique (hc.congr (h.eq.mono fun _ he => he.self_of_nhds))

/-- Detuning reads the component in the contact form. -/
lemma detune {a' : E} (ha : D.Has (fun z => A z (X m 0)) a') :
    D.Has (fun z => f z 0) (ℓ a' / ℓ (deriv (X m) 0)) := by
  have hx := D.has ((h.curve.trim (i := 2) (by decide)).param)
  have hd := D.has h.step.param
  have he := congrArg ℓ (h.value hx hd ha)
  rw [map_add, map_add, h.left, add_comm (ℓ a'), add_right_inj, map_smul, smul_eq_mul] at he
  rw [he, mul_div_cancel_right₀ _ h.nonzero]
  exact hd

omit [FiniteDimensional ℝ E] in
private lemma velocity :
    ∀ᶠ z in 𝓝 m, ∀ᶠ t in 𝓝 0,
      fderiv ℝ (A z) (X z t) (deriv (X z) t) =
        deriv (f z) t • deriv (X z) (f z t) := by
  have hc : Joint 3 X m (f m 0) := by rw [h.center]; exact h.curve
  have he : ∀ᶠ p : M × ℝ in 𝓝 (m, 0),
      Joint 3 A p.1 (X p.1 p.2) ∧ Joint 3 X p.1 p.2 ∧
      Joint 3 X p.1 (f p.1 p.2) ∧ Joint 2 f p.1 p.2 :=
    (((continuousAt_fst.prodMk h.curve.continuousAt).eventually h.ret.ev).and
      (h.curve.ev.and (((continuousAt_fst.prodMk h.step.continuousAt).eventually hc.ev).and
        h.step.ev)))
  rw [nhds_prod_eq] at he
  filter_upwards [h.eq, he.curry] with z hz hc'
  filter_upwards [hz.eventually_nhds, hc'] with t ht hreg
  obtain ⟨ha,hx,hx',hf⟩ := hreg
  have hl := (ha.baseline.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (hx.baseline.differentiableAt (by decide)).hasDerivAt
  have hr := (hx'.baseline.differentiableAt (by decide)).hasDerivAt.scomp t
    (hf.baseline.differentiableAt (by decide)).hasDerivAt
  exact hl.unique (hr.congr_of_eventuallyEq ht)

omit [FiniteDimensional ℝ E] in
private lemma nonflat :
    ℓ (fderiv ℝ (fderiv ℝ (A m)) (X m 0) (deriv (X m) 0) (deriv (X m) 0)) ≠ 0 := by
  have h1 := h.linear.self_of_nhds
  have x' := (h.curve.baseline.differentiableAt (by decide)).hasDerivAt
  have v' := ((Joint.der (n := 2) h.curve).baseline.differentiableAt (by decide)).hasDerivAt
  have f' := (h.step.baseline.differentiableAt (by decide)).hasDerivAt
  have g' := ((Joint.der (n := 1) h.step).baseline.differentiableAt (by decide)).hasDerivAt
  have hd := (Joint.fd (n := 2) h.ret).baseline.differentiableAt (by decide)
  have hl := (hd.hasFDerivAt.comp_hasDerivAt 0 x').clm_apply v'
  have hr := g'.smul (v'.scomp_of_eq 0 f' h.center.symm)
  have he := hl.unique (hr.congr_of_eventuallyEq h.velocity.self_of_nhds)
  dsimp only [Function.comp_apply] at he
  rw [add_comm, h.center, h1, one_smul, one_smul] at he
  replace he := congrArg ℓ he
  rw [map_add, map_add, h.left, add_right_inj, map_smul, smul_eq_mul] at he
  exact he.symm ▸ mul_ne_zero h.quadratic h.nonzero

/-- Shears do not move the axial center in the step equation. -/
lemma fixed {dA : E →L[ℝ] E} (ha : D.Has (fun z => A z (X m 0)) 0)
    (hda : D.Has (fun z => fderiv ℝ (A z) (X m 0)) dA)
    (hzero : ∀ v, ℓ (dA v) = 0) :
    D.Has (fun z => X z 0) 0 := by
  have hd := h.detune ha
  rw [map_zero, zero_div] at hd
  have hx := D.has ((h.curve.trim (i := 2) (by decide)).param)
  have he := h.value hx hd ha
  rw [zero_add, zero_smul, add_zero] at he
  obtain ⟨a, hv⟩ := h.simple _ he
  rw [hv] at hx
  suffices a = 0 by rwa [this, zero_smul] at hx
  have cv := Joint.der (n := 2) h.curve
  have hv := D.has cv.param
  have hl := (hx.chain (Joint.fd (n := 2) h.ret) hda).clm_apply hv
  have hr : D.Has (fun z => deriv (X z) (f z 0)) (D.on (fun z => deriv (X z) 0)) := by
    have cv' := cv
    rw [← h.center] at cv'
    have t := hd.chain cv' (D.has cv'.param)
    rwa [map_zero, add_zero, h.center] at t
  have ee := hl.unique (hr.congr (by
    filter_upwards [h.velocity, h.linear] with z he' h1
    rw [he'.self_of_nhds, h1, one_smul]))
  replace ee := congrArg ℓ ee
  rw [map_add, h.left, add_eq_left, map_smul, add_apply,
    smul_apply, map_add, hzero, zero_add, map_smul, smul_eq_mul] at ee
  exact (mul_eq_zero.mp ee).resolve_right h.nonflat

end Axis
end

open SmoothBranching.Hb hiding Phase
open ContinuousLinearMap

/-! ## The unstable plane and its dual

Use columns of directions at the center of a bridge cell. These
columns are already in full phase; the chosen directions are
represented by spatial unit momenta.
-/

namespace CellPlane

def columns (c : Hb.Cell) (u : BP) : Side →L[ℝ] Phase :=
  (fderiv ℝ c.dir u).comp (inr ..)

def rows (c : Hb.Cell) : Phase →L[ℝ] Side :=
  (snd ..).comp (fderiv ℝ c.coords (c.dir 0))

variable {c : Hb.Cell} {g : Met} {p : ℝ} (h : c.Valid p g)
include h

private lemma small : ‖(0 : BP)‖ < c.win.r := by rw [norm_zero]; exact h.chart.pos
private lemma outer : ‖(0 : BP)‖ ≤ c.win.outer := (small h).le.trans h.chart.larger.le

private lemma ev : ∀ᶠ u : BP in 𝓝 0, ‖u‖ ≤ c.win.r :=
  (continuous_norm.continuousAt.eventually (eventually_lt_nhds (small h))).mono
    fun _ hx => hx.le

variable [CellAPI]

private lemma diff {u : BP} (hu : ‖u‖ ≤ c.win.outer) :
    HasFDerivAt c.dir (fderiv ℝ c.dir u) u :=
  ((h.facts.cd_dir hu).differentiableAt (by decide)).hasFDerivAt

lemma contact (v) : taut (c.dir 0) (columns c 0 v) = 0 :=
  (h.facts.taut (s := .unstable) (x := 0) (by rw [norm_zero]; exact h.chart.pos.le) (0,v)).trans
    (mul_zero _)

lemma isotropic (v w) : dtaut (columns c 0 v) (columns c 0 w) = 0 := by
  let L : Side →L[ℝ] BP := inr ..
  let f := c.dir ∘ L
  have hf : ContDiffAt ℝ 1 f 0 :=
    ((h.facts.cd_dir (outer h)).of_le (by decide)).comp 0 L.contDiff.contDiffAt
  have ff {u} (hu : ‖L u‖ ≤ c.win.outer) : fderiv ℝ f u = columns c (L u) :=
    ((diff h hu).comp u L.hasFDerivAt).fderiv
  rw [← show fderiv ℝ f 0 = columns c 0 from ff (outer h)]
  refine dtaut_of_legendrian hf ?_ v w
  filter_upwards [(L.continuous.continuousAt (x := 0)).eventually (ev h)] with u hu t
  rw [ff (hu.trans h.chart.larger.le)]
  have nx : ‖((0 : ℝ), u)‖ ≤ c.win.r := by
    rw [← End.unstable.norm_embed]; exact hu
  exact (h.facts.taut (s := .unstable) nx (0,t)).trans (mul_zero _)

private lemma inside : c.inside (c.dir 0) :=
  h.facts.inside_dir (small h)
private lemma coordsD :
    HasFDerivAt c.coords (fderiv ℝ c.coords (c.dir 0)) (c.dir 0) :=
  ((h.facts.cd_coords (inside h)).differentiableAt (by decide)).hasFDerivAt

private lemma dual (v) :
    fderiv ℝ c.coords (c.dir 0) (fderiv ℝ c.dir 0 v) = v :=
  square (diff h (outer h)) (coordsD h) (hasFDerivAt_id _) (hasFDerivAt_id _)
    ((ev h).mono fun _ hu => h.facts.coords_dir (hu.trans h.chart.larger.le)) v

lemma left (v) : rows c (columns c 0 v) = v :=
  congrArg Prod.snd (dual h _)

lemma lives : Lives g 0 (c.dir 0) p :=
  h.facts.lives (outer h)

private lemma split (v : Phase) :
    fderiv ℝ c.dir 0 (fderiv ℝ c.coords (c.dir 0) v) =
      fderiv ℝ normed (c.dir 0) v := by
  have hd : HasFDerivAt c.dir (fderiv ℝ c.dir 0) (c.coords (c.dir 0)) := by
    rw [h.facts.coords_dir (outer h)]
    exact diff h (outer h)
  have hi : ∀ᶠ y in 𝓝 (c.dir 0), c.dir (c.coords y) = normed y :=
    Filter.mem_of_superset (h.facts.isOpen_inside.mem_nhds (inside h))
      (fun _ hy => h.facts.dir_coords hy)
  exact square (coordsD h) hd (hasFDerivAt_id _)
    (diff_normed (lives h).start.2).hasFDerivAt hi v

lemma rows_radial : rows c (radial (c.dir 0)) = 0 := by
  have he := dual h (fderiv ℝ c.coords (c.dir 0) (radial (c.dir 0)))
  rw [split h, fderiv_normed_radial (lives h).start.2, map_zero] at he
  exact congrArg Prod.snd he.symm

private lemma push (u) :
    phaseD (pRay g) 0 (c.dir 0) p (fderiv ℝ c.dir 0 u) =
      fderiv ℝ c.dir (c.chart.step 0) (fderiv ℝ c.chart.step 0 u) :=
  square (diff h (outer h)) (phaseD_deriv (lives h).p_cd1)
    ((h.chart.reg.cd_step _ (small h).le).differentiableAt (by decide)).hasFDerivAt
    (diff h (h.chart.step (small h).le).1.le)
    ((ev h).mono fun _ hu => h.facts.step hu) u

private lemma matrix (hz : c.chart.d = 0) (v) :
    phaseD (pRay g) 0 (c.dir 0) p v =
      fderiv ℝ c.dir 0 (fderiv ℝ c.chart.step 0 (fderiv ℝ c.coords (c.dir 0) v)) := by
  have he := push h (fderiv ℝ c.coords (c.dir 0) v)
  rw [h.chart.step_zero, hz, split h, fderiv_normed_unit (h.facts.unit 0),
    map_sub, map_smul, (lives h).p_phaseD_radial, smul_zero, sub_zero] at he
  exact he

variable [BridgeAPI]

lemma columns_return (v) :
    phaseD (pRay g) 0 (c.dir 0) p (columns c 0 v) =
      columns c (Hb.axis c.chart.d) (c.chart.blocks.2 v) := by
  have he := push h (bp 0 0 v)
  rw [h.d_step, map_zero, h.chart.step_zero] at he
  exact he

lemma rows_return (hz : c.chart.d = 0) (v) :
    rows c (phaseD (pRay g) 0 (c.dir 0) p v) = c.chart.blocks.2 (rows c v) := by
  rw [matrix h hz, rows, comp_apply, dual h]
  exact congrArg Prod.snd (h.d_step _ _ _)

lemma simple (hz : c.chart.d = 0) (v) (hv : phaseD (pRay g) 0 (c.dir 0) p v = v) :
    ∃ a : ℝ, v = a • fderiv ℝ c.dir 0 longitudinal := by
  obtain ⟨a,x,y,he⟩ : ∃ a x y, fderiv ℝ c.coords (c.dir 0) v = bp a x y :=
    ⟨_,_,_,rfl⟩
  rw [matrix h hz, he, h.d_step] at hv
  have eq := he
  rw [← hv, dual h] at eq
  have hx : c.chart.blocks.1 x = 0 := by
    have hx : c.chart.blocks.1 x = x := congrArg (fun z : BP => z.1.2) eq
    rw [hx]
    by_contra hn
    exact (h.chart.dynamics.hyper.stable x hn).ne (congrArg norm hx)
  have hy : c.chart.blocks.2 y = 0 := by
    have hy : c.chart.blocks.2 y = y := congrArg Prod.snd eq
    rw [hy]
    by_contra hn
    exact (h.chart.dynamics.hyper.unstable y hn).ne (congrArg norm hy.symm)
  refine ⟨a,hv.symm.trans ?_⟩
  rw [hx, hy, ← map_smul, show longitudinal = axisL 1 from rfl, ← map_smul,
    smul_eq_mul, mul_one]
  rfl

end CellPlane

/-! ## Smooth monodromy -/
section

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {m : M} {D : Dot m}

lemma Dot.Has.div_const {x : M → ℝ} {dx} (h : D.Has x dx) (c : ℝ) :
    D.Has (fun z => x z / c) (dx / c) := by
  simp only [div_eq_mul_inv]
  exact h.clm (ContinuousLinearMap.mul ℝ ℝ |>.flip c⁻¹)

lemma Dot.Has.still {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {u : M → X} (h : D.Has u 0) {F : M → X → Y} {x : X} (hx : u m = x)
    (hF : Joint 2 F m x) {v : Y} (hv : D.Has (fun z => F z x) v) :
    D.Has (fun z => F z (u z)) v := by
  subst x
  simpa only [map_zero, add_zero] using h.chain hF hv

variable [CompleteSpace M] {G : M → Met} {s p : ℝ} {e : Phase}

lemma Plots.path {n : ℕ} (h : Plots n G m) (l : Lives (G m) s e p) :
    Joint (n+2) (fun z x => ray (G z) s x p) m e :=
  h.compose l contDiffAt_id contDiffAt_const

lemma Plots.direction {n : ℕ} (h : Plots n G m) (l : Lives (G m) s e p) :
    Joint (n+2) (fun z x => pRay (G z) s x p) m e :=
  (cd_normed l.finish.2).comp (m,e) (h.path l)

lemma Plots.monodromy (h : Plots 1 G m) (l : Lives (G m) s e p) :
    Joint 2 (fun z x => phaseD (pRay (G z)) s x p) m e :=
  Joint.fd (n := 2) (h.direction l)

lemma Dot.Shear.exists_monodromy {u}
    (h : D.Shear G s e p u) (hg : Plots 1 G m) (l : Lives (G m) s e p) :
    ∃ A, D.Has (fun z => phaseD (pRay (G z)) s e p) A ∧
      ∀ x, A x = dtaut u x • phaseD (pRay (G m)) s e p u :=
  let hd := D.has (hg.monodromy l).param
  ⟨_, hd, fun x => (hd.eval x).unique <| h.projective (hg.of_le (by decide)) l x⟩

end

/-! ## Bridge series -/

open CellPlane

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A smooth family of bridge cells, tuned at the baseline. -/
structure Arch (G : M → Met) (m : M) (p : ℝ) (C : M → Hb.Cell) : Prop where
  plots : Plots 1 G m
  valid : ∀ᶠ z in 𝓝 m, (C z).Valid p (G z)
  zero : (C m).chart.d = 0
  dir : Joint 3 (fun z => (C z).dir) m 0
  step : Joint 3 (fun z => (C z).chart.step) m 0
  blocks : ContDiffAt ℝ 2 (fun z => (C z).chart.blocks.2) m

namespace Arch

variable {G : M → Met} {m : M} {p : ℝ} {C : M → Hb.Cell} {D : Dot m}

lemma of_plot [CellAPI] (hg : Plots 1 G m) (hv : ∀ᶠ z in 𝓝 m, (C z).Valid p (G z))
    (hz : (C m).chart.d = 0)
    {ι : Type} {n} {l : Filter ι} {c} (hc : TendsCellAt n l c C m) (hn : 3 ≤ n) :
    Arch G m p C :=
  let h := hv.self_of_nhds
  ⟨hg, hv, hz,
    (hc.cellPlot.dir (outer h)).contDiffAt.of_le (Nat.cast_le.mpr hn),
    (hc.chart.step 0 (small h).le).contDiffAt.of_le (Nat.cast_le.mpr hn),
    (hc.chart.blocks (n := 2) h.chart.pos.le hn).contDiffAt.snd⟩

variable (h : Arch G m p C)
include h

lemma base : (C m).Valid p (G m) :=
  h.valid.self_of_nhds

private lemma columns_reg : Joint 2 (fun z => columns (C z)) m 0 :=
  (Joint.fd (n := 2) h.dir).clm_comp contDiffAt_const

private lemma curve : Joint 3 (fun z a => (C z).dir (Hb.axis a)) m 0 :=
  h.dir.fun_comp (f := fun z => (z.1, axisL z.2)) (m,0) <|
    contDiffAt_fst.prodMk (axisL.contDiff.contDiffAt.comp _ contDiffAt_snd)

private lemma axial : Joint 2 (fun z => (C z).chart.f) m 0 :=
  ((h.step.trim (i := 2) (by decide)).fun_comp (f := fun z => (z.1, axisL z.2)) (m,0) <|
    contDiffAt_fst.prodMk (axisL.contDiff.contDiffAt.comp _ contDiffAt_snd)).fst.fst

private lemma der : deriv (fun a => (C m).dir (Hb.axis a)) 0 =
    fderiv ℝ (C m).dir 0 longitudinal :=
  let a : HasDerivAt Hb.axis longitudinal 0 := axisL.hasFDerivAt.hasDerivAt
  let hd : HasFDerivAt (C m).dir (fderiv ℝ (C m).dir 0) (Hb.axis 0) :=
    (h.dir.baseline.differentiableAt (by decide)).hasFDerivAt
  (hd.comp_hasDerivAt 0 a).deriv

variable [CellAPI]

lemma pitch : 0 < (C m).pitch 0 :=
  h.base.facts.pitch_pos (small h.base).le

private lemma slope :
    tautB ((C m).dir 0) (deriv (fun a => (C m).dir (Hb.axis a)) 0) = (C m).pitch 0 := by
  rw [h.der, ← taut_eq]
  exact (h.base.facts.taut (s := .stable) (x := 0) (by rw [norm_zero]; exact h.base.chart.pos.le)
    (1,0)).trans (mul_one _)

omit [CellAPI] in
lemma bridge [BridgeAPI] : AtBridge p (G m) ((C m).dir 0) (C m).chart.blocks :=
  h.base.bridge h.zero

variable [BridgeAPI] [CompleteSpace M]

private lemma spine :
    Axis m (fun z x => pRay (G z) 0 x p) (fun z a => (C z).dir (Hb.axis a))
      (fun z => (C z).chart.f) (tautB ((C m).dir 0)) where
  ret := h.plots.direction h.bridge.lives
  curve := h.curve
  step := h.axial
  eq := by
    filter_upwards [h.valid] with z hz
    filter_upwards [(axisL.continuous.continuousAt (x := 0)).eventually (ev hz)] with a ha
    rw [axisL_apply] at ha
    rw [hz.facts.step ha, hz.chart.step_axis (by rwa [norm_axis] at ha)]
  center := h.zero
  linear := h.valid.mono fun _ hv => hv.chart.dynamics.linear
  quadratic := by rw [h.base.chart.dynamics.quadratic]; norm_num
  nonzero := by rw [h.slope]; exact h.pitch.ne'
  left v := by
    have he := h.bridge.lives.taut_pRay v
    rw [pRay, h.bridge.fixed, h.bridge.unit, normed_eq h.bridge.unit, inv_one, one_mul,
      taut_eq, taut_eq] at he
    exact he
  simple v hv := by
    rw [h.der]
    exact simple h.base h.zero v hv

lemma detune {v} (hd : D.Has (fun z => ray (G z) 0 ((C m).dir 0) p) v) :
    D.Has (fun z => (C z).chart.d) (taut ((C m).dir 0) v / (C m).pitch 0) := by
  have hr := hd.post (cd_normed h.bridge.lives.finish.2)
  rw [h.bridge.fixed] at hr
  have he := h.spine.detune hr
  have ht := taut_normed h.bridge.lives.start.2 v
  rw [h.bridge.unit, normed_eq h.bridge.unit, inv_one, one_mul] at ht
  rw [h.slope, ← taut_eq, ht] at he
  exact he

lemma rate {u} (hs : D.Shear G 0 ((C m).dir 0) p u) :
    D.Has (fun z => (C z).chart.d) 0 ∧
    D.Has (fun z => (C z).chart.exponent)
      (dtaut u (columns (C m) 0 (rows (C m) u)) / 2) := by
  have hd := h.detune hs.value
  rw [taut_eq, map_zero, zero_div] at hd
  refine ⟨hd, ?_⟩
  obtain ⟨A, hA, eq⟩ := hs.exists_monodromy h.plots h.bridge.lives
  have h0 : D.Has (fun z => (C z).dir 0) 0 := by
    have hr := hs.value.post (cd_normed h.bridge.lives.finish.2)
    rw [map_zero] at hr
    refine h.spine.fixed hr hA fun v => ?_
    rw [eq, map_smul]
    exact (congrArg _ ((h.spine.left u).trans
      ((taut_eq _ _).symm.trans hs.contact))).trans (smul_zero _)
  have hM := h0.still rfl (h.plots.monodromy h.bridge.lives) hA
  have hX := D.has h.columns_reg.param
  have hf : D.Has (fun z => Hb.axis (C z).chart.d) 0 := hd.clm axisL
  have hf0 : Hb.axis (C m).chart.d = 0 := by rw [h.zero]; rfl
  have hY := hf.still hf0 h.columns_reg hX
  let L := (dtautB u).comp (columns (C m) 0)
  have L_eq (v) : dtaut u (columns (C m) 0 v) = L v := dtaut_eq ..
  rw [L_eq]
  exact (hM.volume hX hY (by rw [hf0]) h.blocks h.base.chart.dynamics.hyper.unstable_det
    (h.valid.mono fun _ hv => columns_return hv)
    _ (left h.base) (rows_return h.base h.zero)
    L u (fun v => by rw [eq, L_eq])).div_const 2

end Arch

end Probe
end
namespace Rank
open SmoothBranching SmoothBranching.Rig

open Branching.Rig.Probe SmoothBranching.Rig.Probe Probe.OnCell SmoothBranching.Cyl SmoothBranching.Code Filter Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Rig.Probe.FastFinite

attribute [local irreducible] Cyl.back MarkKit.sample MarkKit.source Sample.eval

/-! ## Reading a row covector -/

section

variable {ι : Type}

/-- A covector sees only selected entries. -/
def Only (L : (ι → ℝ) →ₗ[ℝ] ℝ) (p : ι → Prop) : Prop :=
  ∀ y, (∀ i, p i → y i = 0) → L y = 0

namespace Only

variable {L : (ι → ℝ) →ₗ[ℝ] ℝ} {p q : ι → Prop}

lemma all (h : ∀ i, p i) : Only L p :=
  fun _ hy => (congrArg L (show _ = 0 from funext fun i => hy i (h i))).trans (map_zero L)

lemma mono (h : Only L p) (hp : ∀ i, p i → q i) : Only L q :=
  fun _ hy => h _ (fun i hi => hy i (hp i hi))

lemma eq {x y : ι → ℝ} (h : Only L p) (he : ∀ i, p i → x i = y i) : L x = L y := by
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (fun i hi => sub_eq_zero.mpr (he i hi))

lemma inter (h : Only L p) (h' : Only L q) : Only L (fun i => p i ∧ q i) := by
  classical
  intro y hy
  exact (h.eq (y := fun i => if p i then y i else 0)
    (fun i hi => (ite_eq_left hi).symm)).trans <|
    h' _ (fun i hi => if hpi : p i then (ite_eq_left hpi).trans (hy i ⟨hpi,hi⟩) else ite_eq_right hpi)

lemma zero (h : Only L p) (hf : ∀ i, ¬p i) : L = 0 :=
  LinearMap.ext fun y => h y fun i hi => False.elim (hf i hi)

/-- Forget entries detected one by one. -/
lemma shrink [Fintype ι] (h : Only L p)
    (tests : ∀ i, p i → ¬q i →
      ∃ x, L x = 0 ∧ x i ≠ 0 ∧ ∀ j, p j → j ≠ i → x j = 0) :
    Only L q := by
  classical
  intro y hy
  rw [← Finset.univ_sum_single y, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p i
  · by_cases hi' : q i
    · rw [hy i hi', Pi.single_zero, map_zero]
    obtain ⟨x,hx,hn,he⟩ := tests i hi hi'
    have h0 : L ((y i / x i) • x) = 0 := by rw [map_smul, hx, smul_zero]
    refine (h.eq ?_).trans h0
    intro j hj
    rw [Pi.smul_apply]
    obtain rfl|hji := eq_or_ne j i
    · rw [Pi.single_eq_same, smul_eq_mul, div_mul_cancel₀ _ hn]
    · rw [Pi.single_eq_of_ne hji, he j hj hji, smul_zero]
  · exact h _ (fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _)

lemma detect [Fintype ι]
    (tests : ∀ i, ∃ x, L x = 0 ∧ x i ≠ 0 ∧ ∀ j, j ≠ i → x j = 0) :
    L = 0 := by
  apply zero (p := fun _ => False) _ (fun _ => id)
  apply (all (p := fun _ => True) (fun _ => trivial)).shrink
  simpa

end Only
end

namespace Match

/-! ## Logic metrics untouched -/

variable (w : Match)

lemma s_z (u : w.M) : (w.s u).z = w.z := by
  unfold s MarkKit.sample; rfl
lemma s_g (u : w.M) : (w.s u).g = w.G u := by
  unfold s MarkKit.sample; rfl

variable {a : Gate} (ha : a ∈ w.j.c.emitters)
include ha

lemma logic : logicEvent w.z a = logicEvent w.q.knob a := by
  have h : Compatible w.j w.q w.z := w.mount.kit.represents.compatible
  exact congrArg₂ tx
    (h _ (w.j.mem_keys.mpr (.inr ((Circuit.mem_emitters _).mp ha).1)) id)
    (funext fun _ => h _ (w.j.mem_keys.mpr (.inr ha)) id)

lemma s_gate (u : w.M) : (w.s u).gate a = logicEvent w.q.knob a := by
  unfold s MarkKit.sample
  rw [← w.logic ha]
  exact ite_eq_right ((Circuit.mem_emitters _).mp ha).2

lemma s_frame (u : w.M) :
    (w.s u).frame a = Spin.repair (w.G u (logicEvent w.q.knob a)) (rawFrame w.z a) := by
  rw [← w.s_gate ha u]
  unfold s MarkKit.sample
  exact ite_eq_right ((Circuit.mem_emitters _).mp ha).2

lemma s_scale (u : w.M) :
    (w.s u).scale a = Spin.size (w.G u (logicEvent w.q.knob a)) ((rawFrame w.z a).col 0) := by
  rw [← w.s_gate ha u]
  unfold s MarkKit.sample
  rfl

private lemma metric_eq [ReadingAPI] {u : w.M}
    (hu : w.G u =ᶠ[𝓝 (logicEvent w.q.knob a)] w.G w.g) (i j k) :
    (w.s u).eval w.j.d 0 (.metric a i j k) =
      (w.s w.g).eval w.j.d 0 (.metric a i j k) := by
  have h0 := hu.self_of_nhds
  have hc : (w.s u).chart w.j.d a = (w.s w.g).chart w.j.d a := by
    funext y
    simp only [Sample.chart, w.s_gate ha, w.s_frame ha, w.s_z, h0]
  have ht := (ReadingAPI.cd_chart (w.s w.g) w.j.d a).continuous.tendsto 0
  rw [ReadingAPI.chart_zero, w.s_gate ha] at ht
  rw [Sample.eval, Sample.eval]
  refine congrFun (Taylor.coeff_congr ?_) k
  filter_upwards [ht.eventually hu] with y hy
  simp only [Sample.metric, w.s_gate ha, w.s_scale ha, h0, hc, w.s_g, physical, hy]

omit ha

lemma metric_off [ReadingAPI] [MarkAPI] {Z} {D : Dot w.g} (h : D.In (away Z))
    {i j k} (hr : Row.metric a i j k ∈ w.j.rows)
    (hz : a ∈ w.j.c.emitters → ofI (logicEvent w.q.knob a) ∈ Z) :
    w.row D ⟨_, hr⟩ = 0 :=
  let ha := (mem_rows.mp hr).2.1
  (w.hasRow D ⟨_, hr⟩).zero_off h <|
    off_mem.mono fun _ hu => w.metric_eq ha (offI hu (hz ha)) i j k

end Match

/-! ## Pure shears

Arbitrary pairing on a plane with simultaneous nonvanishing seen by
the chosen rows, via caustic theory.
-/
section

variable {p n : ℕ} {m : Probe.Cell p n} {s q : ℝ} {c : Ch} {e : Phase}
    {goal : Dot m → Set (V 4) → Prop}

lemma Play.detect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Play c s e q goal) (hn : 10 ≤ n)
    (l : Lives (chamber c m) s e q)
    (X : E →L[ℝ] Phase) (P : Phase →L[ℝ] E)
    (dim : Module.finrank ℝ E = 2)
    (hcontact : ∀ v, taut e (X v) = 0) (hiso : ∀ v w, dtaut (X v) (X w) = 0)
    (left : ∀ v, P (X v) = v) (hrad : P (radial e) = 0)
    (ℓ : E →L[ℝ] ℝ) (hne : ℓ ≠ 0) :
    ∃ D Z t r u, goal D Z ∧ Hit D Z c s e q t 2 (-(1/2)) r 0 ∧
      D.Shear (chamber c) s e q u ∧ (∀ v, dtaut u (X v) = ℓ v) ∧ ℓ (P u) ≠ 0 := by
  obtain ⟨lo,hi,hlt,hsub,h⟩ := h
  obtain ⟨t,ht,r,u,hu,hpair,hne⟩ :
      ∃ t ∈ Ioo lo hi, ∃ r u, phaseD (ray (chamber c m)) s e t u = (0,r) ∧
        (∀ v, dtaut u (X v) = ℓ v) ∧ ℓ (P u) ≠ 0 := by
    have hp : Bichar.Plane e X := by
      refine ⟨⟨hiso, fun v a hv => ?_⟩,dim,hcontact⟩
      rw [← left v, hv, map_smul, hrad, smul_zero]
    let ψ := ℓ.comp P
    have eq (v) : ψ (X v) = ℓ v := congrArg ℓ (left v)
    have hn : ∃ v, ψ (X v) ≠ 0 := by
      by_contra! hf
      exact hne (ContinuousLinearMap.ext fun v => (eq v).symm.trans (hf v))
    obtain ⟨S,hS,hd⟩ := hp.detection (chamber c m) s ψ (by simp [ψ, hrad]) hn
    obtain ⟨t,ht,hout⟩ := Set.not_subset.mp (fun he => hlt.not_ge
      (Cardinal.Real.Ioo_countable_iff.mp (hS.mono he)))
    have lt := l.sub (hsub ht)
    obtain ⟨_,r,hr,hne⟩ := hd t hout lt
    obtain ⟨u,hu⟩ := lt.bijective_phaseD.2 (0,r)
    rw [← hu, lt.back_phaseD] at hne
    refine ⟨t,ht,r,u,hu,fun v => ?_,hne⟩
    rw [← lt.symplectic, hu, dtaut_vertical rfl]
    exact (hr v).trans (eq v)
  obtain ⟨D,Z,hg,hh⟩ := h t ht 2 hn (-(1/2)) r 0 (fun _ => rfl)
  refine ⟨_,_,_,_,u,hg,hh,?_,hpair,hne⟩
  obtain ⟨_,_,hs,_⟩ := hh
  exact hs.toShear hu

open Probe.CellPlane

/-- Rate test detects the trace. -/
lemma Play.bridge [CellAPI]
    {b : Hb.Cell} (hv : b.Valid q (chamber c m))
    (h : Play c 0 (b.dir 0) q goal) (hn : 10 ≤ n) :
    ∃ D Z u, goal D Z ∧ D.In (away Z) ∧
      D.Shear (chamber c) 0 (b.dir 0) q u ∧
      dtaut u (columns b 0 (rows b u)) ≠ 0 := by
  obtain ⟨ℓ,hne⟩ : ∃ ℓ : Side →L[ℝ] ℝ, ℓ ≠ 0 := exists_ne 0
  obtain ⟨D,Z,t,r,u,hg,hh,hs,hpair,hne'⟩ :=
    h.detect hn (lives hv) (columns b 0) (rows b) (by simp [Side])
      (contact hv) (isotropic hv) (left hv) (rows_radial hv) ℓ hne
  exact ⟨D,Z,u,hg,hh.support,hs,by rwa [hpair]⟩

end

/-! ## Bridge stage

Input: the spin cost has vanished, the row cost sees only rate
and metric entries. Output: bridge cost vanishes, rate entries can
also be forgotten.
-/

def isMetric : Row → Prop
  | .metric .. => True
  | _ => False

def nonPhase : Row → Prop
  | .rate .. | .metric .. => True
  | _ => False

namespace Match

variable (w : Match)

/-- What we'll need here for red privacy. -/
def KeepsRed : Prop :=
  ∀ {Z} {D : Dot w.g}, D.In (away Z) →
    (∀ t ∈ Icc 0 w.j.P, ofI (Frame.point (w.G w.g) w.q.source t) ∈ Z) →
    w.redL (w.red D) = 0

def Sees (p : Row → Prop) : Prop :=
  Only w.rowL (fun i => p i)

private def output (i : w.j.c.nodes) (D : Dot w.g) (Z : Set (V 4)) : Prop :=
  D.In (away Z) →
  w.bridgeL (w.bridge D) + w.rowL (w.row D) = 0 ∧
  (∀ j, j ≠ i → w.bridge D j = 0) ∧
  (∀ r : w.j.rows, nonPhase r → r.val ≠ .rate i → w.row D r = 0)

variable [CellAPI] [MarkAPI]

lemma arch (i : w.j.c.nodes) : Arch w.G w.g w.j.P (w.cell i) :=
  Arch.of_plot ((w.plots .i).of_le (by omega))
    (w.run.accepts.mono fun _ hz => hz.valid.cell i i.property)
    (w.mount.kit.calibrated.zero i i.property)
    (w.run.detunePlot.cell i i.property) (by omega)

variable [ReadingAPI]

private lemma bridge_play (hr : w.KeepsRed) (hs : w.spinL = 0) (i : w.j.c.nodes) :
    Play .i 0 ((w.cell i w.g).dir 0) w.j.P (w.output i) := by
  have hb := w.clear.bridge i i.property
  rw [← uIcc_of_le w.P.le] at hb -- also protection!
  have hl := CellPlane.lives (w.arch i).base
  have he : (w.cell i w.g).dir 0 = w.q.bridge i :=
    w.mount.kit.represents.bridge i i.property
  obtain ⟨lo,hi,hlt,hsub,h⟩ := hb.play w.rules hl (by intros; rw [he]; rfl)
  refine ⟨lo,hi,hlt,hsub,fun t ht k hk C r σ hσ => ?_⟩
  obtain ⟨D,Z,⟨h0,hb,hm,hred,hside⟩,hh⟩ := h t ht k hk C r σ hσ
  refine ⟨D,Z,fun hZ => ⟨?_,fun j hji => ?_,?_⟩,hh⟩
  · rw [uIcc_of_le w.P.le] at hred
    simpa only [w.held_side D hZ hside, map_zero, zero_add,
      hr hZ hred, hs, LinearMap.zero_apply, add_zero] using w.balance D h0
  · exact w.detune_off hZ j (hb j j.property (fun he => hji (Subtype.ext he)))
  · rintro ⟨r,hr⟩ hnp hne
    cases r with
    | metric a => exact w.metric_off hZ hr (hm a)
    | rate j =>
      have hj := (mem_rows.mp hr).2
      exact w.rate_off hZ hj hr (hb j hj fun he => hne (congrArg Row.rate he))
    | _ => exact False.elim hnp

variable [BridgeAPI]

theorem bridges (hr : w.KeepsRed) (hs : w.spinL = 0)
    (h : w.Sees nonPhase) : w.Sees isMetric ∧ w.bridgeL = 0 := by
  have hn : 10 ≤ w.n := by have := w.levels; omega
  have hm : w.Sees isMetric := by
    apply Only.shrink h
    rintro ⟨r,hr'⟩ hnp hnm
    obtain ⟨i,rfl⟩ : ∃ i : w.j.c.nodes, r = Row.rate i := by
      cases r with
      | rate i => exact ⟨⟨i,(mem_rows.mp hr').2⟩,rfl⟩
      | metric => exact False.elim (hnm trivial)
      | _ => exact False.elim hnp
    obtain ⟨D,Z,u,hg,hZ,hshear,hne⟩ := (w.bridge_play hr hs i).bridge (w.arch i).base hn
    obtain ⟨hd,hx⟩ := (w.arch i).rate hshear
    obtain ⟨hbal,hb,hy⟩ := hg hZ
    have hz : w.bridge D = 0 := funext fun j => by
      obtain rfl|hne := eq_or_ne j i
      · exact (w.hasBridge D j).unique hd
      exact hb j hne
    rw [hz,map_zero,zero_add] at hbal
    refine ⟨_,hbal,?_,fun r hr hne => hy r hr (fun he => hne (Subtype.ext he))⟩
    have ht := (hx.div_const w.j.P).sub (Dot.Has.const (w.j.d.rate i))
    rw [(w.hasRow D ⟨_, hr'⟩).unique
      (ht.congr (.of_forall (w.rate_formula i))), sub_zero]
    exact div_ne_zero (div_ne_zero hne (by norm_num)) w.P.ne'
  refine ⟨hm,Only.detect fun i => ?_⟩
  obtain ⟨D,Z,v,hg,hZ,hv,hne⟩ := (w.bridge_play hr hs i).value (by omega)
  obtain ⟨hbal,hb,hy⟩ := hg hZ
  have hy0 : w.rowL (w.row D) = 0 := by
    apply hm
    rintro ⟨r,hr'⟩ hm'
    cases r with
    | metric => exact hy _ trivial (by intro h; cases h)
    | _ => exact False.elim hm'
  rw [hy0, add_zero] at hbal
  refine ⟨_,hbal,?_,hb⟩
  rw [(w.arch i).bridge.fixed] at hne
  rw [(w.hasBridge D i).unique ((w.arch i).detune hv), hne]
  exact div_ne_zero one_ne_zero (w.arch i).pitch.ne'

end Match
end Rank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
