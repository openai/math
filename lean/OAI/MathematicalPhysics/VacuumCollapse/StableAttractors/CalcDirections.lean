module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lines, slices and translations

* `DifferentiableAt.along_path`: chain rule with evaluation point equality.
  `.along_line` is `HasFDerivAt.hasLineDerivAt` in ordinary `HasDerivAt` form.
  These are convenient for composing with other `HasDerivAt` formulas or extracting
  identities for components of `fderiv` via uniqueness.
* `.along_left`, `.along_right` for a product with ℝ; `.along_time` for X.
* Partial derivatives commute with translations and preserve periodicity.
* Regularity/convergence under `X.cons` and `X.tail`: `.xcons`, `.xtail`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open StableAttractors

section Path

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : ℝ} {x : E} {f : E → F}

theorem Extensions.DifferentiableAt.along_path (hf : DifferentiableAt ℝ f x)
    {p : ℝ → E} {v : E} (hp : HasDerivAt p v t) (e : p t = x) :
    HasDerivAt (fun s => f (p s)) (fderiv ℝ f x v) t :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq t hp e.symm

theorem hasDerivAt_affine (x v : E) (t : ℝ) : HasDerivAt (fun s => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

open StableAttractors.Extensions

theorem Extensions.DifferentiableAt.along_line (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 :=
  hf.along_path (hasDerivAt_affine ..) (by simp)

theorem hasDerivAt_pair_left (t : ℝ) (x : E) :
    HasDerivAt (fun s => (s, x)) (1, 0) t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)

theorem hasDerivAt_pair_right (x : E) (t : ℝ) :
    HasDerivAt (fun s => (x, s)) (0, 1) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)

theorem Extensions.DifferentiableAt.along_left {f : ℝ × E → F}
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  hf.along_path (hasDerivAt_pair_left t x) rfl

theorem Extensions.DifferentiableAt.along_right {f : E × ℝ → F}
    (hf : DifferentiableAt ℝ f (x, t)) :
    HasDerivAt (fun s => f (x, s)) (fderiv ℝ f (x, t) (0, 1)) t :=
  hf.along_path (hasDerivAt_pair_right x t) rfl

variable {p : ℝ → E × F} {v : E × F}

theorem Extensions.HasDerivAt.fst_val (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => (p s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hp

theorem Extensions.HasDerivAt.snd_val (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => (p s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hp

end Path

open StableAttractors.Extensions

section X

variable {d : ℕ} {t : ℝ}

theorem Extensions.HasDerivAt.xcons {f : ℝ → ℝ} {g : ℝ → X d} {f' : ℝ} {g' : X d}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => X.cons (f s) (g s)) (X.cons f' g') t :=
  (X.consEquiv d).hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)

theorem Extensions.HasDerivAt.xtail {f : ℝ → X (d+1)} {v : X (d+1)}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => X.tail (f s)) (X.tail v) t :=
  (X.tailL d).hasFDerivAt.comp_hasDerivAt t hf

theorem X.cons_one_zero : X.cons 1 0 = axis (X (d+1)) 0 := by
  change X.cons 1 0 = (Pi.single 0 1 : X (d+1))
  ext i
  cases i using Fin.cases <;> simp

theorem X.hasDerivAt_time (t : ℝ) (x : X d) :
    HasDerivAt (fun s => X.cons s x) (axis _ 0) t :=
  X.cons_one_zero ▸ (hasDerivAt_id' t).xcons (hasDerivAt_const t x)

theorem Extensions.DifferentiableAt.along_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X (d+1) → F} {x : X d} (hf : DifferentiableAt ℝ f (X.cons t x)) :
    HasDerivAt (fun s => f (X.cons s x)) (pd 0 f (X.cons t x)) t :=
  hf.along_path (X.hasDerivAt_time t x) rfl

end X

section Translate

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Extensions.Function.Periodic.fderiv_real {f : E → F} {t : E}
    (hp : Function.Periodic f t) : Function.Periodic (fderiv ℝ f) t := by
  intro x
  rw [← fderiv_comp_add_right, funext hp]

variable [Axes E ι]

theorem pd_comp_add_right (i : ι) (f : E → F) (t : E) :
    pd i (fun x => f (x + t)) = fun x => pd i f (x + t) :=
  funext fun _ => by rw [pd, fderiv_comp_add_right]; rfl

theorem pds_comp_add_right (w : List ι) (f : E → F) (t : E) :
    pds w (fun x => f (x + t)) = fun x => pds w f (x + t) := by
  induction w with
  | nil => rfl
  | cons i w ih => change pd i (pds w _) = _; rw [ih, pd_comp_add_right]; rfl

theorem Extensions.Function.Periodic.pd {f : E → F} {t : E}
    (hp : Function.Periodic f t) (i : ι) : Function.Periodic (pd i f) t := by
  intro x
  unfold StableAttractors.pd
  rw [hp.fderiv_real x]

theorem Extensions.Function.Periodic.pds {f : E → F} {t : E}
    (hp : Function.Periodic f t) (w : List ι) : Function.Periodic (pds w f) t := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact ih.pd i

end Translate

section Spatial
open _root_.Filter Topology

variable {d : ℕ} {E : Type*} {x : E}
  {f : E → ℝ} {g : E → X d} {h : E → X (d+1)}
  {l : Filter E} {t : ℝ} {y : X d} {z : X (d+1)}

theorem Extensions.Filter.Tendsto.xcons (hf : Tendsto f l (𝓝 t)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun a => X.cons (f a) (g a)) l (𝓝 (X.cons t y)) :=
  (X.continuous_cons.tendsto _).comp (hf.prodMk_nhds hg)

theorem Extensions.Filter.Tendsto.xtail (hh : Tendsto h l (𝓝 z)) :
    Tendsto (fun a => X.tail (h a)) l (𝓝 (X.tail z)) :=
  (X.continuous_tail.tendsto _).comp hh

section
variable [TopologicalSpace E]

theorem Extensions.Continuous.xcons (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => X.cons (f a) (g a)) :=
  X.continuous_cons.comp (hf.prodMk hg)

theorem Extensions.Continuous.xtail (hh : Continuous h) :
    Continuous (fun a => X.tail (h a)) :=
  X.continuous_tail.comp hh

theorem Extensions.ContinuousAt.xcons (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => X.cons (f a) (g a)) x :=
  X.continuous_cons.continuousAt.comp (hf.prodMk hg)

theorem Extensions.ContinuousAt.xtail (hh : ContinuousAt h x) :
    ContinuousAt (fun a => X.tail (h a)) x :=
  X.continuous_tail.continuousAt.comp hh

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

theorem Extensions.ContDiff.xcons (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun a => X.cons (f a) (g a)) :=
  X.contDiff_cons.comp (hf.prodMk hg)

theorem Extensions.ContDiff.xtail (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun a => X.tail (h a)) :=
  X.contDiff_tail.comp hh

theorem Extensions.ContDiffAt.xcons (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun a => X.cons (f a) (g a)) x :=
  X.contDiff_cons.contDiffAt.comp x (hf.prodMk hg)

theorem Extensions.ContDiffAt.xtail (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun a => X.tail (h a)) x :=
  X.contDiff_tail.contDiffAt.comp x hh

theorem Extensions.DifferentiableAt.xcons (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun a => X.cons (f a) (g a)) x :=
  X.differentiable_cons.differentiableAt.comp x (hf.prodMk hg)

theorem Extensions.DifferentiableAt.xtail (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (fun a => X.tail (h a)) x :=
  X.differentiable_tail.differentiableAt.comp x hh

end Spatial

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
