module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Derivative rules for paths

`open scoped PathEst` activates `est` rules for `HasDerivWithinAt` over
the reals (derivative output inferred; if requested explicitly, a final
equality side goal may remain). As usual for `est`, supply subpath facts
as `HasDerivWithinAt` hypotheses with exactly the same time/domain, and
prefer explicit lambdas. For a composition with `g`, a low priority rule
uses `Moves g` (`DifferentiableAt` as fallback side goal).

Also adds matrix rules for `Moves` under this scope. No changes to `CAt`
or other predicates. Intended as a non-public import.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {d e m : ℕ}

section
variable {p v : E} {A : E → Mat d e} {a a' : Mat d e}

@[scoped est] theorem moves_tp (h : Moves A p v a a') :
    Moves (fun x => (A x).tp) p v a.tp a'.tp :=
  Moves.pi fun _ => Moves.pi fun _ => (h.apply _).apply _

@[scoped est] theorem moves_mv {X₀ : E → X e} {x x' : X e}
    (h : Moves A p v a a') (k : Moves X₀ p v x x') :
    Moves (fun z => (A z).mv (X₀ z)) p v (a.mv x) (a.mv x' + a'.mv x) :=
  Moves.pi fun i => (h.apply i).dot k

@[scoped est] theorem moves_mm {B : E → Mat e m} {b b' : Mat e m}
    (h : Moves A p v a a') (k : Moves B p v b b') :
    Moves (fun x => (A x).mm (B x)) p v (a.mm b) (a.mm b' + a'.mm b) :=
  Moves.pi fun i => Moves.pi fun j => (h.apply i).dot ((moves_tp k).apply j)

@[scoped est] theorem moves_bil {u : E → X d} {w : E → X e} {x x' : X d} {y y' : X e}
    (h : Moves A p v a a') (hx : Moves u p v x x') (hy : Moves w p v y y') :
    Moves (fun z => (A z).bil (u z) (w z)) p v (a.bil x y)
      (a.bil x y' + a'.bil x y + a.bil x' y) := by
  simp only [Mat.bil_eq_dot, ← dotProduct_add]
  exact hx.dot (moves_mv h hy)

@[scoped est] theorem moves_inv {A : E → Mat d} {a a' : Mat d}
    (h : Moves A p v a a') (ha : a.det ≠ 0) :
    Moves (fun x => (A x).inv) p v a.inv (a.dInv a') :=
  h.trans ⟨(Mat.smoothAt_inv ha).differentiableAt (by simp), rfl, Mat.fderiv_inv ha a'⟩

@[scoped est] theorem moves_det {A : E → Mat d} {a a' : Mat d}
    (h : Moves A p v a a') (ha : a.det ≠ 0) :
    Moves (fun x => (A x).det) p v a.det (a.det * (a.inv.mm a').tr) :=
  h.trans ⟨Mat.smooth_det.contDiffAt.differentiableAt (by simp), rfl, Mat.fderiv_det ha a'⟩

end

attribute [scoped estimate f -f'] HasDerivWithinAt

attribute [scoped est 2000] hasDerivWithinAt_const hasDerivWithinAt_id
attribute [scoped est]
  HasDerivWithinAt.fun_add HasDerivWithinAt.fun_sub HasDerivWithinAt.fun_neg
  HasDerivWithinAt.fun_mul HasDerivWithinAt.fun_smul HasDerivWithinAt.fun_pow
  HasDerivWithinAt.fun_div HasDerivWithinAt.fun_inv HasDerivWithinAt.clm_apply
  HasDerivWithinAt.sqrt HasDerivWithinAt.prodMk HasDerivWithinAt.fun_sum
attribute [scoped est 1500] HasDerivWithinAt.div_const

variable {I : Set ℝ} {t : ℝ}

@[scoped est_weaken] theorem within_change {u : ℝ → E} {v w : E}
    (h : HasDerivWithinAt u v I t) (e : v = w) :
    HasDerivWithinAt u w I t := e ▸ h

@[scoped est 2000] theorem within_id : HasDerivWithinAt (fun x => x) 1 I t :=
  hasDerivWithinAt_id ..

@[scoped est 10] theorem within_moves {u : ℝ → E} {v : E} {g : E → F} {y w : F}
    (h : HasDerivWithinAt u v I t) (hg : Moves g (u t) v y w) :
    HasDerivWithinAt (fun x => g (u x)) w I t := by
  rw [← hg.velocity]
  exact hg.diff.hasFDerivAt.comp_hasDerivWithinAt t h

@[scoped est] theorem within_comp {u : ℝ → E} {v : E} {g : E → F} {y w : F}
    (h : HasDerivWithinAt u v I t) (hg : Moves g (u t) v y w) :
    HasDerivWithinAt (g ∘ u) w I t := within_moves (g := g) (u := u) h hg

@[scoped est 1500] theorem within_clm (L : E →L[ℝ] F) {u : ℝ → E} {v : E}
    (h : HasDerivWithinAt u v I t) :
    HasDerivWithinAt (fun x => L (u x)) (L v) I t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t h

@[scoped est 500] theorem within_pi {ι : Type} [Fintype ι] {u : ι → ℝ → E} {v : ι → E}
    (h : ∀ i, HasDerivWithinAt (u i) (v i) I t) :
    HasDerivWithinAt (fun x i => u i x) v I t := hasDerivWithinAt_pi.mpr h

@[scoped est 300] theorem within_eval {ι : Type} [Fintype ι] {u : ℝ → ι → E} {v : ι → E}
    (h : HasDerivWithinAt u v I t) (i : ι) :
    HasDerivWithinAt (fun x => u x i) (v i) I t := hasDerivWithinAt_pi.mp h i

@[scoped est] theorem within_dot {ι : Type} [Fintype ι] {u v : ℝ → ι → ℝ} {a b : ι → ℝ}
    (hu : HasDerivWithinAt u a I t) (hv : HasDerivWithinAt v b I t) :
    HasDerivWithinAt (fun x => u x ⬝ᵥ v x) (u t ⬝ᵥ b + a ⬝ᵥ v t) I t := by
  unfold dotProduct
  rw [add_comm, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (within_eval hu i).fun_mul (within_eval hv i)

@[scoped est] theorem within_cons {u : ℝ → ℝ} {v : ℝ → X d} {a : ℝ} {b : X d}
    (hu : HasDerivWithinAt u a I t) (hv : HasDerivWithinAt v b I t) :
    HasDerivWithinAt (fun x => X.cons (u x) (v x)) (X.cons a b) I t := by
  refine hasDerivWithinAt_pi.mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => simp only [X.cons_zero]; exact hu
  | succ i => simp only [X.cons_succ]; exact within_eval hv i

variable {A : ℝ → Mat d e} {a : Mat d e}

@[scoped est] theorem within_mv {u : ℝ → X e} {v : X e}
    (h : HasDerivWithinAt A a I t) (k : HasDerivWithinAt u v I t) :
    HasDerivWithinAt (fun x => (A x).mv (u x)) ((A t).mv v + a.mv (u t)) I t := by
  exact within_pi fun i => within_dot (within_eval h i) k

@[scoped est] theorem within_mm {B : ℝ → Mat e m} {b : Mat e m}
    (h : HasDerivWithinAt A a I t) (k : HasDerivWithinAt B b I t) :
    HasDerivWithinAt (fun x => (A x).mm (B x)) ((A t).mm b + a.mm (B t)) I t := by
  have col (j : Fin m) : HasDerivWithinAt (fun x i => B x i j) (fun i => b i j) I t :=
    within_pi fun i => within_eval (within_eval k i) j
  exact within_pi fun i => within_pi fun j => within_dot (within_eval h i) (col j)

@[scoped est] theorem within_bil {u : ℝ → X d} {v : ℝ → X e} {x : X d} {y : X e}
    (h : HasDerivWithinAt A a I t) (hu : HasDerivWithinAt u x I t)
    (hv : HasDerivWithinAt v y I t) :
    HasDerivWithinAt (fun s => (A s).bil (u s) (v s))
      ((A t).bil (u t) y + a.bil (u t) (v t) + (A t).bil x (v t)) I t := by
  simp only [Mat.bil_eq_dot, ← dotProduct_add]
  exact within_dot hu (within_mv h hv)

/-- Compute a derivative using `est`. Use
`have h := PathEst.within I t (fun x => ...)`. -/
theorem within (I : Set ℝ) (t : ℝ) (u : ℝ → E) {v : E}
    (h : HasDerivWithinAt u v I t := by est) : HasDerivWithinAt u v I t := h

/-- As `within`, returning a `HasDerivAt` from a within-univ calculation. -/
theorem full (t : ℝ) (u : ℝ → E) {v : E}
    (h : HasDerivWithinAt u v Set.univ t := by est) : HasDerivAt u v t :=
  hasDerivWithinAt_univ.mp h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
