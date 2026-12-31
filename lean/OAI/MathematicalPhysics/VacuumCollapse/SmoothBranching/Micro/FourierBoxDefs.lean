module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Operator boxes

Support conditions for operators on arrays; submatrices; differentiation in time.

Our operators are total linear maps. Thus `InSupp s T` means the operator *itself*
factors through restriction to `s`, not just its matrix.

`opFunctional L` applies a scalar functional to a family of operators, coordinatewise
for **each** input. In particular we define the total derivative `dop` this way, using
a scalar Hamel extension of `deriv`. It commutes with linear operations when the
interchange involves only finitely many coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate

variable {I J E : Type}

@[expose] section

/-- Restricting input to `s` has no effect. -/
def InSupp (s : Set I) (T : Op I J) : Prop :=
  T ∘ₗ projOp s = T

/-- Output always supported in `s`. -/
def OutSupp (s : Set J) (T : Op I J) : Prop :=
  projOp s ∘ₗ T = T

/-- Operator between two coordinate blocks. -/
structure Box (s : Set I) (t : Set J) (T : Op I J) : Prop where
  inp : InSupp s T
  out : OutSupp t T

/-- Matrix restriction to two (typically finite) coordinate blocks. -/
def subMat (s : Set I) (t : Set J) : Op I J →ₗ[ℂ] Matrix t s ℂ where
  toFun T := Matrix.of fun j i => mat T j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Include a matrix as an operator, extending by zero. -/
def inclMat (s : Set I) (t : Set J) : Matrix t s ℂ →ₗ[ℂ] Op I J := by
  classical
  refine liftK ∘ₗ {
    toFun := fun M j i =>
      if h : j ∈ t ∧ i ∈ s then M ⟨j, h.1⟩ ⟨i, h.2⟩ else 0
    map_add' := fun _ _ => funext fun j => funext fun i => ?_
    map_smul' := fun _ _ => funext fun j => funext fun i => ?_
  }
  · rw [Pi.add_apply, Pi.add_apply]
    split
    · rfl
    · exact (add_zero _).symm
  · rw [Pi.smul_apply, Pi.smul_apply]
    split
    · rfl
    · exact (smul_zero _).symm

/-- Apply a scalar linear functional to a family of arrays. -/
def arrFunctional (L : Arr E →ₗ[ℂ] ℂ) : (E → Arr I) →ₗ[ℂ] Arr I where
  toFun x i := L (fun e => x e i)
  map_add' x y := funext fun i => map_add L (fun e => x e i) (fun e => y e i)
  map_smul' c x := funext fun i => map_smul L c (fun e => x e i)

/-- Apply a scalar linear functional to a family of operators. -/
def opFunctional (L : Arr E →ₗ[ℂ] ℂ) : (E → Op I J) →ₗ[ℂ] Op I J where
  toFun T := arrFunctional L ∘ₗ LinearMap.pi T
  map_add' T S := LinearMap.ext fun x => map_add (arrFunctional L) (T · x) (S · x)
  map_smul' c T := LinearMap.ext fun x => map_smul (arrFunctional L) c (T · x)

end

private theorem tdiff_aux (t : ℝ) :
    ∃ g : Arr ℝ →ₗ[ℂ] ℂ, (∀ f, DifferentiableAt ℝ f t → g f = deriv f t) ∧
      ∀ f, g (star f) = star (g f) := by
  -- Symmetrize as for hsum.
  let V : Submodule ℂ (Arr ℝ) := {
    carrier := {f | DifferentiableAt ℝ f t}
    zero_mem' := differentiableAt_const _
    add_mem' := fun hf hg => DifferentiableAt.add hf hg
    smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c
  }
  let d : V →ₗ[ℂ] ℂ := {
    toFun := fun f => deriv f.val t
    map_add' := fun x y => deriv_add x.2 y.2
    map_smul' := fun c x => deriv_const_smul c x.2
  }
  obtain ⟨g, hg⟩ := d.exists_extend
  have h (x) (hx : DifferentiableAt ℝ x t) : g x = deriv x t :=
    DFunLike.congr_fun hg ⟨x, hx⟩
  let u : Arr ℝ →ₗ[ℂ] ℂ := {
    toFun := fun x => (g x + star (g (star x))) / 2
    map_add' := fun _ _ => by
      rw [star_add, map_add, map_add, star_add]
      ring
    map_smul' := fun _ _ => by
      rw [star_smul, map_smul, map_smul, star_smul, star_star,
        ← smul_add, smul_eq_mul, mul_div_assoc]
      rfl
  }
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    change (g x + star (g (star x))) / 2 = _
    rw [h x hx, h (star x) hx.star, show deriv (star x) t = star (deriv x t) from deriv.star,
      star_star]
    ring
  · intro x
    change (g (star x) + star (g (star (star x)))) / 2 = star ((g x + star (g (star x))) / 2)
    simp [add_comm]

/-- Linear extension of `deriv` at a fixed time. -/
def tdiff (t : ℝ) : Arr ℝ →ₗ[ℂ] ℂ := (tdiff_aux t).choose

theorem tdiff_eq {t : ℝ} {f : Arr ℝ} (h : DifferentiableAt ℝ f t) :
    tdiff t f = deriv f t := (tdiff_aux t).choose_spec.1 _ h

theorem tdiff_star (t : ℝ) (f : Arr ℝ) :
    tdiff t (star f) = star (tdiff t f) := (tdiff_aux t).choose_spec.2 _

@[expose] section

/-- Array time derivative. -/
def darr : (ℝ → Arr I) →ₗ[ℂ] (ℝ → Arr I) :=
  LinearMap.pi fun t => arrFunctional (tdiff t)

/-- Operator time derivative, taking values in the same total operators. -/
def dop : (ℝ → Op I J) →ₗ[ℂ] (ℝ → Op I J) :=
  LinearMap.pi fun t => opFunctional (tdiff t)

/-- Coordinatewise differentiability of an array curve. -/
def ArrDiffAt (x : ℝ → Arr I) (t : ℝ) : Prop :=
  ∀ i, DifferentiableAt ℝ (fun r => x r i) t

/-- Pointwise differentiability of an operator curve on *every* fixed input. -/
def OpDiffAt (T : ℝ → Op I J) (t : ℝ) : Prop :=
  ∀ x j, DifferentiableAt ℝ (fun r => T r x j) t

/-- Interval integral extended linearly to all functions. -/
def hinterval (a b : ℝ) : Arr ℝ →ₗ[ℂ] ℂ :=
  hintegral (volume.restrict (Set.Ioc a b)) -
    hintegral (volume.restrict (Set.Ioc b a))

/-- Interval integral extended linearly on array curves. -/
def arrInt (a b : ℝ) : (ℝ → Arr I) →ₗ[ℂ] Arr I :=
  arrFunctional (hinterval a b)

/-- Interval integral extended linearly on operator curves. -/
def opInt (a b : ℝ) : (ℝ → Op I J) →ₗ[ℂ] Op I J :=
  opFunctional (hinterval a b)

/-- Spatial delta test vector (plane coefficients). -/
def oscTest {n : ℕ} (y : V n) : Arr (Λ n) :=
  fun k => conj (osc k y)

/-- Physical-space kernel, fiber matrix, no convergence assumptions
(used with finite mode operators). -/
def physKernel {n : ℕ} (T : FOp n I J) (x y : V n) : Matrix J I ℂ :=
  Matrix.of fun j i => synth (entry T j i (oscTest y)) x

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
