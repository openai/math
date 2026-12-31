module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The polarized raw Hessian matrix

Fiber algebra of `powMatrix`, representing the nonlinear terms in the
Hessian. We give the pairing formula, symmetry and the covariance
under reflection. We also record symmetries of the multilinear forms,
at a point and for the integrated forms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

namespace Action

open RM Micro Matrix Years

/-! ## Pairing -/

private theorem dot_unfold {I : Type} [Fintype I]
    {f : (I → ℂ) → ℂ} (hf : Laws f) (x : I → ℂ) :
    (∑ i, x i * f (unit i)) = f x := by
  classical
  calc
    _ = f (∑ i, x i • unit i) := by simp only [Laws.map_sum hf, hf.map_smul, smul_eq_mul]
    _ = f x := congrArg _ (funext fun i => by simp [unit_apply, Finset.sum_apply])

private theorem dot_mul {I : Type} [Fintype I]
    {f : (I → ℂ) → (I → ℂ) → ℂ} (hf : Laws₂ f) (x y : I → ℂ) :
    x ⬝ᵥ ((Matrix.of fun i j => f (unit i) (unit j)) *ᵥ y) = f x y := by
  calc
    _ = ∑ i, x i * (∑ j, y j * f (unit i) (unit j)) := by
      simp only [dotProduct, mulVec, of_apply, mul_comm (f ..)]
    _ = f x y := by simp only [dot_unfold hf.two, dot_unfold hf.one]

/-- The matrix is formed by testing the Hessian against basis vectors. -/
theorem powMatrix_dot [RawKit] [StagePt] (p : ESU) (x y z : Arr Ix.Phase) :
    x ⬝ᵥ (powMatrix p z *ᵥ y) =
      triShuffle (triAt p) x y z + quartShuffle (quartAt p) x y z z / 2 :=
  dot_mul
    (f := fun x y => triShuffle (triAt p) x y z + quartShuffle (quartAt p) x y z z / 2)
    ⟨linear_triAt.shuffle.one.add linear_quartAt.shuffle.one.div,
      linear_triAt.shuffle.two.add linear_quartAt.shuffle.two.div⟩ _ _

/-! ## Symmetries -/

section
variable {X : Type} {f : X → X → X → ℂ} {g : X → X → X → X → ℂ}

theorem triShuffle_swap01 (h : ∀ x y z, f x y z = f x z y) (x y z : X) :
    triShuffle f x y z = triShuffle f y x z := by
  simp only [triShuffle, h]; abel

theorem triShuffle_swap12 (h : ∀ x y z, f x y z = f x z y) (x y z : X) :
    triShuffle f x y z = triShuffle f x z y := by
  simp only [triShuffle, h]; abel

variable (hl : ∀ x y z w, g x y z w = g y x z w)
    (hr : ∀ x y z w, g x y z w = g x y w z)
include hl hr

theorem quartShuffle_swap01 (x y z w : X) :
    quartShuffle g x y z w = quartShuffle g y x z w := by
  simp only [quartShuffle, hl, hr]; abel

theorem quartShuffle_swap12 (x y z w : X) :
    quartShuffle g x y z w = quartShuffle g x z y w := by
  simp only [quartShuffle, hl, hr]; abel

theorem quartShuffle_swap23 (x y z w : X) :
    quartShuffle g x y z w = quartShuffle g x y w z := by
  simp only [quartShuffle, hl, hr]; abel

end

variable [RawKit] [raw : RawBasic]
include raw

theorem triAt_swap [StagePt] (p) (x y z) :
    triAt p x y z = triAt p x z y := by
  unfold triAt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RawBasic.tri_comm]
  exact mul_right_comm ..

theorem quartAt_swap_left (p) (x y z w) :
    quartAt p x y z w = quartAt p y x z w := by
  unfold quartAt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [RawBasic.quart_swap, mul_right_comm (quartCoeff ..)]

theorem quartAt_swap_right (p) (x y z w) :
    quartAt p x y z w = quartAt p x y w z := by
  unfold quartAt
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [RawBasic.quart_comm]
  exact mul_right_comm ..

theorem powMatrix_swap [StagePt] (p i j z) :
    powMatrix p z i j = powMatrix p z j i := by
  rw [powMatrix, of_apply, of_apply, triShuffle_swap01 (triAt_swap p),
    quartShuffle_swap01 (quartAt_swap_left p) (quartAt_swap_right p)]

/-! ## Reflection -/

theorem powMatrix_reflect [StagePt] [MirrorOK]
    (hi : pullPhase .inversion pump = pump)
    (r : Reflection) {p} (hp : ESU.z p ≠ 0) (z) :
    let R := viaPhaseMat r p.2
    powMatrix p (R *ᵥ z) * R = R * powMatrix (r.map p) z := by
  let R := viaPhaseMat r p.2
  have hR : R * Rᵀ = 1 := by
    have ht : Rᴴ = Rᵀ :=
      Matrix.ext fun i j => MirrorOK.phase.fiber_bar r p.2 j i
    rw [← ht, MirrorOK.phase.fiber_adj]
    exact MirrorOK.phase.fiber_inv ..
  have pair (x y : Arr Ix.Phase) :
      (R *ᵥ x) ⬝ᵥ (powMatrix p (R *ᵥ z) *ᵥ (R *ᵥ y)) =
      x ⬝ᵥ (powMatrix (r.map p) z *ᵥ y) := by
    rw [powMatrix_dot, powMatrix_dot]
    simp only [triShuffle, quartShuffle, R, RawBasic.tri_reflect hi r hp, RawBasic.quart_reflect]
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  funext i
  have m := pair (Rᵀ *ᵥ Pi.single i 1) y
  rw [mulVec_mulVec, hR, one_mulVec, single_dotProduct, one_mul,
      mulVec_transpose, ← dotProduct_mulVec, single_dotProduct, one_mul] at m
  exact m

/-! ## Integrated form symmetries -/

variable [Period]

theorem rawTri_swap [StagePt] (x y z) :
    rawTri x y z = rawTri x z y := by
  unfold rawTri
  exact congrArg _ (funext fun p => triAt_swap p _ _ _)

theorem rawQuart_swap_left (x y z w) :
    rawQuart x y z w = rawQuart y x z w := by
  unfold rawQuart
  exact congrArg _ (funext fun p => quartAt_swap_left p _ _ _ _)

theorem rawQuart_swap_right (x y z w) :
    rawQuart x y z w = rawQuart x y w z := by
  unfold rawQuart
  exact congrArg _ (funext fun p => quartAt_swap_right p _ _ _ _)

theorem triThird_swap01 [StagePt] (x y z) :
    triThird x y z = triThird y x z :=
  triShuffle_swap01 rawTri_swap x y z

theorem triThird_swap12 [StagePt] (x y z) :
    triThird x y z = triThird x z y :=
  triShuffle_swap12 rawTri_swap x y z

theorem quartFourth_swap01 (x y z w) :
    quartFourth x y z w = quartFourth y x z w :=
  quartShuffle_swap01 rawQuart_swap_left rawQuart_swap_right x y z w

theorem quartFourth_swap12 (x y z w) :
    quartFourth x y z w = quartFourth x z y w :=
  quartShuffle_swap12 rawQuart_swap_left rawQuart_swap_right x y z w

theorem quartFourth_swap23 (x y z w) :
    quartFourth x y z w = quartFourth x y w z :=
  quartShuffle_swap23 rawQuart_swap_left rawQuart_swap_right x y z w

end Action

namespace Years
open Action RM

variable [RawKit] [raw : RawBasic] [Period]
include raw

theorem cubic_swap01 [StagePt] (x y z) :
    cubic x y z = cubic y x z := by
  unfold cubic
  rw [triThird_swap01]

theorem cubic_swap12 [StagePt] (x y z) :
    cubic x y z = cubic x z y := by
  unfold cubic
  rw [triThird_swap12]

theorem quartic_swap01 (x y z w) :
    quartic x y z w = quartic y x z w := by
  unfold quartic
  rw [quartFourth_swap01]

theorem quartic_swap12 (x y z w) :
    quartic x y z w = quartic x z y w := by
  unfold quartic
  rw [quartFourth_swap12]

theorem quartic_swap23 (x y z w) :
    quartic x y z w = quartic x y w z := by
  unfold quartic
  rw [quartFourth_swap23]

theorem rawB_swap [StagePt] (v h t) :
    rawB v h t = rawB v t h := by
  unfold rawB
  rw [triThird_swap12, quartFourth_swap23]

open Micro Matrix

/-- The Hessian remainder is paired through the nonlinear matrix,
in the everywhere-linear integral convention. -/
theorem rawB_physical [StagePt] (v h t) :
    rawB v h t = hintegral cylVol fun p =>
      realizePhase t p ⬝ᵥ (powMatrix p (realizePhase v p) *ᵥ realizePhase h p) := by
  have half (x : ℂ) : x / 2 = (2⁻¹ : ℂ) • x := by rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [rawB_swap, rawB, triThird_swap01, triThird_swap12, quartFourth_swap12,
    quartFourth_swap01, quartFourth_swap23, quartFourth_swap12, half]
  unfold triThird quartFourth triShuffle quartShuffle rawTri rawQuart
  simp only [← map_add, ← map_smul]
  refine congrArg _ (funext fun p => ?_)
  rw [powMatrix_dot, half]
  rfl

end Years

namespace Years.Form
open Action RM

/-! ## Equivalent formulas for the variation -/

variable [RawKit] [Period] [StagePt]

/-- Rewrite the raw variation using the polarized terms of the action. -/
theorem rawVar_eq [KitPt] (F v t) :
    rawVar F v t = cbra t (opK v - F) + 3 * cubic v v t + 4 * quartic v v v t := by
  unfold rawVar cubic quartic
  ring

theorem rawB_eq (v h t) :
    rawB v h t = 6 * cubic v h t + 12 * quartic v v h t := by
  unfold rawB cubic quartic
  ring

/-- For the pointwise personalization of the force. -/
theorem rawVar_eq_blend [KitPt] (F v t) :
    rawVar F v t =
      cbra t (opK v - F) +
      rawB v v t / 6 + 2 * rawB ((1 / 2 : ℂ) • v) v t / 3 := by
  unfold rawVar rawB
  rw [linear_triThird.one.map_smul, linear_quartFourth.one.map_smul,
      linear_quartFourth.two.map_smul]
  simp only [smul_eq_mul]
  ring

end Years.Form

namespace Action
open scoped Extensions.Matrix
open MeasureTheory RM Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Periodicity and boundedness -/

variable [RawKit] [StagePt] [Period]
  {z : ESU → Arr Ix.Phase}

theorem powMatrix_per
    (ht : ∀ a i j, Per (fun p => triCoeff p a i j))
    (hq : ∀ a b i j, Per (fun p => quartCoeff p a b i j))
    (hz : Per z) : Per (fun p => powMatrix p (z p)) := by
  intro p
  have et : triCoeff (ESU.shift Period.len p) = triCoeff p := by funext a i j; exact ht a i j p
  have eq : quartCoeff (ESU.shift Period.len p) = quartCoeff p := by
    funext a b i j
    exact hq a b i j p
  unfold powMatrix triAt quartAt
  dsimp only
  rw [hz p, et, eq]

theorem powMatrix_memLp
    (ht : ∀ a i j, MemLp (fun p => triCoeff p a i j) ⊤ cylVol)
    (hq : ∀ a b i j, MemLp (fun p => quartCoeff p a b i j) ⊤ cylVol)
    (hz : MemLp z ⊤ cylVol) : MemLp (fun p => powMatrix p (z p)) ⊤ cylVol := by
  have mul {f g : ESU → ℂ} (hf : MemLp f ⊤ cylVol) (hg : MemLp g ⊤ cylVol) :
      MemLp (fun p => f p * g p) ⊤ cylVol := hf.fun_mul hg
  have t {x y w} (hx : MemLp x ⊤ cylVol) (hy : MemLp y ⊤ cylVol) (hw : MemLp w ⊤ cylVol) :
      MemLp (fun p => triAt p (x p) (y p) (w p)) ⊤ cylVol := by
    unfold triAt
    iterate 3
      apply memLp_finsetSum
      intro _ _
    exact mul (mul (mul (ht ..) (hx.eval _)) (hy.eval _)) (hw.eval _)
  have q {x y w v} (hx : MemLp x ⊤ cylVol) (hy : MemLp y ⊤ cylVol)
      (hw : MemLp w ⊤ cylVol) (hv : MemLp v ⊤ cylVol) :
      MemLp (fun p => quartAt p (x p) (y p) (w p) (v p)) ⊤ cylVol := by
    unfold quartAt
    iterate 4
      apply memLp_finsetSum
      intro _ _
    exact mul (mul (mul (mul (hq ..) (hx.eval _)) (hy.eval _)) (hw.eval _)) (hv.eval _)
  unfold powMatrix
  refine MemLp.of_eval fun i => MemLp.of_eval fun j => ?_
  have hi : MemLp (fun _ => unit i) ⊤ cylVol := memLp_const _
  have hj : MemLp (fun _ => unit j) ⊤ cylVol := memLp_const _
  have ht' := ((t hi hj hz).add (t hj hz hi)).add (t hz hi hj)
  have hu := q hi hz hj hz
  have hv := q hj hz hi hz
  have hq' := (((((q hi hj hz hz).add hu).add hv).add hu).add hv).add (q hz hz hi hj)
  simp only [Matrix.of_apply, div_eq_mul_inv]
  exact ht'.add (hq'.mul_const _)

end Action

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
