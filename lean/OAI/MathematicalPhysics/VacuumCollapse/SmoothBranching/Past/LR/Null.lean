module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceAlgebra

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Reduction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# The Einstein wave nonlinearity

We express the reduced equation with ordinary gradient of the (lowered) gauge,
polarizing the quadratic terms. Two algebraic identities exhibit the null structure
on a pure-direction first jet:

* `quad_pure`: the quadratic term, modulo gauge and null errors, is a
  **scalar** quadratic form times a tensor square of the direction covector;
* `form_sub`: this scalar is unchanged on subtracting a pure tensor-square
  polarization from the metric polarization, modulo the same types of errors.

The reduction formula `reduction` uses the algebra from `PDE.Ein.ReduceAlgebra`
and the `ricci_conn` convention; we reason directly with the raw symbols
specialized to this setting (and do not require a Reduction instance).
We give `quad` as a composition of bilinear maps, as is convenient for
derivative estimates; `quad_eq`, `H_eq` use the bundled versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

attribute [local irreducible] Matrix.det
sb_fix_matrix

local notation "I" => Fin 4
local notation "M" => Mat 4 4
local notation "D" => (Fin 4 → Mat 4 4)

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma linear {f : E → G} (h : ∀ (c : ℝ) x y, f (x + c • y) = f x + c • f y) :
    IsLinearMap ℝ f := by
  have hs x y : f (x + y) = f x + f y := by simpa only [one_smul] using h 1 x y
  exact ⟨hs, fun c x => add_left_cancel ((hs x (c • x)).symm.trans (h c x x))⟩

lemma bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F → G}
    (hl : ∀ (c : ℝ) x y z, f (x + c • y) z = f x z + c • f y z)
    (hr : ∀ (c : ℝ) x y z, f x (y + c • z) = f x y + c • f x z) :
    IsBoundedBilinearMap ℝ (Function.uncurry f) := by
  have hl' z := linear (f := fun x => f x z) fun c x y => hl c x y z
  have hr' x := linear (f := f x) fun c y z => hr c x y z
  exact isBoundedBilinearMap_of_linear (LinearMap.mk₂ ℝ f
    (fun x y z => (hl' z).map_add x y) (fun c x z => (hl' z).map_smul c x)
    (fun x => (hr' x).map_add) (fun c x => (hr' x).map_smul c))

end

namespace Null
open SmoothBranching.Extensions
open scoped TensorRing.Gen

/-! ### The quadratic term -/

/-- Christoffel symbols in terms of the inverse and a formal metric gradient. -/
def gamma (A : M) (d : D) (a : I) : M :=
  .of fun i j => ∑ b, A a b * (d i j b + d j i b - d b i j) / 2

/-- Lowered gauge. -/
def gauge (A : M) (d : D) : V 4 :=
  fun i => ∑ a, ∑ b, A a b * (d a b i - d i a b / 2)

/-- Raised gradient and Christoffel symbols. -/
def pair (A : M) (d : D) : D × D := (fun i => A * d i, gamma A d)

/-- Quadratic term polarized in `pair`. -/
def polar (x y : D × D) : M :=
  let gu (a b i j : I) := x.1 i a b * (y.1 a b j - y.1 j b a / 2)
  .of fun i j => ∑ a, ∑ b,
    (2 * ((x.2 a a b - x.1 a a b) * y.2 b j i +
      (x.1 j a b - x.2 a j b) * y.2 b a i) + gu a b i j + gu a b j i)

/-- Quadratic term in the reduced Einstein equation with ordinary gauge-gradient. -/
def quad (A : M) (d : D) : M :=
  polar (pair A d) (pair A d)

lemma gamma_bilin : IsBoundedBilinearMap ℝ (Function.uncurry gamma) := by
  apply bilin <;> intro c x y z <;> ext <;>
    simp only [gamma, of_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply] <;>
    tensor_ring

lemma gauge_bilin : IsBoundedBilinearMap ℝ (Function.uncurry gauge) := by
  apply bilin <;> intro c x y z <;> ext <;>
    simp only [gauge, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply] <;>
    tensor_ring

lemma polar_bilin : IsBoundedBilinearMap ℝ (Function.uncurry polar) := by
  apply bilin <;> intro c x y z <;> ext <;>
    simp only [polar, of_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply] <;>
    tensor_ring

lemma pair_bilin : IsBoundedBilinearMap ℝ (Function.uncurry pair) := by
  apply bilin
  · intro c x y z
    refine Prod.ext (funext fun i => ?_) ?_
    · exact (Matrix.add_mul _ _ _).trans (congrArg (_ + ·) (Matrix.smul_mul _ _ _))
    · exact (gamma_bilin.add_left x _ z).trans
        (congrArg (_ + ·) (gamma_bilin.smul_left c y z))
  · intro c x y z
    refine Prod.ext (funext fun i => ?_) ?_
    · exact (Matrix.mul_add _ _ _).trans (congrArg (x * y i + ·) (Matrix.mul_smul x c (z i)))
    · exact (gamma_bilin.add_right x y _).trans
        (congrArg (_ + ·) (gamma_bilin.smul_right c x z))

/-- Bundled gauge. -/
def gaugeB := gauge_bilin.toContinuousLinearMap

/-- Bundled `pair`. -/
def pairB := pair_bilin.toContinuousLinearMap

/-- Bundled `polar`. -/
def polarB := polar_bilin.toContinuousLinearMap

lemma gaugeB_apply (A : M) (d : D) : gaugeB A d = gauge A d := rfl

lemma pairB_apply (A : M) (d : D) : pairB A d = pair A d := rfl

lemma polarB_apply (x y : D × D) : polarB x y = polar x y := rfl

lemma quad_eq (A : M) (d : D) :
    quad A d = polarB (pairB A d) (pairB A d) := rfl

lemma H_eq (g : V 4 → M) (p : V 4) :
    H g p = gaugeB (g p)⁻¹ (grad g p) := rfl

/-! ### Pure-direction structure -/

/-- The exceptional scalar form. -/
def form (A T : M) : ℝ :=
  -(A * T * A * T).trace / 2 + (A * T).trace ^ 2 / 4

/-- Pure-direction gradient. -/
def pureDir (e : V 4) (T : M) : D :=
  fun i => e i • T

/-- Gauge on a pure-direction gradient. -/
def gaugeDir (A : M) (e : V 4) (T : M) : V 4 :=
  T *ᵥ (A *ᵥ e) - ((A * T).trace / 2) • e

section

variable {A T : M}

lemma gauge_pure (hA : A.IsSymm) (hT : T.IsSymm) (e : V 4) :
    gauge A (pureDir e T) = gaugeDir A e T := by
  funext i
  simp only [gauge, pureDir, gaugeDir, mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
    Matrix.smul_apply, trace, diag_apply, Matrix.mul_apply]
  tensor_ring [hA.apply, hT.apply]

lemma form_sub (A T : M) (e : V 4) (r : ℝ) :
    form A (T - r • vecMulVec e e) = form A T +
      r * bil A e (gaugeDir A e T) - (r * bil A e e) ^ 2 / 4 := by
  simp only [form, gaugeDir, bil, trace, diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply]
  tensor_ring

lemma quad_pure (hA : A.IsSymm) (hT : T.IsSymm) (e : V 4) :
    quad A (pureDir e T) =
      form A T • vecMulVec e e - vecMulVec (gaugeDir A e T) (gaugeDir A e T) +
      bil A e e • (T * A * T) + bil A e (gaugeDir A e T) • T := by
  ext i j
  simp only [quad, polar, pair, gamma, pureDir, form, gaugeDir, bil, of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.sub_apply,
    Pi.smul_apply, trace, diag_apply, Matrix.mul_apply]
  tensor_ring [hA.apply, hT.apply]

end

/-! ### Wave reduction -/

variable {g : V 4 → M} {p : V 4}

lemma cd_H {k : WithTop ℕ∞} (hg : Coord.IsMetricAt (k + 1) g p) :
    ContDiffAt ℝ k (H g) p :=
  gauge_bilin.contDiffAt_comp
    ((hg.contDiffAt.matrix_inv hg.det_ne).of_le (by simp))
    (hg.contDiffAt.grad le_rfl)

/-- Part of a differentiated bilinear symbol coming from the derivative of
the inverse metric. -/
private def low {E : Type*} (F : M → D → E) (A : M) (d : D) (i : I) : E :=
  F (-(A * d i * A)) d

private lemma grad_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : M → D → E} (hF : IsBoundedBilinearMap ℝ (Function.uncurry F))
    (hg : Coord.IsMetricAt 2 g p) :
    grad (fun x => F (g x)⁻¹ (grad g x)) p =
      low F (g p)⁻¹ (grad g p) + fun i => F (g p)⁻¹ (fun j => pd i (pd j g) p) := by
  have h : DifferentiableAt ℝ g p := hg.contDiffAt.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (grad g) p :=
    (hg.contDiffAt.grad (k := 1) le_rfl).differentiableAt one_ne_zero
  funext i
  have he : pd i (grad g) p = fun j => pd i (pd j g) p :=
    funext fun j => (pd_apply hd j).symm
  rw [grad, hF.pd_comp (h.matrix_inv hg.det_ne) hd, pd_matrix_inv h hg.det_ne, he]
  rfl

private lemma low_gamma (A : M) (d : D) (i a j k : I) :
    low gamma A d i a j k = -(∑ b, (A * d i) a b * gamma A d b j k) := by
  simp only [low, gamma, of_apply, Matrix.neg_apply]
  generalize A * d i = B
  simp only [Matrix.mul_apply]
  tensor_ring

private lemma low_gauge (A : M) {d : D} (hd : ∀ i, (d i).IsSymm) (i j : I) :
    low gauge A d i j = -(∑ a, ∑ b,
      (A * d i) a b * ((A * d a) b j - (A * d j) b a / 2)) := by
  simp only [low, gauge, Matrix.neg_apply, Matrix.mul_apply]
  tensor_ring [fun i => (hd i).apply]

private lemma quad_low (A : M) {d : D} (hd : ∀ i, (d i).IsSymm) :
    (2 : ℝ) • (Ein.connectionRic (gamma A d) (low gamma A d) -
      Ein.symGrad (low gauge A d)) = quad A d := by
  ext i j
  simp only [Ein.connectionRic, Matrix.smul_apply, Matrix.sub_apply, of_apply,
    low_gamma, Ein.symGrad_apply, low_gauge A hd, quad, polar, pair]
  tensor_ring

theorem reduction (hg : Coord.IsMetricAt 2 g p) :
    wavePrincipal (g p)⁻¹ g p =
      quad (g p)⁻¹ (grad g p) +
      (2 : ℝ) • (Ein.symGrad (grad (H g) p) - Coord.ricci g p) := by
  let A := (g p)⁻¹
  let d := grad g p
  let d2 := fun i j => pd i (pd j g) p
  have hd : ∀ i, (d i).IsSymm := pd_symm hg.eventually_isSymm
  have h2 i j : (d2 i j).IsSymm :=
    pd_symm (hg.eventually_isSymm.eventually_nhds.mono fun _ h => pd_symm h j) i
  have hric :
      Coord.ricci g p - Ein.connectionRic (gamma A d) (low gamma A d) =
        Ein.symGrad (fun i => gauge A (d2 i)) - (1 / 2 : ℝ) • wavePrincipal A g p := by
    rw [Ein.ricci_conn]
    change Ein.connectionRic (gamma A d)
      (grad (fun x => gamma (g x)⁻¹ (grad g x)) p) - _ = _
    rw [grad_split gamma_bilin hg]
    exact Ein.ric_symbol hg.isSymm (gamma A d) (low gamma A d)
      d2 (pd_comm hg.contDiffAt) h2
  have hgr : grad (H g) p = low gauge A d + fun i => gauge A (d2 i) :=
    grad_split gauge_bilin hg
  change wavePrincipal A g p = quad A d + _
  rw [← quad_low A hd, hgr, Ein.symGrad_linear.map_add, sub_eq_iff_eq_add.mp hric]
  module

end Null

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
