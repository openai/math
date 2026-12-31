module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Tactic.LinearCombination
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Curvature identities

We assemble `CurvatureAPI`, the coordinate curvature identities. First we do the tensor
algebra with exact identities, including Leibniz, coordinate substitution chain rule, etc.,
on formal jets. Then we transfer to actual metrics at the relevant finite regularity. The
definitions on jets mirror the coordinate expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

section
namespace Jet

open scoped _root_.Matrix

abbrev Sq (ι : Type) := Matrix ι ι (Jet ι)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nondegenerate symmetric matrix over formal jets. -/
structure IsMetric (g : Sq ι) : Prop where
  isSymm : g.IsSymm
  isUnit_det : IsUnit g.det

local notation "½" => algebraMap ℝ _ (2⁻¹ : ℝ)

/-- Christoffel symbols, first index up. -/
def christ (g : Sq ι) (i j k : ι) : Jet ι :=
  ½ * ∑ l, g⁻¹ i l * (D j (g k l) + D k (g j l) - D l (g j k))

/-- Covariant derivative of a covariant 2-tensor. -/
def nabla (g h : Sq ι) (i j k : ι) : Jet ι :=
  D i (h j k) - ∑ l, (christ g l i j * h l k + christ g l i k * h j l)

/-- Divergence in the first index. -/
def div (g h : Sq ι) (j : ι) : Jet ι :=
  ∑ a, ∑ b, g⁻¹ a b * nabla g h a b j

/-- $R^i{}_{jkl}$. -/
def riemannUp (g : Sq ι) (i j k l : ι) : Jet ι :=
  D k (christ g i l j) - D l (christ g i k j) +
    ∑ a, (christ g i k a * christ g a l j - christ g i l a * christ g a k j)

/-- Curvature, indices down. -/
def riemann (g : Sq ι) (i j k l : ι) : Jet ι :=
  ∑ a, g i a * riemannUp g a j k l

def ricci (g : Sq ι) : Sq ι :=
  Matrix.of fun j l => ∑ i, riemannUp g i j i l

def scalar (g : Sq ι) : Jet ι :=
  ∑ i, ∑ j, g⁻¹ i j * ricci g i j

def einstein (g : Sq ι) : Sq ι :=
  ricci g - (½ * scalar g) • g

namespace IsMetric

variable {g : Sq ι}

lemma symm (hg : IsMetric g) (i j : ι) :
    g i j = g j i :=
  hg.isSymm.apply j i

lemma inv_symm (hg : IsMetric g) (i j : ι) :
    g⁻¹ i j = g⁻¹ j i :=
  hg.isSymm.inv.apply j i

lemma christ_symm (hg : IsMetric g) (i j k : ι) :
    christ g i j k = christ g i k j := by
  unfold christ
  rw [hg.symm j k]
  simp only [add_comm]

lemma lower_christ (hg : IsMetric g) (i j k : ι) :
    ∑ l, g i l * christ g l j k = ½ * (D j (g k i) + D k (g j i) - D i (g j k)) := by
  let v := fun i => D j (g k i) + D k (g j i) - D i (g j k)
  let c : Jet ι := ½
  change (g *ᵥ c • (g⁻¹ *ᵥ v)) i = c * v i
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg.isUnit_det,
    Matrix.one_mulVec]
  rfl

lemma D_metric (hg : IsMetric g) (i j k : ι) :
    D i (g j k) = (∑ l, g k l * christ g l i j) + ∑ l, g j l * christ g l i k := by
  rw [hg.lower_christ, hg.lower_christ, hg.symm k j]
  tensor_ring over ℝ

lemma nabla_metric (hg : IsMetric g) (i j k : ι) :
    nabla g g i j k = 0 := by
  rw [nabla, sub_eq_zero, hg.D_metric, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hg.symm k l, mul_comm, mul_comm (g j l)]

lemma bianchi_up (hg : IsMetric g) (i j k l : ι) :
    riemannUp g i j k l + riemannUp g i k l j + riemannUp g i l j k = 0 := by
  unfold riemannUp
  simp only [Finset.sum_sub_distrib, hg.christ_symm]
  ring

lemma bianchi (hg : IsMetric g) (i j k l : ι) :
    riemann g i j k l + riemann g i k l j + riemann g i l j k = 0 := by
  simp only [riemann, ← Finset.sum_add_distrib, ← mul_add, hg.bianchi_up,
    mul_zero, Finset.sum_const_zero]

lemma riemannUp_eq (hg : IsMetric g) (i j k l : ι) :
    riemannUp g i j k l = ∑ a, g⁻¹ i a * riemann g a j k l := by
  let v := fun i => riemannUp g i j k l
  change v i = (g⁻¹ *ᵥ g *ᵥ v) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg.isUnit_det, Matrix.one_mulVec]

lemma ricci_eq (hg : IsMetric g) (j l : ι) :
    ricci g j l = ∑ k, ∑ i, g⁻¹ k i * riemann g i j k l := by
  simp only [← hg.riemannUp_eq]
  rfl

end IsMetric

lemma riemannUp_skew_right (g : Sq ι) (i j k l : ι) :
    riemannUp g i j k l = -riemannUp g i j l k := by
  simp only [riemannUp, Finset.sum_sub_distrib]
  ring

lemma riemann_skew_right (g : Sq ι) (i j k l : ι) :
    riemann g i j k l = -riemann g i j l k := by
  simp only [riemann, ← Finset.sum_neg_distrib, ← mul_neg,
    ← riemannUp_skew_right g _ _ k l]

namespace IsMetric

variable {g : Sq ι}

lemma riemann_skew_left (hg : IsMetric g) (i j k l : ι) :
    riemann g i j k l = -riemann g j i k l := by
  -- Commute two derivatives of the metric.
  have h := D_comm k l (g i j)
  simp only [hg.D_metric, map_add, map_sum, D_mul] at h
  simp only [riemann, riemannUp]
  linear_combination (norm := tensor_ring over ℝ [hg.symm]) h

lemma riemann_swap (hg : IsMetric g) (i j k l : ι) :
    riemann g i j k l = riemann g k l i j := by
  linear_combination
    (norm := tensor_ring over ℝ [hg.riemann_skew_left, riemann_skew_right g])
    (½ : Jet ι) *
      (hg.bianchi i j k l - hg.bianchi j i k l -
       hg.bianchi k l i j + hg.bianchi l k i j)

lemma ricci_symm (hg : IsMetric g) (j l : ι) :
    ricci g j l = ricci g l j := by
  simp only [hg.ricci_eq]
  tensor_ring over ℝ [hg.riemann_swap, hg.inv_symm]

end IsMetric

/-! ## Differential Bianchi

We expand the cyclic sum of derivatives of $R^i{}_{jkl}$. Second derivatives of Christoffel
cancel. In the remaining terms, after cancellation using skew in $k,l$ and symmetry of
Christoffel, this is just the Bianchi identity for the curvature of a connection on a vector
bundle; if viewed in matrix notation, the cubic terms cancel by Jacobi. Here we do all this in
one polynomial calculation with `tensor_ring`. Contracting the identity with $g^{ik}$ and
another copy of $g^{-1}$ gives $d\,\mathrm{scal}=2\operatorname{div}\mathrm{Ric}$; we derive also
the divergence-free Einstein tensor and an explicit coordinate form of contracted Bianchi.
-/

/-- Covariant derivative of Riemann. -/
def nablaRiemann (g : Sq ι) (m i j k l : ι) : Jet ι :=
  D m (riemann g i j k l) -
    ∑ a, (christ g a m i * riemann g a j k l +
          christ g a m j * riemann g i a k l +
          christ g a m k * riemann g i j a l +
          christ g a m l * riemann g i j k a)

/-- With first Riemann index up. -/
def nablaRiemannUp (g : Sq ι) (m i j k l : ι) : Jet ι :=
  D m (riemannUp g i j k l) -
    ∑ a, (-(christ g i m a * riemannUp g a j k l) +
          christ g a m j * riemannUp g i a k l +
          christ g a m k * riemannUp g i j a l +
          christ g a m l * riemannUp g i j k a)

namespace IsMetric

variable {g : Sq ι}

lemma nablaRiemann_eq (hg : IsMetric g) (m i j k l : ι) :
    nablaRiemann g m i j k l = ∑ a, g i a * nablaRiemannUp g m a j k l := by
  simp only [nablaRiemann, nablaRiemannUp, riemann, map_sum, D_mul, hg.D_metric]
  tensor_ring over ℝ [hg.symm]

lemma differential_bianchi_up (hg : IsMetric g) (i j k l m : ι) :
    nablaRiemannUp g m i j k l + nablaRiemannUp g k i j l m + nablaRiemannUp g l i j m k = 0 := by
  have dd (a b i j k : ι) :
      D a (D b (christ g i j k)) = D b (D a (christ g i j k)) :=
    D_comm ..
  simp only [nablaRiemannUp, riemannUp, map_add, map_sub, map_sum, D_mul]
  tensor_ring over ℝ [hg.christ_symm, dd]

lemma differential_bianchi (hg : IsMetric g) (i j k l m : ι) :
    nablaRiemann g m i j k l + nablaRiemann g k i j l m + nablaRiemann g l i j m k = 0 := by
  simp only [hg.nablaRiemann_eq, ← Finset.sum_add_distrib, ← mul_add,
    hg.differential_bianchi_up, mul_zero, Finset.sum_const_zero]

lemma nablaRiemannUp_eq (hg : IsMetric g) (m i j k l : ι) :
    nablaRiemannUp g m i j k l = ∑ a, g⁻¹ i a * nablaRiemann g m a j k l := by
  let v := fun i => nablaRiemannUp g m i j k l
  simp only [hg.nablaRiemann_eq]
  change v i = (g⁻¹ *ᵥ g *ᵥ v) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg.isUnit_det, Matrix.one_mulVec]

lemma nablaRiemann_skew_left (hg : IsMetric g) (m i j k l : ι) :
    nablaRiemann g m i j k l = -nablaRiemann g m j i k l := by
  rw [nablaRiemann, nablaRiemann, hg.riemann_skew_left i j k l, map_neg]
  tensor_ring over ℝ [hg.riemann_skew_left]

end IsMetric

lemma nablaRiemann_skew_right (g : Sq ι) (m i j k l : ι) :
    nablaRiemann g m i j k l = -nablaRiemann g m i j l k := by
  rw [nablaRiemann, nablaRiemann, riemann_skew_right g i j k l, map_neg]
  tensor_ring over ℝ [riemann_skew_right g]

namespace IsMetric

variable {g : Sq ι}

lemma nabla_ricci (hg : IsMetric g) (m j l : ι) :
    nabla g (ricci g) m j l = ∑ k, ∑ i, g⁻¹ k i * nablaRiemann g m i j k l := by
  simp only [← hg.nablaRiemannUp_eq]
  simp only [nabla, ricci, Matrix.of_apply, nablaRiemannUp, map_sum]
  tensor_ring over ℝ

lemma D_metric_inv (hg : IsMetric g) (m i j : ι) :
    D m (g⁻¹ i j) =
      -((∑ a, g⁻¹ i a * christ g j m a) + ∑ a, christ g i m a * g⁻¹ a j) := by
  let A := Matrix.of fun i j => christ g i m j
  have h : g.map (D m) = Aᵀ * g + g * A := by
    ext k l : 1
    rw [Matrix.map_apply, hg.D_metric]
    simp only [A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    tensor_ring over ℝ [hg.symm]
  change (g⁻¹.map (D m)) i j = (-(g⁻¹ * Aᵀ + A * g⁻¹)) i j
  rw [D_matrixInv, h, add_mul, mul_add, mul_assoc Aᵀ, Matrix.mul_nonsing_inv _ hg.isUnit_det,
    mul_one, mul_assoc g, ← mul_assoc g⁻¹ g, Matrix.nonsing_inv_mul _ hg.isUnit_det, one_mul]

lemma D_scalar (hg : IsMetric g) (m : ι) :
    D m (scalar g) = ∑ i, ∑ j, g⁻¹ i j * nabla g (ricci g) m i j := by
  simp only [scalar, map_sum, D_mul, hg.D_metric_inv, nabla]
  tensor_ring over ℝ

lemma contracted_bianchi (hg : IsMetric g) (l : ι) :
    div g (ricci g) l = ½ * D l (scalar g) := by
  have h :
      (∑ i, ∑ j, ∑ k, ∑ m, g⁻¹ k i * g⁻¹ m j *
        (nablaRiemann g l i j k m + nablaRiemann g k i j m l + nablaRiemann g m i j l k)) = 0 := by
    simp only [hg.differential_bianchi, mul_zero, Finset.sum_const_zero]
  simp only [div, hg.D_scalar, hg.nabla_ricci]
  linear_combination
    (norm := tensor_ring over ℝ
      [hg.inv_symm, hg.nablaRiemann_skew_left, nablaRiemann_skew_right g])
    -(½ : Jet ι) * h

lemma bianchi_ricci (hg : IsMetric g) (j : ι) :
    ∑ i, ∑ a, g⁻¹ i a * (D i (ricci g a j) - ½ * D j (ricci g i a)) =
      ∑ i, ∑ a, ∑ b, g⁻¹ i a * christ g b i a * ricci g b j := by
  have h := hg.contracted_bianchi j
  simp only [div, hg.D_scalar, nabla] at h
  linear_combination (norm := tensor_ring over ℝ [hg.inv_symm, hg.ricci_symm, hg.christ_symm]) h

lemma nabla_einstein (hg : IsMetric g) (i j k : ι) :
    nabla g (einstein g) i j k =
      nabla g (ricci g) i j k - ½ * D i (scalar g) * g j k := by
  simp only [einstein, nabla, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, D_mul,
    D_algebraMap, hg.D_metric]
  tensor_ring over ℝ [hg.symm]

lemma div_einstein (hg : IsMetric g) (j : ι) :
    div g (einstein g) j = 0 := by
  have h : ∑ i, D i (scalar g) * ∑ k, g⁻¹ i k * g k j = D j (scalar g) := by
    simp [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hg.isUnit_det, Matrix.one_apply]
  have hb := hg.contracted_bianchi j
  unfold div at hb ⊢
  simp only [hg.nabla_einstein]
  linear_combination (norm := tensor_ring over ℝ) hb - (½ : Jet ι) * h

end IsMetric

/-! ## Coordinate changes -/

/-- The pullback metric as a formal jet. -/
def pullback (X : ι → Jet ι) (g : Sq ι) : Sq ι :=
  (jacobian X)ᵀ * g.map (substJet X) * jacobian X

omit [DecidableEq ι] in
lemma pullback_apply (X : ι → Jet ι) (g : Sq ι) (i j : ι) :
    pullback X g i j = ∑ a, ∑ b, substJet X (g a b) * jacobian X a i * jacobian X b j := by
  simp only [pullback, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  tensor_ring over ℝ

variable {g : Sq ι} {X : ι → Jet ι}

lemma IsMetric.map_subst (hg : IsMetric g) (X : ι → Jet ι) :
    IsMetric (g.map (substJet X)) where
  isSymm := hg.isSymm.map _
  isUnit_det := by rw [← substJet_det]; exact hg.isUnit_det.map _

lemma IsMetric.metric_pullback (hg : IsMetric g) (hn : IsUnit (jacobian X).det) :
    IsMetric (pullback X g) where
  isSymm := by
    rw [Matrix.IsSymm, pullback, Matrix.transpose_mul, Matrix.transpose_mul,
      (hg.map_subst X).isSymm.eq, Matrix.transpose_transpose, mul_assoc]
  isUnit_det := by
    rw [pullback, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hn.mul (hg.map_subst X).isUnit_det).mul hn

lemma map_inv_pullback (g : Sq ι) (hn : IsUnit (jacobian X).det) (a b : ι) :
    substJet X (g⁻¹ a b) = ∑ i, ∑ j,
      (pullback X g)⁻¹ i j * jacobian X a i * jacobian X b j := by
  have ht : IsUnit (jacobian X)ᵀ.det := by rwa [Matrix.det_transpose]
  have h : g⁻¹.map (substJet X) = jacobian X * (pullback X g)⁻¹ * (jacobian X)ᵀ := by
    rw [substJet_matrixInv, pullback, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← mul_assoc (jacobian X), Matrix.mul_nonsing_inv _ hn, one_mul,
      mul_assoc, Matrix.nonsing_inv_mul _ ht, mul_one]
  change g⁻¹.map (substJet X) a b = _
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring over ℝ

namespace IsMetric

local notation "J" => jacobian X
local notation "σ" => substJet X
local notation "G" => pullback X g

omit [DecidableEq ι] in
private lemma Dσ (i : ι) (a : Jet ι) :
    D i (σ a) = ∑ b, σ (D b a) * J b i :=
  D_substJet ..

lemma christ_pullback (hg : IsMetric g) (hn : IsUnit (J).det) (j k a : ι) :
    ∑ i, J a i * christ G i j k =
      (∑ b, ∑ c, σ (christ g a b c) * J b j * J c k) + D j (J a k) := by
  let v : ι → Jet ι := fun i => christ G i j k
  let w : ι → Jet ι := fun a =>
    (∑ b, ∑ c, σ (christ g a b c) * J b j * J c k) + D j (J a k)
  suffices J *ᵥ v = w from congrFun this a
  -- Lower the output index, then apply Koszul.
  have h : IsUnit (Jᵀ * g.map σ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    exact hn.mul (hg.map_subst X).isUnit_det
  apply Matrix.mulVec_injective_of_isUnit h
  rw [Matrix.mulVec_mulVec]
  funext i
  change ∑ l, G i l * christ G l j k = _
  rw [(hg.metric_pullback hn).lower_christ]
  simp only [pullback_apply, map_sum, D_mul, Dσ, hg.D_metric, map_add, map_mul,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, w]
  have h1 (a b) : σ (g a b) = σ (g b a) := by rw [hg.symm a b]
  have h2 (a b c) : σ (christ g a b c) = σ (christ g a c b) := by rw [hg.christ_symm a b c]
  tensor_ring over ℝ [h1, h2, D_jacobian_symm X]

lemma D_jacobian (hg : IsMetric g) (hn : IsUnit (J).det) (i a j : ι) :
    D i (J a j) = (∑ k, J a k * christ G k i j) -
      ∑ b, ∑ c, σ (christ g a b c) * J b i * J c j := by
  rw [hg.christ_pullback hn, add_sub_cancel_left]

lemma nabla_pullback (hg : IsMetric g) (hn : IsUnit (J).det) (h : Sq ι) (i j k : ι) :
    nabla G (pullback X h) i j k = ∑ a, ∑ b, ∑ c, σ (nabla g h a b c) * J a i * J b j * J c k := by
  simp only [nabla, pullback_apply, map_sum, D_mul, Dσ, hg.D_jacobian hn,
    map_sub, map_add, map_mul]
  tensor_ring over ℝ

lemma div_pullback (hg : IsMetric g) (hn : IsUnit (J).det) (h : Sq ι) (i : ι) :
    div G (pullback X h) i = ∑ a, J a i * σ (div g h a) := by
  simp only [div, hg.nabla_pullback hn, map_sum, map_mul, map_inv_pullback g hn]
  tensor_ring over ℝ

lemma riemannUp_pullback (hg : IsMetric g) (hn : IsUnit (J).det) (a j k l : ι) :
    ∑ i, J a i * riemannUp G i j k l =
      ∑ b, ∑ c, ∑ d, σ (riemannUp g a b c d) * J b j * J c k * J d l := by
  -- Commute two derivatives of the Jacobian using the transformation
  -- rule for Christoffel symbols.
  have h := D_comm k l (J a j)
  simp only [hg.D_jacobian hn, map_sub, map_sum, D_mul, Dσ] at h
  simp only [riemannUp, map_add, map_sub, map_sum, map_mul]
  have hs (a b c) : σ (christ g a b c) = σ (christ g a c b) := by rw [hg.christ_symm a b c]
  linear_combination
    (norm := tensor_ring over ℝ [hs, (hg.metric_pullback hn).christ_symm]) h

lemma riemann_pullback (hg : IsMetric g) (hn : IsUnit (J).det) (i j k l : ι) :
    riemann G i j k l =
      ∑ a, ∑ b, ∑ c, ∑ d, σ (riemann g a b c d) * J a i * J b j * J c k * J d l := by
  calc
    _ = ∑ a, ∑ e, σ (g a e) * J a i * ∑ m, J e m * riemannUp G m j k l := by
      simp only [riemann, pullback_apply]
      tensor_ring over ℝ
    _ = _ := by
      simp only [hg.riemannUp_pullback hn, riemann, map_sum, map_mul]
      tensor_ring over ℝ

lemma ricci_pullback (hg : IsMetric g) (hn : IsUnit (J).det) :
    ricci G = pullback X (ricci g) := by
  ext i j : 1
  rw [pullback_apply]
  simp only [(hg.metric_pullback hn).ricci_eq, hg.riemann_pullback hn, hg.ricci_eq,
    map_sum, map_mul, map_inv_pullback g hn]
  tensor_ring over ℝ

lemma scalar_pullback (hg : IsMetric g) (hn : IsUnit (J).det) :
    scalar G = σ (scalar g) := by
  simp only [scalar, hg.ricci_pullback hn, pullback_apply, map_sum, map_mul, map_inv_pullback g hn]
  tensor_ring over ℝ

end IsMetric

end Jet
end

section
open Jet.Extensions

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
variable {n : ℕ}

namespace Coord

/-! ## From component identities to general evaluations -/

variable {g : V n → Mat n n} {x : V n}

private lemma apply_symm (h : ∀ i j k, christ g x i j k = christ g x i k j) (v w : V n) :
    christApply g x v w = christApply g x w v := by
  revert v
  refine christApply_linear1.ext_single christApply_linear2 fun j => ?_
  revert w
  refine christApply_linear2.ext_single christApply_linear1 fun k => ?_
  funext i
  rw [christApply_single, christApply_single, h]

private lemma bil_fderiv_of (h : nabla g g x = 0) (u v w : V n) :
    bil (fderiv ℝ g x u) v w =
      bil (g x) (christApply g x u v) w + bil (g x) v (christApply g x u w) := by
  have H : IsLinearMap ℝ (fun u => bil (fderiv ℝ g x u) v w) :=
    ⟨fun a b => by rw [map_add, add_bil], fun c a => by rw [map_smul, smul_bil, smul_eq_mul]⟩
  revert u
  refine H.ext_single ((bil_linear1.comp christApply_linear1).add
    (bil_linear2.comp christApply_linear1)) fun i => ?_
  clear H
  revert v
  refine bil_linear1.ext_single ((bil_linear1.comp christApply_linear2).add bil_linear1)
    fun j => ?_
  revert w
  refine bil_linear2.ext_single (bil_linear2.add (bil_linear2.comp christApply_linear2))
    fun k => ?_
  rw [bil_single, bil_single_right, bil_single_left]
  have hn : nabla g g x i j k = 0 := by rw [h]; rfl
  rw [nabla, sub_eq_zero] at hn
  unfold pd at hn
  rw [hn]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, christApply_single,
    Finset.sum_add_distrib, mul_comm]

private lemma bil_apply_of (hs : ∀ i j k, christ g x i j k = christ g x i k j)
    (h : nabla g g x = 0) (hg : (g x).IsSymm) (u v w : V n) :
    bil (g x) u (christApply g x v w) = 2⁻¹ *
      (bil (fderiv ℝ g x v) u w + bil (fderiv ℝ g x w) u v - bil (fderiv ℝ g x u) v w) := by
  rw [bil_fderiv_of h, bil_fderiv_of h, bil_fderiv_of h, apply_symm hs v u,
    apply_symm hs w v, apply_symm hs w u, bil_comm hg (christApply g x u w)]
  ring

private lemma apply_pb_of {f : V n → V n} (h : ∀ j k a, ∑ i, jacmat f x a i *
    christ (pullback f g) x i j k =
      (∑ b, ∑ c, christ g (f x) a b c * jacmat f x b j * jacmat f x c k) +
        pd j (jacmat f) x a k) (v w : V n) :
    jacmat f x *ᵥ christApply (pullback f g) x v w =
      christApply g (f x) (jacmat f x *ᵥ v) (jacmat f x *ᵥ w) +
        (fderiv ℝ (jacmat f) x v) *ᵥ w := by
  have H : IsLinearMap ℝ (fun v => (fderiv ℝ (jacmat f) x v) *ᵥ w) :=
    ⟨fun a b => by rw [map_add, Matrix.add_mulVec],
     fun c a => by rw [map_smul, Matrix.smul_mulVec]⟩
  revert v
  refine (IsLinearMap.mulVec.comp christApply_linear1).ext_single
    ((christApply_linear1.comp .mulVec).add H) fun j => ?_
  clear H
  revert w
  refine (IsLinearMap.mulVec.comp christApply_linear2).ext_single
    ((christApply_linear2.comp .mulVec).add .mulVec) fun k => ?_
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext a
  simp only [Matrix.mulVec, dotProduct, christApply_single]
  exact h j k a

end Coord

/-! ## Realization of formal jet calculations -/

namespace Jet

variable {k : ℕ} {x : V n}

section

variable {A : Fin n → Fin n → Fin n → Jet (Fin n)}
  {B : Fin n → Fin n → Fin n → Fin n → Jet (Fin n)}

def HasJet3 (k : ℕ) (a : V n → T3 n) (x : V n)
    (A : Fin n → Fin n → Fin n → Jet (Fin n)) : Prop :=
  ∀ i j l, HasJet k (fun y => a y i j l) x (A i j l)

def HasJet4 (k : ℕ) (b : V n → T4 n) (x : V n)
    (B : Fin n → Fin n → Fin n → Fin n → Jet (Fin n)) : Prop :=
  ∀ i j l m, HasJet k (fun y => b y i j l m) x (B i j l m)

lemma HasJet3.pd {a : V n → T3 n} (ha : HasJet3 (k+1) a x A) (p : Fin n) :
    HasJet3 k (pd p a) x (fun i j l => D p (A i j l)) := by
  intro i j l
  refine ((ha i j l).pd p).congr ?_
  have hc : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) a x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun l =>
      (ha i j l).contDiffAt
  filter_upwards [hc.eventually (by simp)] with y hy
  have d := hy.differentiableAt (by simp)
  have di := differentiableAt_pi.mp d i
  rw [← pd_apply d, ← pd_apply di, ← pd_apply (differentiableAt_pi.mp di j)]

lemma HasJet4.pd {b : V n → T4 n} (hb : HasJet4 (k+1) b x B) (p : Fin n) :
    HasJet4 k (pd p b) x (fun i j l m => D p (B i j l m)) := by
  intro i j l m
  refine ((hb i j l m).pd p).congr ?_
  have hc : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) b x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun l =>
      contDiffAt_pi.mpr fun m => (hb i j l m).contDiffAt
  filter_upwards [hc.eventually (by simp)] with y hy
  have d := hy.differentiableAt (by simp)
  have di := differentiableAt_pi.mp d i
  have dij := differentiableAt_pi.mp di j
  rw [← pd_apply d, ← pd_apply di, ← pd_apply dij, ← pd_apply (differentiableAt_pi.mp dij l)]

end

variable {g h : V n → Mat n n} {f : V n → V n}
  {G H : Sq (Fin n)} {X : Fin n → Jet (Fin n)}

lemma HasJetMatrix.pullback (hg : HasJetMatrix k g (f x) G) (hf : HasJets (k+1) f x X) :
    HasJetMatrix k (Coord.pullback f g) x (pullback X G) :=
  (hf.jacmat.transpose.mul (hg.comp hf.lower)).mul hf.jacmat

lemma HasJetMatrix.isUnit_det (hg : HasJetMatrix k g x G) :
    IsUnit G.det ↔ (g x).det ≠ 0 := by
  rw [isUnit_iff, ← hg.det.value]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.IsMetricAt.metricJet {r : ℕ∞ω} (hg : Coord.IsMetricAt r g x) :
    IsMetric (jetMatrixAt g x) where
  isSymm := isSymm_jetMatrixAt hg.eventually_isSymm
  isUnit_det := by rw [isUnit_iff, value_det, map_value_jetMatrixAt]; exact hg.det_ne

/-- A formal metric realizing a metric jet to order $k$. -/
structure Realizes (k : ℕ) (g : V n → Mat n n) (x : V n) (G : Sq (Fin n)) : Prop where
  isMetric : IsMetric G
  hasJet : HasJetMatrix k g x G

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.IsMetricAt.realizes (hg : Coord.IsMetricAt k g x) :
    Realizes k g x (jetMatrixAt g x) :=
  ⟨hg.metricJet, hg.contDiffAt.hasJetMatrix⟩

namespace Realizes

lemma lower (hg : Realizes (k+1) g x G) : Realizes k g x G :=
  ⟨hg.isMetric, hg.hasJet.lower⟩

lemma pullback (hg : Realizes k g (f x) G) (hf : HasJets (k+1) f x X)
    (hn : IsUnit (jacobian X).det) :
    Realizes k (Coord.pullback f g) x (Jet.pullback X G) :=
  ⟨hg.isMetric.metric_pullback hn, hg.hasJet.pullback hf⟩

lemma inv (hg : Realizes k g x G) :
    HasJetMatrix k (fun y => (g y)⁻¹) x G⁻¹ :=
  hg.hasJet.inv (hg.hasJet.isUnit_det.mp hg.isMetric.isUnit_det)

lemma christ (hg : Realizes (k+1) g x G) :
    HasJet3 k (Coord.christ g) x (christ G) :=
  fun i j l => .mul (.const _) (.sum fun m _ => (hg.lower.inv i m).mul
    (((hg.hasJet.pd j l m).add (hg.hasJet.pd l j m)).sub (hg.hasJet.pd m j l)))

lemma nabla (hg : Realizes (k+1) g x G) (hh : HasJetMatrix (k+1) h x H) :
    HasJet3 k (Coord.nabla g h) x (nabla G H) :=
  fun i j l => (hh.pd i j l).sub (.sum fun m _ =>
    ((hg.christ m i j).mul (hh.lower m l)).add ((hg.christ m i l).mul (hh.lower j m)))

lemma div (hg : Realizes (k+1) g x G) (hh : HasJetMatrix (k+1) h x H) :
    HasJets k (Coord.div g h) x (div G H) :=
  fun j => .sum fun a _ => .sum fun b _ => (hg.lower.inv a b).mul (hg.nabla hh a b j)

lemma riemannUp (hg : Realizes (k+2) g x G) :
    HasJet4 k (Coord.riemannUp g) x (riemannUp G) :=
  fun i j l m => ((hg.christ.pd l i m j).sub (hg.christ.pd m i l j)).add
    (.sum fun a _ => ((hg.lower.christ i l a).mul (hg.lower.christ a m j)).sub
      ((hg.lower.christ i m a).mul (hg.lower.christ a l j)))

lemma riemann (hg : Realizes (k+2) g x G) :
    HasJet4 k (Coord.riemann g) x (riemann G) :=
  fun i j l m => .sum fun a _ => (hg.lower.lower.hasJet i a).mul (hg.riemannUp a j l m)

lemma nablaRiemann (hg : Realizes (k+3) g x G) (p : Fin n) :
    HasJet4 k (fun y => Coord.nabla4 g (Coord.riemann g) y p) x (nablaRiemann G p) := by
  have hc := hg.lower.lower.christ
  have hr := hg.lower.riemann
  intro i j l m
  refine (hg.riemann.pd p i j l m).sub (.sum fun a _ => ?_)
  exact ((((hc a p i).mul (hr a j l m)).add ((hc a p j).mul (hr i a l m))).add
    ((hc a p l).mul (hr i j a m))).add ((hc a p m).mul (hr i j l a))

lemma ricci (hg : Realizes (k+2) g x G) :
    HasJetMatrix k (Coord.ricci g) x (ricci G) :=
  fun j l => .sum (s := Finset.univ) fun i _ => hg.riemannUp i j i l

lemma scalar (hg : Realizes (k+2) g x G) :
    HasJet k (Coord.scalar g) x (scalar G) :=
  .sum fun i _ => .sum fun j _ => (hg.lower.lower.inv i j).mul (hg.ricci i j)

lemma einstein (hg : Realizes (k+2) g x G) :
    HasJetMatrix k (Coord.einstein g) x (einstein G) :=
  hg.ricci.sub (.smul (.mul (.const _) hg.scalar) hg.hasJet.lower.lower)

end Realizes

lemma HasJetMatrix.value_D (hg : HasJetMatrix (k+1) g x G) (i a b : Fin n) :
    Jet.value (D i (G a b)) = SmoothBranching.pd i g x a b :=
  (hg.pd i a b).value.symm

end Jet

/-! ## Assembly -/

open Coord
open Jet (value Realizes)

attribute [local irreducible]
  christ nabla Coord.div riemann ricci scalar einstein nabla4
  Jet.christ Jet.nabla Jet.div Jet.riemann Jet.ricci Jet.scalar Jet.einstein Jet.nablaRiemann

namespace Coord.IsMetricAt

variable {g : V n → Mat n n} {x : V n}

private lemma christ_symm_aux (hg : IsMetricAt 1 g x) (i j k : Fin n) :
    christ g x i j k = christ g x i k j := by
  have hc := (realizes (k := 1) hg).christ
  exact (hc i j k).value.trans
    ((congrArg value (hg.metricJet.christ_symm ..)).trans (hc i k j).value.symm)

private lemma nabla_aux (hg : IsMetricAt 1 g x) :
    nabla g g x = 0 := by
  have hg' := realizes (k := 1) hg
  funext i j k
  refine (hg'.nabla hg'.hasJet i j k).value.trans ?_
  rw [hg.metricJet.nabla_metric, map_zero]
  rfl

private lemma bianchi_ricci_aux (hg : IsMetricAt 3 g x) (j : Fin n) :
    ∑ i, ∑ a, (g x)⁻¹ i a * (pd i (ricci g) x a j - 2⁻¹ * pd j (ricci g) x i a) =
      ∑ i, ∑ a, ∑ b, (g x)⁻¹ i a * christ g x b i a * ricci g x b j := by
  have hg' := realizes (k := 3) hg
  have h := congrArg value (hg.metricJet.bianchi_ricci j)
  simpa only [map_sum, map_mul, map_sub, ← (hg'.inv _ _).value, ← (hg'.christ _ _ _).value,
    hg'.ricci.value_D, ← (hg'.ricci _ _).value, AlgHom.commutes,
    Algebra.algebraMap_self_apply] using h

variable {h : V n → Mat n n} {f : V n → V n}

lemma christ_pullback (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hn : (jacmat f x).det ≠ 0) (j k a : Fin n) :
    ∑ i, jacmat f x a i * christ (Coord.pullback f g) x i j k =
      (∑ b, ∑ c, christ g (f x) a b c * jacmat f x b j * jacmat f x c k) +
        pd j (jacmat f) x a k := by
  have G := realizes (k := 1) hg
  have X := ContDiffAt.hasJets (n := 2) hf
  have d := X.jacmat.isUnit_det.mpr hn
  have P := G.pullback X d
  have h := congrArg value (G.isMetric.christ_pullback d j k a)
  simpa only [map_sum, map_mul, map_add, Jet.value_substJet, X.jacmat.value_D,
    ← (P.christ _ _ _).value, ← (G.christ _ _ _).value, ← (X.jacmat _ _).value] using h

private lemma nabla_pullback_aux (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hn : (jacmat f x).det ≠ 0) (hh : ContDiffAt ℝ 1 h (f x)) :
    nabla (Coord.pullback f g) (Coord.pullback f h) x = pull3 (nabla g h (f x)) (jacmat f x) ∧
    Coord.div (Coord.pullback f g) (Coord.pullback f h) x = (jacmat f x)ᵀ *ᵥ Coord.div g h (f x) := by
  have G := realizes (k := 1) hg
  have H := ContDiffAt.hasJetMatrix (n := 1) hh
  have X := ContDiffAt.hasJets (n := 2) hf
  have d := X.jacmat.isUnit_det.mpr hn
  have P := G.pullback X d
  have Q := H.pullback X
  constructor
  · funext i j k
    refine (P.nabla Q i j k).value.trans ?_
    rw [G.isMetric.nabla_pullback d]
    simp only [map_sum, map_mul, Jet.value_substJet, ← (G.nabla H _ _ _).value,
      ← (X.jacmat _ _).value]
    rfl
  · funext i
    refine (P.div Q i).value.trans ?_
    rw [G.isMetric.div_pullback d]
    simp only [map_sum, map_mul, Jet.value_substJet, ← (G.div H _).value,
      ← (X.jacmat _ _).value]
    rfl

private lemma riemann_pullback_aux (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x)
    (hn : (jacmat f x).det ≠ 0) :
    riemann (Coord.pullback f g) x = pull4 (riemann g (f x)) (jacmat f x) ∧
    ricci (Coord.pullback f g) x = Coord.pullback f (ricci g) x ∧
    scalar (Coord.pullback f g) x = scalar g (f x) := by
  have G := realizes (k := 2) hg
  have X := ContDiffAt.hasJets (n := 3) hf
  have d := X.jacmat.isUnit_det.mpr hn
  have P := G.pullback X d
  refine ⟨?_, ?_, ?_⟩
  · funext i j k l
    refine (P.riemann i j k l).value.trans ?_
    rw [G.isMetric.riemann_pullback d]
    simp only [map_sum, map_mul, Jet.value_substJet, ← (G.riemann _ _ _ _).value,
      ← (X.jacmat _ _).value]
    rfl
  · rw [P.ricci.value, (G.ricci.pullback X.lower.lower).value, G.isMetric.ricci_pullback d]
  · rw [P.scalar.value, G.isMetric.scalar_pullback d, Jet.value_substJet, G.scalar.value]

end Coord.IsMetricAt

open Coord.IsMetricAt (realizes)

/-- Coordinate curvature identities, via formal jet calculations. -/
theorem makeCurvatureAPI : CurvatureAPI where
  christ_symm hg := hg.christ_symm_aux
  christApply_symm hg := apply_symm hg.christ_symm_aux
  nabla_metric hg := hg.nabla_aux
  bil_fderiv hg := bil_fderiv_of hg.nabla_aux
  bil_christApply hg := bil_apply_of hg.christ_symm_aux hg.nabla_aux hg.isSymm
  bianchi_ricci hg := hg.bianchi_ricci_aux
  christApply_pullback hg hf hn := apply_pb_of (hg.christ_pullback hf hn)
  nabla_pullback hg hf hn hh := (hg.nabla_pullback_aux hf hn hh).1
  div_pullback hg hf hn hh := (hg.nabla_pullback_aux hf hn hh).2
  riemann_pullback hg hf hn := (hg.riemann_pullback_aux hf hn).1
  ricci_pullback hg hf hn := (hg.riemann_pullback_aux hf hn).2.1
  scalar_pullback hg hf hn := (hg.riemann_pullback_aux hf hn).2.2
  riemann_skew_left hg i j k l := by
    have G := realizes (k := 2) hg
    simpa only [map_neg, ← (G.riemann _ _ _ _).value] using
      congrArg value (G.isMetric.riemann_skew_left i j k l)
  riemann_skew_right {n g x} hg i j k l := by
    have G := realizes (k := 2) hg
    simpa only [map_neg, ← (G.riemann _ _ _ _).value] using
      congrArg value (Jet.riemann_skew_right (Jet.jetMatrixAt g x) i j k l)
  riemann_swap hg i j k l := by
    have G := realizes (k := 2) hg
    simpa only [← (G.riemann _ _ _ _).value] using
      congrArg value (G.isMetric.riemann_swap i j k l)
  bianchi hg i j k l := by
    have G := realizes (k := 2) hg
    simpa only [map_add, map_zero, ← (G.riemann _ _ _ _).value] using
      congrArg value (G.isMetric.bianchi i j k l)
  isSymm_ricci hg := by
    have G := realizes (k := 2) hg
    refine Matrix.ext fun i j => ?_
    simpa only [Matrix.transpose_apply, ← (G.ricci _ _).value] using
      congrArg value (G.isMetric.ricci_symm j i)
  div_einstein hg := by
    have G := realizes (k := 3) hg
    funext i
    refine (G.lower.lower.div G.einstein i).value.trans ?_
    rw [G.isMetric.div_einstein, map_zero]
    rfl

theorem makeBianchiAPI : BianchiAPI where
  differential_bianchi hg i j k l m := by
    have G := realizes (k := 3) hg
    simpa only [map_add, map_zero, ← (G.nablaRiemann _ _ _ _ _).value] using
      congrArg value (G.isMetric.differential_bianchi i j k l m)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeCurvatureAPI SmoothBranching.makeBianchiAPI

/-! ## The quasi-linear form of Ricci

Compute $R_{ijkl}$ in terms of second derivatives of the metric, and use this to get a
convenient expression for $\mathrm{Ric}$. We keep track of its differential order, expressing
it using continuous bilinear maps applied to the inverse metric and to first and second
derivatives.
-/

namespace Jet

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : Sq ι}

local notation "½" => algebraMap ℝ _ (2⁻¹ : ℝ)

def koszul (g : Sq ι) (a j k : ι) :=
  ½ * (D j (g k a) + D k (g j a) - D a (g j k))

lemma IsMetric.riemann_eq (hg : IsMetric g) (i j k l : ι) :
    riemann g i j k l =
      ½ * (D k (D j (g l i)) - D l (D j (g k i)) - D k (D i (g l j)) + D l (D i (g k j))) +
      ∑ a, (koszul g a l i * christ g a k j - koszul g a k i * christ g a l j) := by
  have h (a b c : ι) : koszul g a b c = ∑ d, g a d * christ g d b c :=
    (hg.lower_christ ..).symm
  calc
    _ = D k (koszul g i l j) - D l (koszul g i k j) +
      ∑ a, (koszul g a l i * christ g a k j - koszul g a k i * christ g a l j) := by
        simp only [riemann, riemannUp, h, map_sum, D_mul, hg.D_metric]
        tensor_ring over ℝ
    _ = _ := by
      congr 1
      simp only [koszul, D_mul, D_algebraMap, zero_mul, zero_add, map_sub, map_add]
      rw [D_comm k l]
      ring

end Jet

end
end

public section
noncomputable section

namespace Coord

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev DG (n : ℕ) := Fin n → Mat n n
abbrev DDG (n : ℕ) := Fin n → DG n

variable {n : ℕ}

section

variable {A B E : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def clm (f : A → E) (h : IsLinearMap ℝ f) : A →L[ℝ] E :=
  (IsLinearMap.mk' f h).toContinuousLinearMap

private def clm2 (f : A → B → E)
    (h : ∀ b, IsLinearMap ℝ fun a => f a b)
    (k : ∀ a, IsLinearMap ℝ (f a)) : A →L[ℝ] B →L[ℝ] E :=
  clm (fun a => clm _ (k a)) ⟨
    fun x y => ContinuousLinearMap.ext fun b => (h b).map_add x y,
    fun x y => ContinuousLinearMap.ext fun b => (h b).map_smul x y⟩

end

/-- Christoffel symbols of the first kind as a linear expression in the metric derivatives. -/
def koszul : DG n →L[ℝ] T3 n :=
  clm (fun p a j k => 2⁻¹ * (p j k a + p k j a - p a j k)) (by
    constructor <;> intros <;> ext <;> simp <;> ring)

lemma koszul_apply (p : DG n) (a j k : Fin n) :
    koszul p a j k = 2⁻¹ * (p j k a + p k j a - p a j k) := by rfl

/-- Linear second-derivative part of Riemann. -/
def riem2 : DDG n →L[ℝ] T4 n :=
  clm (fun d i j k l => 2⁻¹ * (d k j l i - d l j k i - d k i l j + d l i k j)) (by
    constructor <;> intros <;> ext <;> simp <;> ring)

lemma riem2_apply (d : DDG n) (i j k l : Fin n) :
    riem2 d i j k l = 2⁻¹ * (d k j l i - d l j k i - d k i l j + d l i k j) := by rfl

/-- Recover Christoffel symbols from inverse metric and first derivatives. -/
def christL : Mat n n →L[ℝ] DG n →L[ℝ] T3 n := by
  refine clm2 (fun m p i j k => ∑ a, m i a * koszul p a j k) ?_ ?_
  all_goals intros; constructor
  all_goals intros; ext; simp; tensor_ring

lemma christL_apply (m : Mat n n) (p : DG n) (i j k : Fin n) :
    christL m p i j k = ∑ a, m i a * koszul p a j k := by rfl

/-- Quadratic first-derivative part of Riemann, via Christoffel symbols. -/
def riemPair : T3 n →L[ℝ] DG n →L[ℝ] T4 n := by
  refine clm2 (fun c p i j k l => ∑ a,
    (koszul p a l i * c a k j - koszul p a k i * c a l j)) ?_ ?_
  all_goals intros; constructor
  all_goals intros; ext; simp; tensor_ring

lemma riemPair_apply (c : T3 n) (p : DG n) (i j k l : Fin n) :
    riemPair c p i j k l =
      ∑ a, (koszul p a l i * c a k j - koszul p a k i * c a l j) := by rfl

/-- Contract a (0,4) tensor in the first and third slots. Put the third-slot index
first in the contracting matrix, so the formula follows directly by raising the
first index when contracting with the inverse metric. -/
def ricContract : Mat n n →L[ℝ] T4 n →L[ℝ] Mat n n := by
  refine clm2 (fun m r => Matrix.of fun j l => ∑ k, ∑ i, m k i * r i j k l) ?_ ?_
  all_goals intros; constructor
  all_goals intros; ext; simp; tensor_ring

lemma ricContract_apply (m : Mat n n) (r : T4 n) (j l : Fin n) :
    ricContract m r j l = ∑ k, ∑ i, m k i * r i j k l := by rfl

def ric2 : Mat n n →L[ℝ] DDG n →L[ℝ] Mat n n :=
  (ricContract.precompR (DDG n)).flip riem2

lemma ric2_eq (m : Mat n n) (d : DDG n) :
    ric2 m d = ricContract m (riem2 d) := by rfl

lemma ric2_apply (m : Mat n n) (d : DDG n) (j l : Fin n) :
    ric2 m d j l = ∑ k, ∑ i, m k i *
      (2⁻¹ * (d k j l i - d l j k i - d k i l j + d l i k j)) := by
  simp only [ric2_eq, ricContract_apply, riem2_apply]

/-! Put these formulas together using a triple $(g,dg,ddg)$ without any symmetry
conditions as formal argument. -/

abbrev G2 (n : ℕ) := (Mat n n × DG n) × DDG n

@[expose] def jet2 (g : V n → Mat n n) (x : V n) : G2 n :=
  ((g x, fun i => pd i g x), fun i j => pd i (pd j g) x)

@[expose] def christExpr (v : G2 n) : T3 n :=
  christL v.1.1⁻¹ v.1.2

@[expose] def riemExpr (v : G2 n) : T4 n :=
  riem2 v.2 + riemPair (christExpr v) v.1.2

@[expose] def ricciExpr (v : G2 n) : Mat n n :=
  ricContract v.1.1⁻¹ (riemExpr v)

lemma ricciExpr_eq (v : G2 n) :
    ricciExpr v = ric2 v.1.1⁻¹ v.2 + ricContract v.1.1⁻¹ (riemPair (christExpr v) v.1.2) := by
  rw [ricciExpr, riemExpr, map_add, ric2_eq]

variable {g h : V n → Mat n n} {x : V n}

lemma christ_eq_expr (g : V n → Mat n n) (x : V n) :
    christ g x = christExpr (jet2 g x) := by
  funext i j k
  simp only [christ, christExpr, jet2, christL_apply, koszul_apply]
  simp only [Finset.mul_sum, mul_left_comm]

lemma IsMetricAt.riemann_eq_expr (hg : IsMetricAt 2 g x) :
    riemann g x = riemExpr (jet2 g x) := by
  have G := realizes (k := 2) hg
  have dd (i j a b) :
      Jet.value (Jet.D i (Jet.D j (Jet.jetMatrixAt g x a b))) = pd i (pd j g) x a b :=
    (G.hasJet.pd j).value_D i a b
  rw [riemExpr, ← christ_eq_expr]
  funext i j k l
  simp only [jet2, Pi.add_apply, riem2_apply, riemPair_apply, koszul_apply]
  simpa only [Jet.koszul, map_add, map_sub, map_mul, map_sum, AlgHom.commutes,
    Algebra.algebraMap_self_apply, ← (G.christ _ _ _).value, ← (G.riemann _ _ _ _).value,
    dd, G.hasJet.value_D] using congrArg Jet.value (G.isMetric.riemann_eq i j k l)

lemma IsMetricAt.ricci_eq_expr (hg : IsMetricAt 2 g x) :
    ricci g x = ricciExpr (jet2 g x) := by
  have G := realizes (k := 2) hg
  rw [ricciExpr, ← hg.riemann_eq_expr]
  ext j l
  simp only [jet2, ricContract_apply]
  simpa only [map_sum, map_mul, ← (G.ricci _ _).value, ← (G.riemann _ _ _ _).value,
    ← (G.inv _ _).value] using congrArg Jet.value (G.isMetric.ricci_eq j l)

/-! ### Linearization -/

@[expose] def dInv (v h : G2 n) : Mat n n :=
  -(v.1.1⁻¹ * h.1.1 * v.1.1⁻¹)

@[expose] def dChristExpr (v h : G2 n) : T3 n :=
  christL (dInv v h) v.1.2 + christL v.1.1⁻¹ h.1.2

@[expose] def dRiemExpr (v h : G2 n) : T4 n :=
  riem2 h.2 + (riemPair (dChristExpr v h) v.1.2 + riemPair (christExpr v) h.1.2)

@[expose] def dRicExpr (v h : G2 n) : Mat n n :=
  ricContract (dInv v h) (riemExpr v) + ricContract v.1.1⁻¹ (dRiemExpr v h)

variable {v : G2 n}

lemma analyticAt_ricciExpr (hv : v.1.1.det ≠ 0) : AnalyticAt ℝ ricciExpr v := by
  have hi : ContDiffAt ℝ ω (fun v : G2 n => v.1.1⁻¹) v :=
    contDiffAt_id.fst.fst.matrix_inv hv
  have hc : ContDiffAt ℝ ω christExpr v :=
    (christL.contDiff.contDiffAt.comp v hi).clm_apply contDiffAt_id.fst.snd
  have hr : ContDiffAt ℝ ω riemExpr v :=
    (riem2.contDiff.contDiffAt.comp v contDiffAt_id.snd).add
      ((riemPair.contDiff.contDiffAt.comp v hc).clm_apply contDiffAt_id.fst.snd)
  apply ContDiffAt.analyticAt
  exact (ricContract.contDiff.contDiffAt.comp v hi).clm_apply hr

lemma hasDerivAt_ricciExpr {v : ℝ → G2 n} {w : G2 n} {t : ℝ}
    (hv : HasDerivAt v w t) (hn : (v t).1.1.det ≠ 0) :
    HasDerivAt (fun t => ricciExpr (v t)) (dRicExpr (v t) w) t := by
  have hi : HasDerivAt (fun t => (v t).1.1⁻¹) (dInv (v t) w) t := by
    rw [dInv, ← fderiv_matrix_inv hn]
    exact (differentiableAt_matrix_inv hn).hasFDerivAt.comp_hasDerivAt t hv.fst.fst
  have hc : HasDerivAt (fun t => christExpr (v t)) (dChristExpr (v t) w) t :=
    (christL.hasFDerivAt.comp_hasDerivAt t hi).clm_apply hv.fst.snd
  have hr : HasDerivAt (fun t => riemExpr (v t)) (dRiemExpr (v t) w) t :=
    (riem2.hasFDerivAt.comp_hasDerivAt t hv.snd).add
      ((riemPair.hasFDerivAt.comp_hasDerivAt t hc).clm_apply hv.fst.snd)
  exact (ricContract.hasFDerivAt.comp_hasDerivAt t hi).clm_apply hr

lemma fderiv_ricciExpr (hv : v.1.1.det ≠ 0) (h : G2 n) :
    fderiv ℝ ricciExpr v h = dRicExpr v h := by
  let f := fun t : ℝ => v + t • h
  have h0 : f 0 = v := by simp [f]
  rw [← h0] at hv ⊢
  have hf : HasDerivAt f h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add v
  exact ((analyticAt_ricciExpr hv).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hf).unique
    (hasDerivAt_ricciExpr hf hv)

/-! ### Exact Taylor remainder via resolvent

E.g. Ms1.1, linearized Ricci in terms of Ricci tensors and the nonlinear remainder.
Make derivative counting for the latter transparent: there are two derivatives of metric
in each term (either one second derivative, or two first derivatives). At least two factors
involve the perturbation (possibly through its derivatives). For the inverse matrix we
avoid differentiation here and instead use an exact algebraic remainder.
-/

@[expose] def remInv (v h : G2 n) : Mat n n :=
  (v+h).1.1⁻¹ * h.1.1 * v.1.1⁻¹ * h.1.1 * v.1.1⁻¹

@[expose] def remChrist (v h : G2 n) : T3 n :=
  christL (remInv v h) (v+h).1.2 + christL (dInv v h) h.1.2

@[expose] def remRiem (v h : G2 n) : T4 n :=
  riemPair (remChrist v h) (v+h).1.2 + riemPair (dChristExpr v h) h.1.2

@[expose] def remRic (v h : G2 n) : Mat n n :=
  ricContract (remInv v h) (riemExpr (v+h)) + ricContract (dInv v h) (dRiemExpr v h) +
    ricContract (v.1.1⁻¹ + dInv v h) (remRiem v h)

private lemma resolvent {A H : Mat n n} (h : IsUnit A.det) (h' : IsUnit (A+H).det) :
    (A+H)⁻¹ = A⁻¹ + -(A⁻¹ * H * A⁻¹) + (A+H)⁻¹ * H * A⁻¹ * H * A⁻¹ := by
  have e : (A+H)⁻¹ = A⁻¹ - (A+H)⁻¹ * H * A⁻¹ := by
    apply eq_sub_of_add_eq
    calc
      _ = (A+H)⁻¹ * (A+H) * A⁻¹ := by
        rw [mul_add, add_mul, mul_assoc _ A, Matrix.mul_nonsing_inv _ h, mul_one]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ h', one_mul]
  refine e.trans ?_
  nth_rw 1 [e]
  rw [sub_mul, sub_mul, sub_sub_eq_add_sub]
  abel

section

variable {A B E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bilRem (L : A →L[ℝ] B →L[ℝ] E)
    {a da ra a' : A} {b db rb b' : B} (ha : a' = a + da + ra) (hb : b' = b + db + rb) :
    L a' b' = L a b + (L da b + L a db) +
      (L ra b' + L da db + L (a + da) rb) := by
  simp only [ha, hb, map_add, add_apply]
  abel

private lemma bilRem' (L : A →L[ℝ] B →L[ℝ] E)
    {a da ra a' : A} (ha : a' = a + da + ra) (b db : B) :
    L a' (b + db) = L a b + (L da b + L a db) + (L ra (b + db) + L da db) := by
  simp only [ha, map_add, add_apply]
  abel

end

lemma ricciExpr_add {v h : G2 n} (hv : v.1.1.det ≠ 0) (hv' : (v+h).1.1.det ≠ 0) :
    ricciExpr (v+h) = ricciExpr v + dRicExpr v h + remRic v h := by
  have hi : (v+h).1.1⁻¹ = v.1.1⁻¹ + dInv v h + remInv v h :=
    resolvent (A := v.1.1) (H := h.1.1) (isUnit_iff_ne_zero.mpr hv) (isUnit_iff_ne_zero.mpr hv')
  have hc : christExpr (v+h) = christExpr v + dChristExpr v h + remChrist v h :=
    bilRem' christL hi v.1.2 h.1.2
  have hr : riemExpr (v+h) = riemExpr v + dRiemExpr v h + remRiem v h := by
    have hp : riemPair (christExpr (v+h)) (v+h).1.2 =
        riemPair (christExpr v) v.1.2 +
        (riemPair (dChristExpr v h) v.1.2 + riemPair (christExpr v) h.1.2) + remRiem v h :=
      bilRem' riemPair hc v.1.2 h.1.2
    rw [riemExpr, hp, Prod.snd_add, map_add, ← add_assoc, add_add_add_comm]
    rfl
  exact bilRem ricContract hi hr

/-! ### The coordinate linearized Ricci -/

open _root_.Filter
open scoped Topology

/-- Linearized Ricci at $g$ applied to $h$. -/
@[expose] def linRic (g h : V n → Mat n n) (x : V n) : Mat n n :=
  deriv (fun t : ℝ => ricci (g + t • h) x) 0

lemma jet2_add (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    jet2 (g + h) x = jet2 g x + jet2 h x := by
  have e (i) : pd i (g+h) =ᶠ[𝓝 x] pd i g + pd i h := by
    filter_upwards [hg.eventually (by decide), hh.eventually (by decide)] with y hy hy'
    exact pd_add (hy.differentiableAt (by decide)) (hy'.differentiableAt (by decide))
  refine Prod.ext (Prod.ext rfl (funext fun i => (e i).self_of_nhds))
    (funext fun i => funext fun j => ?_)
  have dg : ContDiffAt ℝ 1 (pd j g) x := hg.pd j (by decide)
  have dh : ContDiffAt ℝ 1 (pd j h) x := hh.pd j (by decide)
  exact ((e j).pd_eq (i := i)).trans
    (pd_add (dg.differentiableAt one_ne_zero) (dh.differentiableAt one_ne_zero))

lemma jet2_smul (c : ℝ) (g : V n → Mat n n) (x : V n) :
    jet2 (c • g) x = c • jet2 g x := by
  have e (i) : pd i (c • g) = c • pd i g := funext fun _ => pd_const_smul c
  simp only [jet2, e, pd_const_smul]
  rfl

lemma IsMetricAt.eventually_add_smul {r : ℕ∞ω} (hg : IsMetricAt r g x)
    (hh : ContDiffAt ℝ r h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm) :
    ∀ᶠ t : ℝ in 𝓝 0, IsMetricAt r (g + t • h) x := by
  have hc : Continuous (fun t : ℝ => (g x + t • h x).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  filter_upwards [hc.continuousAt (x := 0) |>.eventually_ne (y := 0) (by simpa using hg.det_ne)]
    with t ht
  refine ⟨hg.contDiffAt.add (hh.const_smul t), ?_, ht⟩
  filter_upwards [hg.eventually_isSymm, hs] with y hy hy'
  exact hy.add (hy'.smul t)

namespace IsMetricAt

lemma hasDerivAt_add_ricci (hg : IsMetricAt 2 g x)
    (hh : ContDiffAt ℝ 2 h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm) :
    HasDerivAt (fun t : ℝ => ricci (g + t • h) x)
      (dRicExpr (jet2 g x) (jet2 h x)) 0 := by
  let v := fun t : ℝ => jet2 g x + t • jet2 h x
  have h0 : v 0 = jet2 g x := by simp [v]
  have hv : HasDerivAt v (jet2 h x) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (jet2 h x)).const_add (jet2 g x)
  rw [← h0]
  apply (hasDerivAt_ricciExpr hv (by rw [h0]; exact hg.det_ne)).congr_of_eventuallyEq
  filter_upwards [hg.eventually_add_smul hh hs] with t ht
  have dh : ContDiffAt ℝ 2 (t • h) x := hh.const_smul t
  rw [ht.ricci_eq_expr, jet2_add hg.contDiffAt dh, jet2_smul]

lemma linRic_eq (hg : IsMetricAt 2 g x)
    (hh : ContDiffAt ℝ 2 h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm) :
    linRic g h x = dRicExpr (jet2 g x) (jet2 h x) :=
  (hg.hasDerivAt_add_ricci hh hs).deriv

lemma ricci_add (hg : IsMetricAt 2 g x)
    (hh : ContDiffAt ℝ 2 h x) (hs : ∀ᶠ y in 𝓝 x, (h y).IsSymm)
    (hn : (g x + h x).det ≠ 0) :
    ricci (g + h) x = ricci g x + linRic g h x + remRic (jet2 g x) (jet2 h x) := by
  have gh : IsMetricAt 2 (g+h) x := ⟨hg.contDiffAt.add hh,
    hg.eventually_isSymm.mp (hs.mono fun _ hy h => h.add hy), hn⟩
  rw [gh.ricci_eq_expr, hg.ricci_eq_expr, hg.linRic_eq hh hs, jet2_add hg.contDiffAt hh]
  exact ricciExpr_add hg.det_ne hn

lemma linRic_pullback {f : V n → V n} (hg : IsMetricAt 2 g (f x))
    (hh : ContDiffAt ℝ 2 h (f x)) (hs : ∀ᶠ y in 𝓝 (f x), (h y).IsSymm)
    (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    linRic (Coord.pullback f g) (Coord.pullback f h) x = Coord.pullback f (linRic g h) x := by
  let : CurvatureAPI := makeCurvatureAPI
  have add (t : ℝ) : Coord.pullback f (g + t • h) = Coord.pullback f g + t • Coord.pullback f h := by
    funext y
    simp only [Coord.pullback, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
  let L := clm (fun m => pull m (jacmat f x))
    ⟨fun _ _ => add_pull .., fun _ _ => smul_pull ..⟩
  rw [Coord.pullback, hg.linRic_eq hh hs]
  apply HasDerivAt.deriv
  apply (L.hasFDerivAt.comp_hasDerivAt 0 (hg.hasDerivAt_add_ricci hh hs)).congr_of_eventuallyEq
  filter_upwards [hg.eventually_add_smul hh hs] with t ht
  rw [← add, ht.ricci_pullback hf hn]
  rfl

end IsMetricAt
end Coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
