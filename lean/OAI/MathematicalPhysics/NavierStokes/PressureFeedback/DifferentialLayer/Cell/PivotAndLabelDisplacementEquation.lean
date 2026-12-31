module

public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Pivot and the label displacement equation

Algebra for Paper III §RM.h2. Let Q be `c.frozen.km v`, the deformation
across the base shear, with determinant one. Rather than invoke
Eulerian physical velocities to transform the linearized equations,
set the displacement variation to Q times a new unknown displacement y.
Then (even without satisfying the equations) the linearized momentum
is `G ẏ + β y` modulo an explicit gradient, with G and β taken at
the child deformation. And the linearized determinant is `div y`.

These are exact identities in the cell algebra, not angle-wise estimates.
-/

open OAI.Analysis.AsymptoticField GaugeSpace

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.DifferentialLayer.Cell

open Matrix
variable {A : Type} [CommRing A]

section
variable [Algebra ℚ A]

def lagGradient (c : DifferentialLayer.Cell A)
    (F : DifferentialLayer.Defo A) (v u : DifferentialLayer.Vec A) : A :=
  u ⬝ᵥ (DifferentialLayer.gram (c.parent F) *ᵥ v +
    (1 / 2 : ℚ) • (DifferentialLayer.beta (c.parent F) *ᵥ c.h v))

/-- Change of unknowns from the label displacement equation to the
cell variation. Here `z.1` is an unknown instantaneous displacement
*rate*, `c.h z.1` the displacement itself. The returned scalar
unknown absorbs the explicit gradient term. -/
def fromLag (c : DifferentialLayer.Cell A) (F : DifferentialLayer.Defo A)
    (v : DifferentialLayer.Vec A) (z : DifferentialLayer.State A) : DifferentialLayer.State A :=
  let Q := c.frozen.km v
  let w := Q *ᵥ z.1 + DifferentialLayer.jacobian c.b v *ᵥ c.h z.1
  (w, z.2 + (Cell.lagGradient c) F v (Q *ᵥ c.h z.1))

def toLag (c : DifferentialLayer.Cell A) (F : DifferentialLayer.Defo A)
    (v : DifferentialLayer.Vec A) (w : DifferentialLayer.State A) : DifferentialLayer.State A :=
  let Q := c.frozen.km v
  let u := c.h w.1
  let z := Q.adjugate *ᵥ (w.1 - DifferentialLayer.jacobian c.b v *ᵥ (Q.adjugate *ᵥ u))
  (z, w.2 - (Cell.lagGradient c) F v u)

/-- Operator in label displacement form, acting on
(displacement rate, scalar potential). -/
def lagOp (c : DifferentialLayer.Cell A) (F : DifferentialLayer.Defo A)
    (v : DifferentialLayer.Vec A) : DifferentialLayer.State A → DifferentialLayer.State A :=
  DifferentialLayer.lagZ c.b c.prim (DifferentialLayer.gram (c.fChild F v))
    (DifferentialLayer.beta (c.fChild F v))

structure LagId (c : DifferentialLayer.Cell A)
    (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A) : Prop where
  displ (z) : c.h (Cell.fromLag c F v z).1 = c.frozen.km v *ᵥ c.h z.1
  momentum (z) :
    c.linFc (DifferentialLayer.gram (c.parent F))
      (DifferentialLayer.beta (c.parent F)) v 0 0 (Cell.fromLag c F v z).1
      - DifferentialLayer.grad c.b (Cell.fromLag c F v z).2 = (Cell.lagOp c F v z).1
  detRate (z) :
    c.frozen.linDetRate v (Cell.fromLag c F v z).1 = (Cell.lagOp c F v z).2
  from_to (w) : (Cell.fromLag c) F v (Cell.toLag c F v w) = w
  to_from (z) : (Cell.toLag c) F v (Cell.fromLag c F v z) = z
  lin (z m) :
    c.lin F v 0 0 m (Cell.fromLag c F v z) =
      ((c.avg ∘ (Cell.fromLag c F v z).1) + (c.osc ∘ ((Cell.lagOp c F v z).1 - m)),
       c.osc (Cell.lagOp c F v z).2 + c.avg (Cell.fromLag c F v z).2)

end

section

/-! ## The determinant

The differential of det at Q, evaluated on W, is trace (adj Q W).
Its time derivative has contribution from differentiating Q: the Hessian
of det evaluated on W and the time derivative of Q. To compare with the
linearization of the time derivative of det we thus need symmetry of that
Hessian.

Instead of appealing to smooth calculus for polynomials, verify symmetry
by expanding as finite sums. The terms pair by translating indices.
-/

private theorem cycle (X Y Z : DifferentialLayer.Mat3 A) (k l : Fin 3) :
    (∑ i, ∑ j, Y (j + k) (i + l) * X (j + -k) (i + -l) * Z j i) =
    ∑ i, ∑ j, X (j + k) (i + l) * Z (j + -k) (i + -l) * Y j i := by
  apply Finset.sum_equiv (Equiv.addRight l) (by simp)
  intro i _
  apply Finset.sum_equiv (Equiv.addRight k) (by simp)
  intro j _
  have e (a b : Fin 3) : Equiv.addRight b a = a + b := rfl
  have double (a : Fin 3) : a + a = -a := by fin_cases a <;> rfl
  simp only [e, add_assoc, double, add_neg_cancel, add_zero]
  rw [mul_assoc, mul_comm]

private theorem trace_ladj_symm (X Y Z : DifferentialLayer.Mat3 A) :
    trace (DifferentialLayer.ladj X Y * Z) = trace (DifferentialLayer.ladj X Z * Y) := by
  simp only [trace, diag_apply, mul_apply, DifferentialLayer.ladj_entry, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have swap {a b c d : A} (h : a = d) (g : c = b) : a + b = c + d := by
    rw [h, g, add_comm]
  exact congrArg₂ (· - ·)
    (swap (cycle X Y Z 1 1) (cycle X Z Y 1 1))
    (swap (cycle X Y Z 1 2) (cycle X Z Y 1 2))

private theorem der_trace (L : DifferentialLayer.Der A) (M : DifferentialLayer.Mat3 A) :
    L M.trace = (M.map L).trace := map_sum _ _ _

variable {c : DifferentialLayer.Cell A} (l : c.Laws)

include l

private theorem dt_h (z) : c.dt ∘ c.h z = z := funext fun _ => l.dt_prim _

private theorem dt_jac_h (z) : (DifferentialLayer.jacobian c.d (c.h z)).map c.dt =
    DifferentialLayer.jacobian c.d z := by
  rw [DifferentialLayer.jacobian_map _ l.dt_d, dt_h l]

private theorem dt_det_lin (v w) :
    c.dt (trace ((c.km v).adjugate * DifferentialLayer.jacobian c.d (c.h w))) = c.linDetRate v w := by
  rw [der_trace, DifferentialLayer.der_mulMat, dt_jac_h l,
    DifferentialLayer.der_adjugate, l.dt_km, trace_add,
    trace_ladj_symm, ← trace_add]
  rfl

private theorem det_lin (v w z) (hv : (c.km v).det = 1)
    (hz : c.h w = c.km v *ᵥ c.h z) :
    c.linDetRate v w = trace (DifferentialLayer.jacobian c.d z) := by
  rw [← dt_det_lin l, hz, ← (l.rows_km v).piola_trace, adj_mulVec_cancel hv,
    show (∑ i, c.d i (c.h z i)) = trace
      (DifferentialLayer.jacobian c.d (c.h z)) from rfl, der_trace, dt_jac_h l]

/-! ## The invertible displacement change -/

private theorem primitive {w} (M : DifferentialLayer.Mat3 A) (z)
    (e : w = c.dt ∘ (M *ᵥ c.h z)) : c.h w = M *ᵥ c.h z := by
  have h₀ (u) : c.init ∘ c.h u = 0 := funext fun _ => l.init_prim _
  funext i
  apply l.ext_time
  · rw [c.init.map_mulVec, h₀, mulVec_zero]
    exact congrFun (h₀ _) i
  · exact congrFun ((dt_h l w).trans e) i

private theorem primitive_forward (Q T : DifferentialLayer.Mat3 A) (ht : Q.map c.dt = T) (z) :
    c.h (Q *ᵥ z + T *ᵥ c.h z) = Q *ᵥ c.h z :=
  primitive l _ _ (by rw [DifferentialLayer.der_mulVec, ht, dt_h l, add_comm])

private theorem primitive_inverse (Q T : DifferentialLayer.Mat3 A)
    (ht : Q.map c.dt = T) (hv : Q.det = 1) (w) :
    c.h (Q.adjugate *ᵥ (w - T *ᵥ (Q.adjugate *ᵥ c.h w))) = Q.adjugate *ᵥ c.h w := by
  apply primitive l
  have e : c.h w = Q *ᵥ (Q.adjugate *ᵥ c.h w) :=
    (mulVec_adj_cancel hv _).symm
  have d := congrArg (c.dt ∘ ·) e
  rw [dt_h l, DifferentialLayer.der_mulVec, ht] at d
  rw [sub_eq_of_eq_add' d, adj_mulVec_cancel hv]

private theorem Q_map (v) : (c.frozen.km v).map c.dt = DifferentialLayer.jacobian c.b v :=
  l.frozen.dt_km v

variable [Algebra ℚ A] (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A)

private theorem displ_forward (z) :
    c.h (Cell.fromLag c F v z).1 = c.frozen.km v *ᵥ c.h z.1 :=
  primitive_forward l _ _ (Q_map l v) _

private theorem from_to (hv : (c.frozen.km v).det = 1) (w) :
    (Cell.fromLag c) F v (Cell.toLag c F v w) = w := by
  dsimp only [fromLag, toLag]
  rw [primitive_inverse l _ _ (Q_map l v) hv, mulVec_adj_cancel hv,
    mulVec_adj_cancel hv, sub_add_cancel, sub_add_cancel]

private theorem to_from (hv : (c.frozen.km v).det = 1) (z) :
    (Cell.toLag c) F v (Cell.fromLag c F v z) = z := by
  dsimp only [toLag]
  rw [displ_forward l, adj_mulVec_cancel hv]
  dsimp only [fromLag]
  rw [add_sub_cancel_right, adj_mulVec_cancel hv, add_sub_cancel_right]

/-! ## The momentum

Write Q = I + ∇h, T = ∇v and let g, b denote the metric and skew
form at parent. For u the variation of h, we subtract the gradient
of u·(g v + b h/2) from the variation of fc, leaving

Qᵀ g w + Qᵀ b u − Tᵀ g u.

Here g and b have no fast dependence. After writing u = Q y,
w = Q z + T y, this updates the metric and skew form precisely to
those at the child, acting respectively on z and y.
-/

omit [Algebra ℚ A] in
private theorem jac_slow (M : DifferentialLayer.Mat3 A) (hs : ∀ i j, c.slow (M i j)) (u) :
    DifferentialLayer.jacobian c.b (M *ᵥ u) = M * DifferentialLayer.jacobian c.b u :=
  DifferentialLayer.jacobian_const_matrix (fun i j k => l.b_zero k (hs i j)) u

omit l in
private theorem jac_half (u) :
    DifferentialLayer.jacobian c.b ((1 / 2 : ℚ) • u) =
      (1 / 2 : ℚ) • DifferentialLayer.jacobian c.b u :=
  Matrix.ext fun _ j => map_rat_smul (c.b j) _ _

local notation "Q" => c.frozen.km v
local notation "T" => DifferentialLayer.jacobian c.b v
local notation "J" => DifferentialLayer.jacobian c.b (c.h v)

private theorem peel (G B : DifferentialLayer.Mat3 A)
    (hg : ∀ i j, c.slow (G i j)) (hb : ∀ i j, c.slow (B i j))
    (gt : Gᵀ = G) (bt : Bᵀ = -B) (w) :
    c.linFc G B v 0 0 w -
      DifferentialLayer.grad c.b (c.h w ⬝ᵥ (G *ᵥ v + (1 / 2 : ℚ) • (B *ᵥ c.h v))) =
      Qᵀ *ᵥ (G *ᵥ w) + Qᵀ *ᵥ (B *ᵥ c.h w) - Tᵀ *ᵥ (G *ᵥ c.h w) := by
  rw [DifferentialLayer.Cell.linFc, DifferentialLayer.Cell.fc_zero,
    zero_add, DifferentialLayer.grad_dot,
    DifferentialLayer.jacobian_add, jac_half, jac_slow l G hg, jac_slow l B hb,
    transpose_add, transpose_smul, transpose_mul, transpose_mul, gt, bt]
  have hq : Qᵀ = 1 + Jᵀ := by
    rw [DifferentialLayer.Cell.km, transpose_add, transpose_one]; rfl
  simp only [DifferentialLayer.Cell.fcLin, DifferentialLayer.Cell.fcQuad,
    hq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    neg_mulVec, mulVec_add, mulVec_smul, mulVec_neg, smul_neg]
  module

local notation "P" => c.parent F

omit l [Algebra ℚ A] in
private theorem update_gram :
    DifferentialLayer.gram (c.fChild F v) = Qᵀ * (DifferentialLayer.gram P * Q) := by
  simp only [DifferentialLayer.gram, DifferentialLayer.Cell.fChild, transpose_mul, mul_assoc]

omit l [Algebra ℚ A] in
private theorem update_beta :
    DifferentialLayer.beta (c.fChild F v) = Qᵀ * (DifferentialLayer.beta P * Q) +
      Qᵀ * (DifferentialLayer.gram P * T) - Tᵀ * (DifferentialLayer.gram P * Q) := by
  simp only [DifferentialLayer.beta, DifferentialLayer.gram,
    DifferentialLayer.Cell.fChild, transpose_mul, transpose_add, mul_add, add_mul,
    sub_mul, mul_sub, mul_assoc]
  abel

omit [Algebra ℚ A] in
theorem Laws.slow_gram_parent (i j) : c.slow (DifferentialLayer.gram P i j) := by
  simp only [DifferentialLayer.gram, DifferentialLayer.Cell.parent,
    mul_apply, transpose_apply, map_apply]
  exact DifferentialLayer.Cell.slow_sum fun _ _ => l.slow_mul (l.slow_avg _) (l.slow_avg _)

omit [Algebra ℚ A] in
theorem Laws.slow_beta_parent (i j) : c.slow (DifferentialLayer.beta P i j) := by
  simp only [DifferentialLayer.beta, DifferentialLayer.Cell.parent,
    Matrix.sub_apply, mul_apply, transpose_apply, map_apply]
  apply DifferentialLayer.Cell.slow.sub
  all_goals exact DifferentialLayer.Cell.slow_sum fun _ _ => l.slow_mul (l.slow_avg _) (l.slow_avg _)

private theorem finish_peel (z : DifferentialLayer.State A) (w) (hw : w = Q *ᵥ z.1 + T *ᵥ c.h z.1)
    (hd : c.h w = Q *ᵥ c.h z.1) :
    c.linFc (DifferentialLayer.gram P) (DifferentialLayer.beta P) v 0 0 w -
      DifferentialLayer.grad c.b (Cell.lagGradient c F v (c.h w)) =
      DifferentialLayer.gram (c.fChild F v) *ᵥ z.1 +
        DifferentialLayer.beta (c.fChild F v) *ᵥ c.h z.1 := by
  have gt : (DifferentialLayer.gram P)ᵀ = DifferentialLayer.gram P := by simp [DifferentialLayer.gram]
  have bt : (DifferentialLayer.beta P)ᵀ =
    -DifferentialLayer.beta P := by simp [DifferentialLayer.beta]
  rw [lagGradient, peel l v _ _ (Laws.slow_gram_parent l F) (Laws.slow_beta_parent l F) gt bt,
    hd, hw, update_gram, update_beta]
  simp only [mulVec_add, sub_mulVec, add_mulVec, ← mulVec_mulVec]
  abel

private theorem momentum (z) :
    c.linFc (DifferentialLayer.gram P) (DifferentialLayer.beta P) v 0 0 (Cell.fromLag c F v z).1
      - DifferentialLayer.grad c.b (Cell.fromLag c F v z).2 = (Cell.lagOp c F v z).1 := by
  have hd := displ_forward l F v z
  have hp : (Cell.fromLag c F v z).2 = z.2 +
    (Cell.lagGradient c) F v (c.h (Cell.fromLag c F v z).1) := by
    rw [hd]
    rfl
  rw [hp, DifferentialLayer.grad_add, sub_add_eq_sub_sub_swap,
    finish_peel l F v z (Cell.fromLag c F v z).1 rfl hd]
  rfl

end

theorem lin_inner [Algebra ℚ A] (c : DifferentialLayer.Cell A)
    (F : DifferentialLayer.Defo A) (v m) (x : DifferentialLayer.State A) :
    c.lin F v 0 0 m x = c.frozen.pack (c.avg ∘ x.1)
      (c.linFc (DifferentialLayer.gram (c.parent F))
        (DifferentialLayer.beta (c.parent F)) v 0 0 x.1 - m)
      (c.frozen.linDetRate v x.1) x.2 := by
  simp only [DifferentialLayer.Cell.lin, DifferentialLayer.Cell.parent_zero,
    DifferentialLayer.Cell.linGram_zero, DifferentialLayer.Cell.linBeta_zero,
    DifferentialLayer.force_zero, DifferentialLayer.post_zero, add_zero]

/-- Label displacement form of the frozen pivot. Exact identities:
see `LagId`, in particular `LagId.lin`. -/
theorem lag_identity [Algebra ℚ A] (c : DifferentialLayer.Cell A)
    (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A)
      (l : c.Laws) (hv : (c.frozen.km v).det = 1) :
    (Cell.LagId c) F v := by
  have det (z) : c.frozen.linDetRate v (Cell.fromLag c F v z).1 = (Cell.lagOp c F v z).2 :=
    det_lin l.frozen v _ _ hv (displ_forward l F v z)
  refine ⟨displ_forward l F v, momentum l F v, det, from_to l F v hv, to_from l F v hv, ?_⟩
  intro z m
  rw [lin_inner, DifferentialLayer.Cell.pack, det]
  rw [sub_right_comm]
  rw [show c.frozen.d = c.b from rfl, momentum l]
  rfl

end PressureFeedback.DifferentialLayer.Cell

end

end OAI.MathematicalPhysics.NavierStokes
