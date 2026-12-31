module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Tube


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

open Realm

variable {R : Realm X ι} {p : Packet R} {s : Stack R} {q : ℕ}

/-! ## Size and rank

Charge shear gradients to the vorticity cost of the two nodes.
-/

section

open Matrix

/-- Geometry of two adjacent nodes, at evaluation. -/
structure Turn (F C B H J F' C' B' G G' : Mat 𝓒) : Prop where
  parent : Triad F C G
  child : Triad F' C' G'
  elliptic (k : Vec 𝓒) (hk : star k = k) :
    ‖C *ᵥ k ⬝ᵥ C *ᵥ k‖ = ‖C *ᵥ k‖ ^ 2
  leap : F' = F * (1 + H)
  skew :
    let A := 1 + H
    B' = Aᵀ * B * A + Aᵀ * G * J - Jᵀ * G * A
  traceH : H.trace = 0
  traceJ : J.trace = 0

theorem tangent {A : Mat 𝓒} {l k : Vec 𝓒} (h : A.trace = 0)
    (eq : A = vecMulVec l k) : l ⬝ᵥ k = 0 := by
  rw [eq] at h
  exact h

@[scoped trop_rule] theorem outer_norm (x y : Vec 𝓒) : ‖vecMulVec x y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_vecMulVec_le ..

namespace Turn

variable {F C B H J F' C' B' G G' : Mat 𝓒} (h : Turn F C B H J F' C' B' G G')
include h

theorem dual : (1 + H) * C'ᵀ = Cᵀ := by
  calc
    _ = (Cᵀ * F) * (1 + H) * C'ᵀ := by rw [h.parent.left, one_mul]
    _ = _ := by rw [Matrix.mul_assoc Cᵀ F, ← h.leap, Matrix.mul_assoc, h.child.right, mul_one]

theorem dual' : C' * (1 + H)ᵀ = C := by simpa using congrArg transpose h.dual

theorem fixed {l k} (e : H = vecMulVec l k) : C' *ᵥ k = C *ᵥ k := by
  have fix : (1 + H)ᵀ *ᵥ k = k := by
    rw [transpose_add, transpose_one, add_mulVec, one_mulVec, e, transpose_vecMulVec,
      outer_mulVec, tangent h.traceH e, zero_smul, add_zero]
  conv_lhs => rw [← fix]
  rw [mulVec_mulVec, h.dual']

theorem curl :
    let W := F * J * C'ᵀ
    C' * B' * C'ᵀ - C * B * Cᵀ = W - Wᵀ := by
  have right : G * Cᵀ = Fᵀ := by
    rw [h.parent.gram, Matrix.mul_assoc, h.parent.right, mul_one]
  rw [h.skew, mul_sub, mul_add, sub_mul, add_mul]
  simp only [← Matrix.mul_assoc, h.dual']
  rw [Matrix.mul_assoc (C * B), h.dual, h.parent.co_gram,
    Matrix.mul_assoc (_ * Jᵀ * G), h.dual, Matrix.mul_assoc (C' * Jᵀ), right]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  abel

variable {l r k : Vec 𝓒} {L : ℝ}

/-- Rank-one shear. In physical units its size is already seen
by its skew part; by exact pullback algebra this is just a difference
of curls. -/
theorem size (eh : H = vecMulVec r k) (ej : J = vecMulVec l k)
    (hk : star k = k)
    (old : ‖C * B * Cᵀ‖ ≤ L) (next : ‖C' * B' * C'ᵀ‖ ≤ L) :
    ‖F *ᵥ l‖ * ‖C *ᵥ k‖ ≤ L := by
  have small : ‖F * J * C'ᵀ - (F * J * C'ᵀ)ᵀ‖ ≤ L := by
    rw [← h.curl]
    trop [old, next]
  rw [ej, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, h.fixed eh, transpose_vecMulVec] at small
  let v := F *ᵥ l; let n := C *ᵥ k
  have tan : v ⬝ᵥ n = 0 := (h.parent.pair _ _).trans (tangent h.traceJ ej)
  have bound := norm_mulVec_le (vecMulVec v n - vecMulVec n v) n
  rw [sub_mulVec, outer_mulVec, outer_mulVec, tan, zero_smul, sub_zero, norm_smul,
    h.elliptic k hk] at bound
  trop [bound, small]

end Turn

theorem trace_me (x : X) (θ : Θ ι) (A : Mat R.A) :
    (R.me x θ A).trace = R.eval x θ A.trace := by simp [trace]

end

/-! ## Change of frame -/

namespace Stack

variable (s : Stack R) (q : ℕ)

def shear := 1 + s.H q
def unshear := 1 - s.H q

/-- Correction including the primitive term. -/
def corr (x) := s.H q *ᵥ x + s.J q *ᵥ vec R.P x

/-- Push child unknown to parent units. -/
def push (x) := x + s.corr q x

/-- Lift parent unknown through the shear. -/
def lift (x) := x - s.corr q x

theorem push_eq (x) : s.push q x = s.shear q *ᵥ x + s.J q *ᵥ vec R.P x := by
  rw [push, corr, shear, Matrix.add_mulVec, Matrix.one_mulVec, add_assoc]

/-- Residual change between `parent.act y` and `child.act (lift y)`. -/
def edge (y) :=
  (s.H q)ᵀ *ᵥ (s.N q).act y - (s.J q)ᵀ *ᵥ (s.N q).G *ᵥ vec R.P y

end Stack

namespace Packet

open Stack

theorem Framed.curl {n : Frame R} (h : p.Framed q n) (x θ) :
    let C := R.me x θ n.C
    ‖C * R.me x θ n.B * Cᵀ‖ ≤ p.C ^ 5 := by
  trop [h.sizeC x θ, h.sizeB x θ]

namespace Layer
variable (h : p.Layer s q)
include h

theorem price : 1 < p.C := h.here.valid.price

theorem turn (x θ) :
    let l := s.N q; let r := s.N (q + 1); let M := R.me x θ
    Turn (M l.F) (M l.C) (M l.B) (M (s.H q)) (M (s.J q))
      (M r.F) (M r.C) (M r.B) (M l.G) (M r.G) := by
  refine ⟨h.parent.point x θ, h.child.point x θ, h.parent.elliptic x θ, ?_, ?_, ?_, ?_⟩
  · rw [h.frame, map_mul, map_add, map_one]
  · simp only [h.skew, map_sub, map_mul, map_add, map_one, me_transpose]
  · rw [trace_me, h.rippleH.trace, map_zero]
  · rw [trace_me, h.rippleJ.trace, map_zero]

theorem sizeH (x θ) : ‖R.me x θ (s.H q)‖ ≤ p.C ^ 3 := by
  have ht := h.turn x θ
  have eq : R.me x θ (s.H q) =
      (R.me x θ (s.N q).C)ᵀ * R.me x θ (s.N (q + 1)).F - 1 := by
    rw [ht.leap, ← Matrix.mul_assoc, ht.parent.left, one_mul, add_sub_cancel_left]
  rw [eq]
  trop [h.parent.sizeC x θ, h.child.sizeF x θ, h.price.le]

theorem sizeJ (x θ) : ‖R.me x θ (s.J q)‖ ≤ p.C ^ 8 := by
  have ht := h.turn x θ
  obtain ⟨k, hk, ⟨r, er⟩, l, el⟩ := h.rank x θ
  rw [el]
  trop [ht.size er el hk (h.parent.curl x θ) (h.child.curl x θ),
    congrArg norm (ht.parent.recover l), congrArg norm (ht.parent.recover_dual k),
    h.parent.sizeC x θ, h.parent.sizeF x θ]

/-- All four vanishing products, by rank one with common row and trace zero. -/
theorem vanish {A B} (a : A ∈ ({s.H q, s.J q} : Set _))
    (b : B ∈ ({s.H q, s.J q} : Set _)) : A * B = 0 :=
  mat_ext fun x θ => by
    obtain ⟨k, _, rh, rj⟩ := h.rank x θ
    have t := h.turn x θ
    have data {C} (c : C ∈ ({s.H q, s.J q} : Set _)) :
        Row (R.me x θ C) k ∧ (R.me x θ C).trace = 0 := by
      rcases c with rfl | rfl
      · exact ⟨rh, t.traceH⟩
      · exact ⟨rj, t.traceJ⟩
    obtain ⟨⟨_, ha⟩, -⟩ := data a
    obtain ⟨⟨_, hb⟩, tr⟩ := data b
    rw [map_mul, map_zero, ha, hb, Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm,
      tangent tr hb, zero_smul, Matrix.vecMulVec_zero]

theorem shear_unshear : s.shear q * s.unshear q = 1 := by
  simp [shear, unshear, add_mul, mul_sub, h.vanish]

theorem unshear_shear : s.unshear q * s.shear q = 1 :=
  mul_eq_one_comm.mp h.shear_unshear

theorem prim_corr (x) : vec R.P (s.corr q x) = s.H q *ᵥ vec R.P x :=
  moving_matrix h.moves x

theorem prim_push (x) : vec R.P (s.push q x) = s.shear q *ᵥ vec R.P x := by
  rw [push, map_add, h.prim_corr, shear, Matrix.add_mulVec, Matrix.one_mulVec]

theorem corr_sq (x) : s.corr q (s.corr q x) = 0 := by
  rw [corr, h.prim_corr, corr, Matrix.mulVec_add]
  simp [Matrix.mulVec_mulVec, h.vanish]

theorem push_lift (x) : s.push q (s.lift q x) = x := by
  have sub a b : s.corr q (a - b) = s.corr q a - s.corr q b := by
    simp only [corr, Matrix.mulVec_sub, map_sub]
    abel
  rw [push, lift, sub, h.corr_sq, sub_zero, sub_add_cancel]

theorem lift_push (x) : s.lift q (s.push q x) = x := by
  have add a b : s.corr q (a + b) = s.corr q a + s.corr q b := by
    simp only [corr, Matrix.mulVec_add, map_add]
    abel
  rw [lift, push, add, h.corr_sq, add_zero, add_sub_cancel_right]

/-- Frame update in the Gram representation. -/
theorem gram :
    (s.N (q + 1)).G = (s.shear q)ᵀ * (s.N q).G * s.shear q := by
  simp only [shear, Frame.G, h.frame, Matrix.transpose_mul, mul_assoc]

/-- Exact change of variables for the label equation. -/
theorem act (x) :
    (s.N (q + 1)).act x =
      (s.shear q)ᵀ *ᵥ (s.N q).act (s.push q x) -
        (s.J q)ᵀ *ᵥ (s.N q).G *ᵥ vec R.P (s.push q x) := by
  rw [Frame.act_apply, Frame.act_apply, h.gram, h.skew,
    h.prim_push, push_eq, ← shear]
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.add_mulVec]
  abel

theorem act_edge (x) :
    (s.N (q + 1)).act x =
      (s.N q).act (s.push q x) + s.edge q (s.push q x) := by
  rw [h.act, shear, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.add_mulVec, Matrix.one_mulVec, edge, add_sub_assoc]

theorem act_lift (y) :
    (s.N (q + 1)).act (s.lift q y) = (s.N q).act y + s.edge q y := by
  rw [h.act_edge, h.push_lift]

theorem free_unshear : R.freeM (q + 1) (s.unshear q) :=
  freeM_one.sub h.rippleH.free

theorem at_unshear (x θ) : ‖R.me x θ (s.unshear q)‖ ≤ p.C ^ 3 := by
  rw [unshear, map_sub, map_one]
  trop [h.price, h.sizeH x θ]

/-- Cost of the correction, pointwise given costs of x and primitive. -/
theorem at_corr {y θ x M}
    (hx : ‖R.ve y θ x‖ ≤ M) (hp : ‖R.ve y θ (vec R.P x)‖ ≤ M) :
    ‖R.ve y θ (s.corr q x)‖ ≤ p.C ^ 8 * M := by
  rw [corr, map_add, ve_mulVec, ve_mulVec]
  trop [h.price, h.sizeH y θ, h.sizeJ y θ, hx, hp]

theorem free_corr {x} (hx : R.freeV (q + 1) x) : R.freeV (q + 1) (s.corr q x) :=
  (h.rippleH.free.mulVec hx).add (h.rippleJ.free.mulVec hx.prim)

theorem free_push {x} (hx : R.freeV (q + 1) x) : R.freeV (q + 1) (s.push q x) :=
  hx.add (h.free_corr hx)

theorem free_lift {x} (hx : R.freeV (q + 1) x) : R.freeV (q + 1) (s.lift q x) :=
  hx.sub (h.free_corr hx)

end Layer

/-! ## Divergence and curl identities for ripple matrices -/

open Matrix in
theorem Ripple.zero : p.Ripple q 0 where
  free _ _ := free_zero
  trace := trace_zero _ _
  row _ := ClosedFor.zero
  mean _ _ := map_zero _

namespace Ripple

variable {A} (h : p.Ripple q A)
include h

theorem div_col (j) : ∑ i, p.D₀ q i (A i j) = 0 := by
  calc
    _ = ∑ i, p.D₀ q j (A i i) := Finset.sum_congr rfl fun i _ => h.row i i j
    _ = p.D₀ q j A.trace := (map_sum ..).symm
    _ = 0 := by rw [h.trace, map_zero]

theorem div_mul (x) :
    div (p.D q) (A *ᵥ x) = ∑ j, (Aᵀ *ᵥ grad (p.D q) (x j)) j := by
  simp only [div_apply, Matrix.mulVec, dotProduct, map_sum, D_mul, grad_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h.div_col, zero_mul, zero_add]

theorem curl_transpose (x i j) :
    p.D q i ((Aᵀ *ᵥ x) j) - p.D q j ((Aᵀ *ᵥ x) i) =
      ∑ k, (A k j * p.D q i (x k) - A k i * p.D q j (x k)) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, Matrix.transpose_apply,
    D_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [h.row k i j, add_sub_add_left_eq_sub]

end Ripple

/-! ## Triangular structure at fast slots

On a lower-slot input, `corr` lands in `Z`, and `edge` is a closed
oscillation.
-/

private theorem mean_mul {A : Mat R.A} (hz : ∀ i j, R.cut q (A i j) = 0)
    {x} (hx : R.freeV q x) : vec (R.cut q) (A *ᵥ x) = 0 := by
  funext i
  simp only [vec_apply, Matrix.mulVec, dotProduct, map_sum, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [mul_comm, R.cut_mul (hx j), hz, mul_zero]

theorem Ripple.div_fast (hc : p.Here q) (fast : p.b < q)
    {A} (h : p.Ripple q A) {x} (hx : R.freeV q x) :
    div (p.D q) (A *ᵥ x) = 0 := by
  have z j : grad (p.D q) (x j) = 0 := funext (hc.fast_free fast (hx j))
  rw [h.div_mul]
  simp [z]

theorem Ripple.closed_fast (hc : p.Here q) (fast : p.b < q)
    {A} (h : p.Ripple q A) {x} (hx : R.freeV q x) :
    ClosedFor (p.D q) (Aᵀ *ᵥ x) := by
  intro i j
  rw [← sub_eq_zero, h.curl_transpose]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [hc.fast_free fast (hx k), mul_zero, sub_self]

namespace Layer

variable (h : p.Layer s q) {x : Vec R.A}
include h

theorem mean_corr (hx : R.freeV q x) : vec (R.cut q) (s.corr q x) = 0 := by
  rw [corr, map_add, mean_mul h.rippleH.mean hx, mean_mul h.rippleJ.mean hx.prim,
    add_zero]

theorem corr_sol (fast : p.b < q) (hx : R.freeV q x) :
    div (p.D q) (s.corr q x) = 0 := by
  rw [corr, map_add, h.rippleH.div_fast h.here fast hx,
    h.rippleJ.div_fast h.here fast hx.prim, add_zero]

theorem mean_edge (hx : R.freeV q x) : vec (R.cut q) (s.edge q x) = 0 := by
  rw [edge, map_sub, mean_mul _ (h.parent.free_act hx),
    mean_mul _ (h.parent.freeG.mulVec hx.prim), sub_self]
  · exact fun i j => h.rippleJ.mean j i
  · exact fun i j => h.rippleH.mean j i

theorem edge_closed (fast : p.b < q) (hx : R.freeV q x) :
    ClosedFor (p.D q) (s.edge q x) :=
  (h.rippleH.closed_fast h.here fast (h.parent.free_act hx)).sub
    (h.rippleJ.closed_fast h.here fast (h.parent.freeG.mulVec hx.prim))

end Layer
end Packet

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
