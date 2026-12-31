module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API

/-!
# Angular calculus

Basic tangent-plane and vector-calculus identities, in an abstract
differential algebra on the wall cylinder.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Matrix

abbrev Vec (A : Type) := Col 3 A
abbrev Mat (A : Type) := Sq 3 A

variable {A : Type} [CommRing A]

structure Pole (A : Type) [CommRing A] where
  n : Vec A
  unit : n ⬝ᵥ n = 1

local notation "dy" => vecMulVec

section
variable {m n k : Type}

theorem dy_app [Fintype n] (u : m → A) (v w : n → A) :
    dy u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

theorem dy_mul [Fintype n] (u : m → A) (v : n → A) (M : Matrix n k A) :
    dy u v * M = dy u (Mᵀ *ᵥ v) := by rw [vecMulVec_mul, mulVec_transpose]

theorem dot_mv [Fintype m] [Fintype n] (u : m → A) (M : Matrix m n A) (v : n → A) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]

end

def hat (u : Vec A) : Mat A :=
  of (vec3 (vec3 0 (-u 2) (u 1)) (vec3 (u 2) 0 (-u 0)) (vec3 (-u 1) (u 0) 0))

theorem hatT (u : Vec A) : (hat u)ᵀ = -hat u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hat]

theorem hat_cross (u v : Vec A) : hat u *ᵥ v = crossProduct u v := by
  funext i
  fin_cases i <;> simp [hat, mulVec, dotProduct, Fin.sum_univ_three, cross_apply, sub_eq_add_neg, add_comm]

theorem hat_swap (u v : Vec A) : hat u *ᵥ v = -(hat v *ᵥ u) := by
  rw [hat_cross, hat_cross, cross_anticomm]

theorem hat_pair (u v : Vec A) :
    hat u * hat v = dy v u - (v ⬝ᵥ u) • 1 := by
  apply ext_of_mulVec_single; intro i
  rw [sub_mulVec, smul_mulVec, one_mulVec, dy_app, ← mulVec_mulVec, hat_cross, hat_cross,
    cross_cross_eq_smul_sub_smul']

namespace Pole
variable (p : Pole A)

def Q : Mat A := 1 - dy p.n p.n
def J : Mat A := hat p.n
def Tan (v : Vec A) : Prop := p.n ⬝ᵥ v = 0

theorem QT : p.Qᵀ = p.Q := by simp [Q, transpose_vecMulVec]
theorem JT : p.Jᵀ = -p.J := hatT _

theorem Q_proj (v) : p.Q *ᵥ v = v - (p.n ⬝ᵥ v) • p.n := by
  rw [Q, sub_mulVec, one_mulVec, dy_app]

theorem Qn : p.Q *ᵥ p.n = 0 := by rw [Q_proj, p.unit, one_smul, sub_self]

theorem Jn : p.J *ᵥ p.n = 0 := by simp [J, hat_cross]

theorem Q_tan (v) : p.Tan (p.Q *ᵥ v) := by rw [Tan, dot_mv, QT, Qn, zero_dotProduct]

theorem J_tan (v) : p.Tan (p.J *ᵥ v) := by rw [Tan, dot_mv, JT, neg_mulVec, Jn, neg_zero, zero_dotProduct]

theorem Tan.proj {p : Pole A} {v} (h : p.Tan v) : p.Q *ᵥ v = v := by
  rw [Q_proj, h, zero_smul, sub_zero]

theorem mul_Q {m : Type} {M : Matrix m (Fin 3) A} (h : M *ᵥ p.n = 0) :
    M * p.Q = M := by simp [Q, Matrix.mul_sub, mul_vecMulVec, h]

theorem Q_mul {m : Type} {M : Matrix (Fin 3) m A} (h : Mᵀ *ᵥ p.n = 0) :
    p.Q * M = M := by
  rw [Q, Matrix.sub_mul, Matrix.one_mul, dy_mul, h, sub_eq_self]
  ext; exact mul_zero _

theorem QQ : p.Q * p.Q = p.Q := p.mul_Q p.Qn

theorem JQ : p.J * p.Q = p.J := p.mul_Q p.Jn

theorem QJ : p.Q * p.J = p.J := p.Q_mul (by rw [JT, neg_mulVec, Jn, neg_zero])

theorem JJ : p.J * p.J = -p.Q := by
  rw [J, hat_pair, p.unit, one_smul, Q, neg_sub]

theorem trQ : p.Q.trace = 2 := by
  rw [Q, trace_sub, trace_one, trace_vecMulVec, p.unit]
  norm_num

/-! The plane has dimension two. The projected cross product only sees
one tangential factor, and rank-one tensors transform very simply under
quarter-turns. -/

theorem cross_proj {u} (hu : p.Tan u) (v) :
    p.Q *ᵥ (hat v *ᵥ u) = (p.n ⬝ᵥ v) • (p.J *ᵥ u) := by
  rw [← neg_neg p.Q, ← JJ, neg_mulVec, ← mulVec_mulVec, mulVec_mulVec u p.J (hat v)]
  rw [show p.J * hat v = _ from hat_pair .., sub_mulVec, dy_app, smul_mulVec, one_mulVec, hu,
    zero_smul, zero_sub, mulVec_neg, neg_neg, mulVec_smul, dotProduct_comm v]

theorem dy_J {u} (hu : p.Tan u) (v) :
    dy (p.J *ᵥ u) (p.J *ᵥ v) = (u ⬝ᵥ v) • p.Q - dy (p.Q *ᵥ v) u := by
  suffices ∀ x, ((p.J *ᵥ v) ⬝ᵥ x) • (p.J *ᵥ u) = (u ⬝ᵥ v) • (p.Q *ᵥ x) - (u ⬝ᵥ x) • (p.Q *ᵥ v) by
    apply ext_of_mulVec_single
    intro i
    rw [sub_mulVec, smul_mulVec, dy_app, dy_app, this]
  intro x
  have h := p.cross_proj hu (hat v *ᵥ x)
  rw [dot_mv, hatT, neg_mulVec, ← hat_swap, ← J, hat_cross, hat_cross, cross_cross_eq_smul_sub_smul,
    mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_comm v, dotProduct_comm x] at h
  exact h.symm

structure Plane (M : Mat A) : Prop where
  left : p.Q * M = M
  right : M * p.Q = M

theorem Tan.dy {p : Pole A} {u v} (hu : p.Tan u) (hv : p.Tan v) :
    p.Plane (dy u v) := ⟨by rw [mul_vecMulVec, hu.proj], by rw [dy_mul, QT, hv.proj]⟩

theorem plane_Q : p.Plane p.Q := ⟨p.QQ, p.QQ⟩

theorem plane_J : p.Plane p.J := ⟨p.QJ, p.JQ⟩

variable {p} {M N : Mat A}

theorem Plane.kill (h : p.Plane M) : M *ᵥ p.n = 0 := by
  rw [← h.right, ← mulVec_mulVec, Qn, mulVec_zero]

theorem Plane.tan (h : p.Plane M) (x) : p.Tan (M *ᵥ x) := by
  rw [← h.left, ← mulVec_mulVec]
  exact p.Q_tan _

theorem Plane.transpose (h : p.Plane M) : p.Plane Mᵀ :=
  ⟨by rw [← p.QT, ← transpose_mul, h.right],
   by rw [← p.QT, ← transpose_mul, h.left]⟩

theorem Plane.mul (h : p.Plane M) (g : p.Plane N) : p.Plane (M * N) :=
  ⟨by rw [← Matrix.mul_assoc, h.left], by rw [Matrix.mul_assoc, g.right]⟩

theorem Plane.rotate (h : p.Plane M) :
    p.J * M * p.Jᵀ = M.trace • p.Q - Mᵀ := by
  have e {u v} (hu : p.Tan u) (hv : p.Tan v) :
      p.J * dy u v * p.Jᵀ = (dy u v).trace • p.Q - (dy u v)ᵀ := by
    rw [trace_vecMulVec, transpose_vecMulVec, mul_vecMulVec, dy_mul, transpose_transpose,
      p.dy_J hu, hv.proj]
  have m : (∑ i, dy (M.col i) (p.Q.col i)) = M := calc
    _ = M * p.Qᵀ := by ext; rw [Matrix.sum_apply]; rfl
    _ = M := by rw [QT, h.right]
  rw [← m, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Finset.sum_smul, transpose_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_single_one, ← mulVec_single_one]
  exact e (h.tan _) (p.Q_tan _)

theorem Plane.relation (h : p.Plane M) :
    p.J * M = M.trace • p.J - Mᵀ * p.J := by
  have e := congrArg (· * p.J) h.rotate
  rw [Matrix.sub_mul, Matrix.smul_mul, QJ, Matrix.mul_assoc, JT, Matrix.neg_mul, JJ, neg_neg,
    Matrix.mul_assoc, h.right] at e
  exact e

theorem Plane.antisymm (h : p.Plane M) :
    M - Mᵀ = (M * p.Jᵀ).trace • p.J := by
  have e := (p.plane_J.transpose.mul h).relation
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, JJ, Matrix.mul_neg, h.transpose.right,
    ← Matrix.mul_assoc, trace_mul_comm, JT, Matrix.mul_neg, JJ, neg_neg, h.left, sub_neg_eq_add] at e
  rw [JT]
  exact sub_eq_iff_eq_add.mpr e

structure STF (p : Pole A) (M : Mat A) : Prop extends p.Plane M where
  symm : Mᵀ = M
  tr : M.trace = 0

theorem STF.quarter (h : p.STF M) : p.J * M = M * p.Jᵀ := by
  rw [h.relation, h.symm, h.tr, zero_smul, zero_sub, JT, Matrix.mul_neg]

variable [Zoom] [Algebra K A]

local notation "half" => (2 : K)⁻¹

theorem sym_trace_zero (hm : Mᵀ = M) (hn : Nᵀ = -N) : (M * N).trace = 0 := by
  have e : (M * N).trace = -(M * N).trace := by
    nth_rw 1 [← trace_transpose]
    rw [transpose_mul, hm, hn, Matrix.neg_mul, trace_neg, trace_mul_comm]
  have a : (2 : K) • (M * N).trace = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact e
  exact (smul_eq_zero.mp a).resolve_left two_ne_zero

theorem STF.rotated (h : p.STF M) : p.STF (p.J * M) :=
  ⟨p.plane_J.mul h.toPlane, by rw [transpose_mul, h.symm, h.quarter],
    by rw [trace_mul_comm, sym_trace_zero h.symm p.JT]⟩

def tf (p : Pole A) : Mat A →ₗ[K] Mat A where
  toFun M :=
    let B := p.Q * M * p.Q
    half • (B + Bᵀ - B.trace • p.Q)
  map_add' M N := by
    simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, trace_add, add_smul]
    module
  map_smul' t M := by
    dsimp only
    rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, trace_smul,
      smul_assoc, ← smul_add, ← smul_sub, smul_comm half t]

theorem tf_eq (p : Pole A) (M) {B} (e : p.Q * M * p.Q = B) :
    p.tf M = half • (B + Bᵀ - B.trace • p.Q) := by subst B; rfl

theorem Plane.tf_eq (h : p.Plane M) : p.tf M = half • (M + Mᵀ - M.trace • p.Q) :=
  p.tf_eq M (by rw [h.left, h.right])

theorem stf_tf (p : Pole A) (M) : p.STF (p.tf M) := by
  let B := p.Q * M * p.Q
  have h : p.Plane B :=
    ⟨by unfold B; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, QQ],
     by unfold B; rw [Matrix.mul_assoc, QQ]⟩
  rw [p.tf_eq _ (B := B) rfl]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, h.left, h.transpose.left,
      Matrix.mul_smul, QQ]
  · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, h.right, h.transpose.right,
      Matrix.smul_mul, QQ]
  · rw [transpose_smul, transpose_sub, transpose_add, transpose_transpose, transpose_smul,
      QT, add_comm Bᵀ]
  · simp [trQ, mul_two]

theorem STF.tf_fix (h : p.STF M) : p.tf M = M := by
  rw [h.tf_eq, h.symm, h.tr, zero_smul, sub_zero, ← two_smul K, inv_smul_smul₀ two_ne_zero]

theorem stf_iff : p.STF M ↔ p.tf M = M :=
  ⟨STF.tf_fix, fun h => h ▸ p.stf_tf M⟩

/-- Algebraic symbol identity for the trace-free stretch. -/
theorem tf_dy (hm : p.STF M) {u} (hu : p.Tan u) :
    p.tf (dy u (M *ᵥ u)) = half • ((u ⬝ᵥ u) • M) := by
  let v := M *ᵥ u
  have hv : p.Tan v := hm.tan _
  have hj : p.J *ᵥ v = -(M *ᵥ (p.J *ᵥ u)) := by
    unfold v; rw [mulVec_mulVec, hm.quarter, JT, Matrix.mul_neg, neg_mulVec, mulVec_mulVec]
  rw [(hu.dy hv).tf_eq, transpose_vecMulVec, trace_vecMulVec]
  refine congrArg (half • ·) ?_
  calc
    _ = dy u v - dy (p.J *ᵥ u) (p.J *ᵥ v) := by rw [p.dy_J hu, hv.proj]; abel
    _ = (dy u u + dy (p.J *ᵥ u) (p.J *ᵥ u)) * M := by
      rw [Matrix.add_mul, dy_mul, dy_mul, hm.symm, hj, vecMulVec_neg, sub_neg_eq_add]
    _ = _ := by rw [p.dy_J hu, hu.proj, add_sub_cancel, Matrix.smul_mul, hm.left]

end Pole

section Derivative

variable [Zoom] [Algebra K A]

abbrev Der (A : Type) [CommRing A] [Algebra K A] := Derivation K A A

/-- Entrywise actions of a derivation. -/
def vD (D : Der A) : Vec A →ₗ[K] Vec A where
  toFun v i := D (v i)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' t v := funext fun i => D.toLinearMap.map_smul t (v i)

def mD (D : Der A) : Mat A →ₗ[K] Mat A where
  toFun M := of fun i j => D (M i j)
  map_add' M N := Matrix.ext fun i j => map_add D (M i j) (N i j)
  map_smul' t M := Matrix.ext fun i j => D.toLinearMap.map_smul t (M i j)

variable (D : Der A)

theorem der_mul (a b : A) : D (a * b) = D a * b + a * D b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

theorem der_dot (u v) : D (u ⬝ᵥ v) = vD D u ⬝ᵥ v + u ⬝ᵥ vD D v := by
  simp only [dotProduct, map_sum, der_mul, Finset.sum_add_distrib]; rfl

theorem vD_mv (M) (u) :
    vD D (M *ᵥ u) = mD D M *ᵥ u + M *ᵥ vD D u :=
  funext fun i => der_dot D (M i) u

theorem mD_hat (u) : mD D (hat u) = hat (vD D u) := by
  ext i j
  change D (hat u i j) = _
  fin_cases i <;> fin_cases j <;> simp [hat] <;> rfl

end Derivative

variable [Zoom] [Algebra K A]

/-- An abstract cylindrical differential algebra.
`D i`: angular derivative along the projected coordinate vector.
`T`: display-time derivative; axes rotate with matrix `B`. -/
structure Cyl (A : Type) [CommRing A] [Algebra K A] extends Pole A where
  D : Fin 3 → Der A
  T : Der A
  B : Mat A
  skew : ∃ w, B = hat w
  DB i : mD (D i) B = 0
  Dn i : vD (D i) n = toPole.Q i
  Tn : vD T n + B *ᵥ n = 0
  tangent f : n ⬝ᵥ (fun i => D i f) = 0
  DD f i j : D i (D j f) - D j (D i f) = n i * D j f - n j * D i f
  DT f i : D i (T f) = T (D i f) + B i ⬝ᵥ (fun j => D j f)

namespace Cyl
variable (c : Cyl A)

local notation "half" => (2 : K)⁻¹

def grad : A →ₗ[K] Vec A := LinearMap.pi fun i => (c.D i).toLinearMap

def jac : Vec A →ₗ[K] Mat A where
  toFun v := of fun i => vD (c.D i) v
  map_add' u v := Matrix.ext fun i j => congrFun (map_add (vD (c.D i)) u v) j
  map_smul' t u := Matrix.ext fun i j => congrFun (map_smul (vD (c.D i)) t u) j

def div : Vec A →ₗ[K] A where
  toFun u := (c.jac u).trace
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def delta : Mat A →ₗ[K] Vec A where
  toFun M j := c.div (M.col j)
  map_add' M N := funext fun j => map_add c.div (M.col j) (N.col j)
  map_smul' t M := funext fun j => map_smul c.div t (M.col j)

def proj : Vec A →ₗ[K] Vec A := c.Q.mulVecLin.restrictScalars K
def star : Vec A →ₗ[K] Vec A := c.J.mulVecLin.restrictScalars K

def stretch : Vec A →ₗ[K] Mat A := c.tf.comp c.jac
def divM : Mat A →ₗ[K] Vec A := c.proj.comp c.delta

/-- Negative spectrum convention, opposite `Wall.lap`. -/
def lap : A →ₗ[K] A := c.div.comp c.grad

def dot : A →ₗ[K] A := c.T.toLinearMap

def dotV : Vec A →ₗ[K] Vec A := vD c.T + c.B.mulVecLin.restrictScalars K

def dotM : Mat A →ₗ[K] Mat A where
  toFun M := mD c.T M + (c.B * M - M * c.B)
  map_add' _ _ := by rw [map_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add,
                           smul_sub]

theorem jac_row (u) (i) : c.jac u i = vD (c.D i) u := rfl

theorem jac_col (u) (j) : (c.jac u).col j = c.grad (u j) := rfl

theorem div_eq (u) : c.div u = ∑ i, c.D i (u i) := rfl

theorem delta_eq (M) (j) : c.delta M j = c.div (M.col j) := rfl

theorem lap_eq (f) : c.lap f = c.div (c.grad f) := rfl

theorem grad_tan (f) : c.Tan (c.grad f) := c.tangent f
theorem star_tan (u) : c.Tan (c.star u) := c.J_tan u
theorem divM_tan (M) : c.Tan (c.divM M) := c.Q_tan _
theorem stretch_stf (u) : c.STF (c.stretch u) := c.stf_tf _

theorem star_eq (u) : c.star u = c.J *ᵥ u := rfl

theorem star_star {u} (h : c.Tan u) : c.star (c.star u) = -u := by
  rw [star_eq, star_eq, mulVec_mulVec, c.JJ, neg_mulVec, h.proj]

theorem jac_n : c.jac c.n = c.Q := Matrix.ext fun i j => congrFun (c.Dn i) j

theorem grad_n (i) : c.grad (c.n i) = c.Q i := by
  rw [← jac_col, jac_n]
  exact congrArg (· i) c.QT

theorem jac_left (u) : c.Q * c.jac u = c.jac u :=
  Matrix.ext fun i j => congrFun (c.grad_tan (u j)).proj i

theorem jac_zero (u) : (c.jac u)ᵀ *ᵥ c.n = 0 := by
  rw [← jac_left, transpose_mul, c.QT, ← mulVec_mulVec, c.Qn, mulVec_zero]

theorem jac_right {u} (h : c.Tan u) : c.jac u *ᵥ c.n = -u := by
  funext i
  have e := der_dot (c.D i) c.n u
  rw [h, map_zero, c.Dn, dotProduct_comm c.n] at e
  change 0 = (c.Q *ᵥ u) i + _ at e
  rw [h.proj, add_comm] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem div_n : c.div c.n = 2 := by
  change (c.jac _).trace = _
  rw [jac_n, c.trQ]

theorem div_mul (f : A) (u) : c.div (f • u) = f * c.div u + c.grad f ⬝ᵥ u := by
  rw [add_comm]
  simp only [div_eq, Pi.smul_apply, smul_eq_mul, der_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

theorem delta_mul (f : A) (M) : c.delta (f • M) = f • c.delta M + Mᵀ *ᵥ c.grad f := by
  funext j
  rw [delta_eq, show (f • M).col j = f • M.col j from rfl, div_mul, dotProduct_comm]
  rfl

theorem delta_dy (u v) : c.delta (dy u v) = c.div u • v + (c.jac v)ᵀ *ᵥ u := by
  funext j
  rw [delta_eq, show (dy u v).col j = v j • u from funext fun i => mul_comm _ _, div_mul, mul_comm]
  rfl

theorem delta_identity : c.delta 1 = 0 := by
  funext j
  rw [delta_eq, div_eq]
  exact Finset.sum_eq_zero fun i _ => by simp [one_apply]; split <;> simp

theorem delta_Q : c.delta c.Q = -(c.n + c.n) := by
  rw [Pole.Q, map_sub, delta_identity, delta_dy, jac_zero, div_n, add_zero, zero_sub, two_smul]

theorem lap_n (i) : c.lap (c.n i) = -(2 * c.n i) := by
  rw [lap_eq, ← jac_col, ← delta_eq, jac_n, delta_Q, two_mul]; rfl

def cov (u) := c.jac u * c.Q

theorem cov_plane (u) : c.Plane (c.cov u) :=
  ⟨by rw [cov, ← Matrix.mul_assoc, jac_left], by rw [cov, Matrix.mul_assoc, c.QQ]⟩

theorem cov_eq {u} (h : c.Tan u) : c.cov u = c.jac u + dy u c.n := by
  rw [cov, Pole.Q, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, jac_right c h,
    neg_vecMulVec, sub_neg_eq_add]

theorem cov_trace (u) : (c.cov u).trace = c.div u := by
  rw [cov, trace_mul_comm, jac_left]; rfl

theorem cov_row (u) (i) : c.cov u i = c.Q *ᵥ vD (c.D i) u := by
  rw [cov]
  conv_rhs => rw [← jac_row, ← c.QT, mulVec_transpose]
  rfl

theorem cov_star {u} (h : c.Tan u) : c.cov (c.star u) = c.cov u * c.Jᵀ := by
  refine Matrix.ext fun i j => ?_
  rw [cov_row, star_eq, vD_mv, Pole.J, mD_hat, mulVec_add, c.cross_proj h, c.Dn]
  have e : c.n ⬝ᵥ c.Q i = 0 := by rw [dotProduct_comm]; exact congrFun c.Qn i
  rw [e, zero_smul, zero_add, ← Pole.J, mulVec_mulVec, c.QJ, cov, Matrix.mul_assoc, c.JT,
    Matrix.mul_neg, c.QJ, ← c.JT, Matrix.mul_apply]
  exact dotProduct_comm ..

theorem curl {u} (h : c.Tan u) :
    c.cov u - (c.cov u)ᵀ = c.div (c.star u) • c.J := by
  rw [(c.cov_plane u).antisymm, ← cov_star c h, cov_trace]

theorem cov_grad (f) : (c.cov (c.grad f))ᵀ = c.cov (c.grad f) := by
  rw [cov_eq c (c.grad_tan f)]
  refine Matrix.ext fun i j => ?_
  change c.D j (c.D i f) + c.D j f * c.n i = c.D i (c.D j f) + c.D i f * c.n j
  linear_combination c.DD f j i

theorem div_curl (f) : c.div (c.star (c.grad f)) = 0 := by
  rw [← cov_trace, cov_star c (c.grad_tan f)]
  exact Pole.sym_trace_zero (c.cov_grad f) (by rw [transpose_transpose, c.JT, neg_neg])

theorem delta_J : c.delta c.J = 0 := by
  funext i
  calc
    _ = c.div (c.star (c.grad (c.n i))) := by
      rw [delta_eq, ← jac_col, jac_n, star_eq]
      exact congrArg c.div (congrArg (fun M => M.col i) c.JQ.symm)
    _ = 0 := c.div_curl _

/-- Extrinsic Laplacian on vectors. -/
def lapV (u : Vec A) := fun i => c.lap (u i)

theorem delta_cov {u} (h : c.Tan u) :
    c.delta (c.cov u) = c.lapV u + (c.div u • c.n + u) := by
  rw [cov_eq c h, map_add, delta_dy, jac_n, c.QT, h.proj]
  rfl

theorem delta_jacT (u) :
    c.delta (c.jac u)ᵀ - c.grad (c.div u) =
      c.jac u *ᵥ c.n - c.div u • c.n := by
  funext i
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => c.DD (u j) j i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at e
  change c.delta _ i - c.D i (c.div u) = (c.jac u i) ⬝ᵥ c.n - c.div u * c.n i
  rw [dotProduct_comm, mul_comm, div_eq, map_sum]
  exact e

theorem delta_covT {u} (h : c.Tan u) :
    c.delta (c.cov u)ᵀ = c.grad (c.div u) - c.div u • c.n + u := by
  rw [cov_eq c h, transpose_add, transpose_vecMulVec, map_add, delta_dy, div_n, jac_zero,
    sub_eq_iff_eq_add.mp (c.delta_jacT u), jac_right c h, two_smul]
  abel

theorem lapV_eq {u} (h : c.Tan u) :
    c.lapV u = c.grad (c.div u) - c.star (c.grad (c.div (c.star u))) -
      (2 : K) • (c.div u • c.n) := by
  have e := congrArg c.delta (c.curl h)
  rw [map_sub, delta_cov c h, delta_covT c h, delta_mul, delta_J, smul_zero, zero_add,
    c.JT, neg_mulVec, ← star_eq] at e
  rw [two_smul]
  exact (eq_sub_of_add_eq (sub_eq_iff_eq_add.mp e)).trans (by abel)

theorem lapV_curl (f) : c.lapV (c.star (c.grad f)) = c.star (c.grad (c.lap f)) := by
  rw [lapV_eq c (c.star_tan _), div_curl, map_zero, zero_smul, smul_zero, sub_zero,
    star_star c (c.grad_tan f), map_neg, map_neg, map_neg, sub_neg_eq_add, zero_add]
  rfl

theorem div_mv {M} (hm : c.STF M) (u) :
    c.div (M *ᵥ u) = u ⬝ᵥ c.delta M + (M * c.cov u).trace := by
  have e : M *ᵥ u = ∑ j, u j • M.col j := by
    funext i
    rw [Finset.sum_apply]
    exact dotProduct_comm (M i) u
  rw [e, map_sum, cov, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hm.left]
  simp only [div_mul, Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [dotProduct_comm, show M.col j = M j from congrArg (· j) hm.symm]
  rfl

theorem delta_tan {M} (hm : c.STF M) : c.Tan (c.delta M) := by
  have e := c.div_mv hm c.n
  rw [hm.kill, map_zero, cov, jac_n, c.QQ, hm.right, hm.tr, add_zero] at e
  exact e.symm

theorem divM_eq {M} (hm : c.STF M) : c.divM M = c.delta M := (c.delta_tan hm).proj

theorem delta_rotated {M} (hm : c.STF M) : c.delta (c.J * M) = c.star (c.delta M) := by
  have e {u} (hu : c.Tan u) : u ⬝ᵥ c.delta (c.J * M) = u ⬝ᵥ c.star (c.delta M) := by
    rw [star_eq, dot_mv, c.JT, neg_mulVec, neg_dotProduct, ← star_eq]
    rw [eq_sub_of_add_eq (c.div_mv hm.rotated u).symm,
      eq_sub_of_add_eq (c.div_mv hm (c.star u)).symm, cov_star c hu]
    have r : (c.J * M) *ᵥ u = -(M *ᵥ c.star u) := by
      rw [hm.quarter, c.JT, Matrix.mul_neg, neg_mulVec, ← mulVec_mulVec, star_eq]
    rw [r, map_neg, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc M _ c.Jᵀ, c.JT,
      Matrix.mul_neg, trace_neg]
    abel
  rw [← (c.delta_tan hm.rotated).proj, ← (c.star_tan _).proj]
  exact funext fun i => e (c.grad_n i ▸ c.grad_tan _)

/-- Divergence of trace-free strain. -/
theorem div_stretch {u} (h : c.Tan u) :
    c.divM (c.stretch u) =
      u + half • (c.grad (c.div u) - c.star (c.grad (c.div (c.star u)))) := by
  have e : c.stretch u = half • (c.cov u + (c.cov u)ᵀ - (c.cov u).trace • c.Q) :=
    c.tf_eq (c.jac u) (by rw [jac_left, cov])
  rw [divM_eq c (c.stretch_stf u), e, cov_trace, map_smul, map_sub, map_add, delta_mul,
    delta_Q, c.QT, (c.grad_tan _).proj, delta_cov c h, delta_covT c h, lapV_eq c h,
    smul_neg, smul_add (c.div u)]
  generalize c.div u • c.n = w
  module

/-! Display-time commutations -/

theorem BT : c.Bᵀ = -c.B := by
  obtain ⟨_,h⟩ := c.skew
  rw [h, hatT]

theorem dotV_eq (u) : c.dotV u = vD c.T u + c.B *ᵥ u := rfl

theorem dotM_eq (M) : c.dotM M = mD c.T M + (c.B * M - M * c.B) := rfl

theorem dot_grad (f) : c.dotV (c.grad f) = c.grad (c.dot f) := funext fun i => (c.DT f i).symm

theorem dot_pair (u v) :
    c.dot (u ⬝ᵥ v) = c.dotV u ⬝ᵥ v + u ⬝ᵥ c.dotV v := by
  change c.T _ = _
  rw [der_dot, dotV_eq, dotV_eq, add_dotProduct, dotProduct_add, dot_mv, c.BT,
    neg_mulVec, neg_dotProduct]
  abel

theorem dotV_tan {u} (h : c.Tan u) : c.Tan (c.dotV u) := by
  have e := c.dot_pair c.n u
  rw [h, dotV_eq, c.Tn, zero_dotProduct, zero_add, map_zero] at e
  exact e.symm

theorem dot_mv' (M) (u) :
    c.dotV (M *ᵥ u) = c.dotM M *ᵥ u + M *ᵥ c.dotV u := by
  rw [dotV_eq, dotV_eq, dotM_eq, vD_mv, add_mulVec, sub_mulVec, mulVec_add,
    mulVec_mulVec, mulVec_mulVec]
  abel

theorem dot_trace (M) : c.dot M.trace = (c.dotM M).trace := by
  rw [dotM_eq, trace_add, trace_sub, trace_mul_comm, sub_self, add_zero, trace, map_sum]; rfl

theorem dotM_stf {M} (h : c.STF M) : c.STF (c.dotM M) := by
  have s : (c.dotM M)ᵀ = c.dotM M := by
    rw [dotM_eq, transpose_add, transpose_sub, transpose_mul, transpose_mul,
      c.BT, h.symm, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]
    rw [show (mD c.T M)ᵀ = mD c.T Mᵀ from rfl, h.symm]
  have t := c.dot_mv' M c.n
  rw [h.kill, map_zero, dotV_eq, c.Tn, mulVec_zero, add_zero] at t
  exact ⟨⟨c.Q_mul (by rw [s, ← t]), c.mul_Q t.symm⟩, s, by rw [← dot_trace, h.tr, map_zero]⟩

theorem dot_jac (u) : c.dotM (c.jac u) = c.jac (c.dotV u) := by
  refine Matrix.ext fun i j => ?_
  rw [dotV_eq, jac_row, map_add, vD_mv, c.DB, zero_mulVec, zero_add, Pi.add_apply]
  change _ = c.D i (c.T (u j)) + _
  rw [c.DT]
  change _ = (mD c.T (c.jac u)) i j + (c.B * c.jac u) i j +
    (c.B *ᵥ (c.jac u i)) j
  rw [dotM_eq, ← vecMul_transpose, c.BT, vecMul_neg, Pi.neg_apply,
    Matrix.add_apply, Matrix.sub_apply, add_assoc, sub_eq_add_neg]
  rfl

theorem dot_div (u) : c.dot (c.div u) = c.div (c.dotV u) := by
  change c.dot (c.jac _).trace = _
  rw [dot_trace, dot_jac]; rfl

theorem dot_lap (f) : c.dot (c.lap f) = c.lap (c.dot f) := by rw [lap_eq, dot_div, dot_grad, lap_eq]

theorem dot_delta {M} (h : c.STF M) : c.dotV (c.delta M) = c.delta (c.dotM M) := by
  funext j
  have e : (c.dotM M).col j = c.dotV (M.col j) + M *ᵥ (c.B j) := by
    have m : c.dotM M = mD c.T M + c.B * M + M * c.Bᵀ := by
      rw [dotM_eq, c.BT, Matrix.mul_neg, add_assoc, sub_eq_add_neg]
    rw [m]; rfl
  have b : c.jac (c.B j) = 0 :=
    Matrix.ext fun i k => congrArg (fun N => N j k) (c.DB i)
  rw [delta_eq, e, map_add, ← dot_div, div_mv c h, cov, b,
    Matrix.zero_mul, Matrix.mul_zero, trace_zero, add_zero]
  rfl

theorem dot_divM {M} (h : c.STF M) : c.dotV (c.divM M) = c.divM (c.dotM M) := by
  rw [divM_eq c h, divM_eq c (c.dotM_stf h), dot_delta c h]

theorem dot_J : c.dotM c.J = 0 := by
  rw [dotM_eq, Pole.J, mD_hat]
  obtain ⟨w,hw⟩ := c.skew
  apply ext_of_mulVec_single
  intro i
  rw [eq_neg_of_add_eq_zero_left c.Tn, hw, hat_pair, hat_pair, dotProduct_comm c.n,
    sub_sub_sub_cancel_right, add_mulVec, sub_mulVec, dy_app, dy_app, zero_mulVec,
    ← hat_swap, hat_cross, hat_cross, cross_cross_eq_smul_sub_smul]
  abel

theorem dot_star (u) : c.dotV (c.star u) = c.star (c.dotV u) := by
  rw [star_eq, dot_mv', dot_J, zero_mulVec, zero_add, star_eq]

/-! The exact TT constructions of `Wall`, in the abstract algebra. -/

structure TT (t : Facet A) : Prop where
  tan : c.Tan t.2.1
  stf : c.STF t.2.2
  energy : c.dot t.1 = c.div t.2.1
  momentum : c.dotV t.2.1 = c.divM t.2.2 + half • c.grad t.1

theorem TT.add {c : Cyl A} {t s} (h : c.TT t) (g : c.TT s) : c.TT (t+s) := by
  constructor
  · rw [Pole.Tan, Prod.snd_add, Prod.fst_add, dotProduct_add, h.tan, g.tan, add_zero]
  · rw [Pole.stf_iff, Prod.snd_add, Prod.snd_add, map_add, h.stf.tf_fix, g.stf.tf_fix]
  · simp [h.energy, g.energy]
  · simp [h.momentum, g.momentum, smul_add]; abel

structure Anchor (e : A) (j : Vec A) : Prop where
  grad_e : c.grad e = 0
  dot_e : c.dot e = 0
  jac_j : c.jac j = 0
  dot_j : c.dotV j = 0

def central (e : A) (j : Vec A) : Facet A := (e, c.star j, 0)

section
variable {c} {e : A} {j : Vec A}

theorem Anchor.grad_moment (h : c.Anchor e j) :
    c.grad (c.n ⬝ᵥ j) = c.Q *ᵥ j := by
  funext i
  change c.D i _ = _
  rw [der_dot, ← jac_row, ← jac_row, jac_n, h.jac_j]
  rw [show (0 : Mat A) i = 0 from rfl, dotProduct_zero, add_zero]
  rfl

theorem Anchor.lap_moment (h : c.Anchor e j) :
    c.lap (c.n ⬝ᵥ j) = -(2 * (c.n ⬝ᵥ j)) := by
  have dz : c.div j = 0 := by change (c.jac _).trace = _; rw [h.jac_j, trace_zero]
  rw [lap_eq, h.grad_moment, c.Q_proj, map_sub, dz, div_mul, div_n,
    dotProduct_comm _ c.n, c.grad_tan _, add_zero, zero_sub, mul_comm]

theorem Anchor.curl_moment (h : c.Anchor e j) : c.star (c.grad (c.n ⬝ᵥ j)) = c.star j := by
  rw [h.grad_moment, star_eq, mulVec_mulVec, c.JQ, star_eq]

theorem Anchor.magnetic (h : c.Anchor e j) :
    c.div (c.star (c.central e j).2.1) = 2 * (c.n ⬝ᵥ j) := by
  change c.div (c.star (c.star j)) = _
  rw [← h.curl_moment, star_star c (c.grad_tan _), map_neg, ← lap_eq, h.lap_moment, neg_neg]

theorem Anchor.tt (h : c.Anchor e j) : c.TT (c.central e j) := by
  unfold central
  constructor <;> dsimp
  · exact c.star_tan _
  · rw [Pole.stf_iff, map_zero]
  · rw [h.dot_e, ← h.curl_moment, div_curl]
  · rw [dot_star, h.dot_j, h.grad_e, map_zero, map_zero, smul_zero, add_zero]

end

/-- `lapTwo` in Wall. -/
def helm (f : A) := - c.lap f - (2 : K) • f

def soft (a b : A) : Facet A :=
  let p := (2 : K) • c.dot (c.dot a) + - c.lap a
  let q := (-2 : K) • c.dot b
  (- c.lap (c.helm a),
    c.grad (- c.helm (c.dot a)) + c.star (c.grad (c.helm b)),
    c.stretch (c.grad p + c.star (c.grad q)))

theorem soft_magnetic (a b) :
    c.div (c.star (c.soft a b).2.1) = - c.lap (c.helm b) := by
  dsimp only [soft]
  rw [map_add, map_add, div_curl, zero_add, star_star c (c.grad_tan _), map_neg, lap_eq]

theorem soft_tt (a b) : c.TT (c.soft a b) := by
  constructor <;> dsimp only [soft]
  · rw [Pole.Tan, dotProduct_add, c.grad_tan _, c.star_tan _, add_zero]
  · exact c.stretch_stf _
  · rw [map_add, div_curl, add_zero, ← lap_eq, map_neg, map_neg, dot_lap,
      helm, map_sub, map_neg, map_smul, dot_lap, helm]
  · rw [map_add, dot_grad, dot_star, dot_grad, map_add, map_add,
      div_stretch c (c.grad_tan _), div_stretch c (c.star_tan _),
      div_curl, div_curl, star_star c (c.grad_tan _), map_neg c.div, ← lap_eq, ← lap_eq]
    simp only [helm, map_neg, map_zero, map_add, map_sub, map_smul, dot_lap]
    module

def hard (m : Mat A) : Facet A :=
  let P := c.tf m
  let j := c.div (c.divM P)
  let Y := c.dotM (c.dotM P) - c.stretch (c.divM P) + P
  (c.dot j, c.divM Y + half • c.grad j, c.dotM Y)

theorem hard_tt (m) : c.TT (c.hard m) := by
  let P := c.tf m
  have h : c.STF P := c.stf_tf m
  let j := c.div (c.divM P)
  let Y := c.dotM (c.dotM P) - c.stretch (c.divM P) + P
  have hy : c.STF Y := by
    rw [Pole.stf_iff]
    unfold Y
    rw [map_add, map_sub, (c.dotM_stf (c.dotM_stf h)).tf_fix, (c.stretch_stf _).tf_fix, h.tf_fix]
  change c.TT (c.dot j, c.divM Y + half • c.grad j, c.dotM Y)
  constructor <;> dsimp only
  · rw [Pole.Tan, dotProduct_add, dotProduct_smul, c.grad_tan _, c.divM_tan _, smul_zero,
      add_zero]
  · exact c.dotM_stf hy
  · unfold j Y
    rw [dot_div, dot_div, dot_divM c h, dot_divM c (c.dotM_stf h)]
    simp only [map_add, map_smul, map_sub, div_stretch c (c.divM_tan P), div_curl]
    module
  · rw [map_add, map_smul, dot_divM c hy, dot_grad]

theorem hard_zero : c.hard 0 = 0 := by
  simp only [hard, map_zero, smul_zero, sub_zero, add_zero]
  rfl

end Cyl

/-! ## Packing in body coordinates and the symbol correspondence -/

open Drums (FrameTheory)
open Wall AxK

def insertCov (t : KV 4) (L : KMat 3 4) (a : K) (v : Vec K) : KV 4 :=
  a • t + Lᵀ *ᵥ v

def insertTensor (t : KV 4) (L : KMat 3 4) (a : K) (v : Vec K) (H : Mat K) : Sq 4 K :=
  a • dy t t + dy t (Lᵀ *ᵥ v) + dy (Lᵀ *ᵥ v) t + Lᵀ * H * L

theorem insert_apply (t L a v H y) :
    insertTensor t L a v H *ᵥ y =
      insertCov t L (a * (t ⬝ᵥ y) + v ⬝ᵥ (L *ᵥ y)) ((t ⬝ᵥ y) • v + H *ᵥ (L *ᵥ y)) := by
  simp only [insertTensor, add_mulVec, smul_mulVec, dy_app, insertCov, mulVec_add,
    mulVec_smul, mulVec_mulVec, dot_mv, Matrix.mul_assoc, add_smul, mul_smul, add_assoc]

theorem insert_transpose (t L a v H) :
    (insertTensor t L a v H)ᵀ = insertTensor t L a v Hᵀ := by
  simp only [insertTensor, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
    transpose_vecMulVec, Matrix.mul_assoc]
  abel

theorem tf_formula (x : KV 4) (m) :
    Wall.tf x m =
      let B := roundQ x * m * roundQ x
      (2 : K)⁻¹ • (B + Bᵀ - B.trace • roundQ x) := by
  let B := roundQ x * m * roundQ x
  have h : (evenM B).trace = B.trace := by
    simp only [evenM, trace_smul, trace_add, trace_transpose, smul_eq_mul]
    ring
  dsimp only [Wall.tf]
  rw [h, evenM]
  module

variable [FrameTheory] {x : KV 4}

def pole (hx : x ∈ Around) : Pole K := ⟨sdir x, sdir_unit hx⟩

theorem wall_tf (hx : x ∈ Around) (m) : tf x m = (pole hx).tf m := tf_formula x m

def energy (d : Drum K) (x : KV 4) (σ : Sq 4 K) : K :=
  tick d x ⬝ᵥ (σ *ᵥ tick d x)

def mixed (d : Drum K) (x : KV 4) (σ : Sq 4 K) : Vec K :=
  Drum.angularBasis x *ᵥ (σ *ᵥ tick d x)

def angular (x : KV 4) (σ : Sq 4 K) : Mat K :=
  Drum.angularBasis x * σ * (Drum.angularBasis x)ᵀ

structure Seat (d : Drum K) (x : KV 4) : Prop extends d.EmptyFrame x where
  wall : z x = 0

namespace Seat
variable {d : Drum K}

theorem of_wall (hd : d.Framed) (hx : z x = 0) : Seat d x :=
  ⟨(FrameTheory.wall hx hd.ne).frame,hx⟩

variable (s : Seat d x)
include s

omit [FrameTheory] in
theorem around : x ∈ Around := around_of_wall s.wall

local notation "b" => tick d x
local notation "T" => Drum.angularBasis x
local notation "t" => d.dtime
local notation "L" => d.dangle x
local notation "P" => pole s.around
local notation "pack" => insertTensor t L
local notation "cov" => insertCov t L

section
omit [FrameTheory]

theorem rad : srad x = K.pi / 2 := (sub_eq_zero.mp s.wall).symm

theorem inv : (d.blank x)⁻¹ = dy (dr x) (dr x) - dy b b + Tᵀ * T := by
  rw [s.blank_inv, s.rad, K.sin_pi_div_two, inv_one, one_pow, one_smul]

theorem basis_time : T *ᵥ t = 0 := funext fun i =>
  (dotProduct_comm (tangent x i) t).trans (s.time_tangent i)

theorem basis_angle : T * Lᵀ = roundQ x :=
  Matrix.ext fun i j => (dotProduct_comm (T i) (L j)).trans (congrFun (s.angle_tangent i) j)

theorem cov_tick (a v) : b ⬝ᵥ cov a v = a := by
  rw [insertCov, dotProduct_add, dotProduct_smul, dotProduct_comm _ t, s.time_tick,
    smul_eq_mul, mul_one, dot_mv, transpose_transpose, s.angle_tick, zero_dotProduct, add_zero]

theorem cov_angular (a v) : T *ᵥ cov a v = roundQ x *ᵥ v := by
  rw [insertCov, mulVec_add, mulVec_smul, s.basis_time, smul_zero, zero_add, mulVec_mulVec,
    s.basis_angle]

theorem pack_dr (a v H) : pack a v H *ᵥ dr x = 0 := by
  simp [insert_apply, s.time_dr, s.angle_dr, insertCov]

theorem pack_tick (a v H) : pack a v H *ᵥ b = cov a v := by
  simp [insert_apply, s.time_tick, s.angle_tick]

theorem pack_tangent (a v H i) :
    pack a v H *ᵥ tangent x i =
      cov (v ⬝ᵥ (roundQ x i)) (H *ᵥ roundQ x i) := by
  simp [insert_apply, s.time_tangent, s.angle_tangent]

variable {σ : Sq 4 K}

theorem trace (hr : σ *ᵥ dr x = 0) :
    ((d.blank x)⁻¹ * σ).trace = -energy d x σ + (angular x σ).trace := by
  rw [s.inv, trace_mul_comm, Matrix.mul_add, Matrix.mul_sub, mul_vecMulVec, mul_vecMulVec, hr,
    trace_add, trace_sub, trace_vecMulVec, trace_vecMulVec, zero_dotProduct, zero_sub,
    dotProduct_comm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rfl

theorem unpack (hs : σᵀ = σ) (hr : σ *ᵥ dr x = 0) :
    σ = pack (energy d x σ) (mixed d x σ) (angular x σ) := by
  have e : σ = dy (σ *ᵥ b) t + σ * (Tᵀ * L) := calc
    _ = σ * (dy b t + dy (dr x) (dr x) + Tᵀ * L) := by rw [s.split, Matrix.mul_one]
    _ = _ := by simp [Matrix.mul_add, mul_vecMulVec, hr]
  have e' := congrArg transpose e
  rw [hs, transpose_add, transpose_vecMulVec, transpose_mul, transpose_mul, transpose_transpose,
    hs] at e'
  calc
    _ = dy ((dy t (σ *ᵥ b) + Lᵀ * T * σ) *ᵥ b) t +
      (dy t (σ *ᵥ b) + Lᵀ * T * σ) * (Tᵀ * L) := by rw [← e']; exact e
    _ = _ := by
      rw [add_mulVec, dy_app, dotProduct_comm, Matrix.add_mul, dy_mul, transpose_mul,
        transpose_transpose, add_vecMulVec, smul_vecMulVec, insertTensor, angular, mixed, energy]
      simp only [Matrix.mul_assoc, mulVec_mulVec]
      abel

theorem pack_energy (a v H) : energy d x (pack a v H) = a := by
  rw [energy, s.pack_tick, s.cov_tick]

end

variable {σ : Sq 4 K}

theorem pack_angular {H} (h : (P).Plane H) (a v) : angular x (pack a v H) = H := by
  have r : L * Tᵀ = (P).Q := by
    rw [← (P).QT, show (P).Q = _ from s.basis_angle.symm, transpose_mul, transpose_transpose]
  rw [angular, insertTensor]
  simp [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, dy_mul, s.basis_time,
    Matrix.mul_assoc, r, h.right]
  rw [← Matrix.mul_assoc, s.basis_angle]
  exact h.left

theorem packed_trace {H} (h : (P).Plane H) (a v) :
    ((d.blank x)⁻¹ * pack a v H).trace = -a + H.trace := by
  rw [s.trace (s.pack_dr _ _ _), s.pack_energy, s.pack_angular h]

theorem freq_tan (ξ) : (P).Tan (freq x ξ) := by
  change AxK.sdir x ⬝ᵥ (T *ᵥ ξ) = _
  rw [dot_mv, s.tangent_sdir, zero_dotProduct]

theorem mixed_tan (σ) : (P).Tan (mixed d x σ) := s.freq_tan _

theorem angular_plane (σ) : (P).Plane (angular x σ) :=
  ⟨(P).Q_mul (by simp [angular, ← mulVec_mulVec, pole, s.tangent_sdir]),
   (P).mul_Q (by simp [angular, ← mulVec_mulVec, pole, s.tangent_sdir])⟩

theorem raised (ξ) :
    t ⬝ᵥ ((d.blank x)⁻¹ *ᵥ ξ) = - tau d x ξ ∧
    L *ᵥ ((d.blank x)⁻¹ *ᵥ ξ) = freq x ξ := by
  rw [s.inv, add_mulVec, sub_mulVec, dy_app, dy_app, ← mulVec_mulVec]
  constructor
  · simp [s.time_dr, s.time_tick, tau]
    rw [dot_mv, transpose_mul, transpose_transpose, ← mulVec_mulVec, s.basis_time, mulVec_zero,
      zero_dotProduct]
  · have e := congrArg transpose (show T * Lᵀ = (P).Q from s.basis_angle)
    rw [transpose_mul, transpose_transpose, (P).QT] at e
    rw [mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, s.angle_dr, s.angle_tick, smul_zero,
      smul_zero, sub_self, zero_add, mulVec_mulVec, e]
    exact (s.freq_tan ξ).proj

theorem symbol_polar (ξ M) : Polarization d x ξ (symbol d x ξ M) := by
  let W := Wall.tf x M
  let w := freq x ξ
  let j := w ⬝ᵥ (W *ᵥ w)
  let k := tau d x ξ
  let p := pitch d x ξ
  let a := k * j
  let v := p • (W *ᵥ w) + (j / 2) • w
  let H := (k*p) • W + (a/2) • (P).Q
  have h : (P).STF W := by
    unfold W; rw [wall_tf s.around]; exact (P).stf_tf _
  have g : (P).Plane H := by
    constructor
    · unfold H; rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h.left, (P).QQ]
    · unfold H; rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h.right, (P).QQ]
  change Polarization d x ξ (pack a v H)
  refine ⟨?_, s.pack_dr _ _ _, ?_, ?_⟩
  · rw [Matrix.IsSymm, insert_transpose]
    unfold H; rw [transpose_add, transpose_smul, transpose_smul, h.symm, (P).QT]
  · rw [s.packed_trace g]
    unfold H
    rw [trace_add, trace_smul, trace_smul, h.tr, (P).trQ, smul_zero, zero_add, smul_eq_mul]
    ring
  · have e : a * (-k) + v ⬝ᵥ w = 0 := by
      unfold v
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm _ w, smul_eq_mul,
        smul_eq_mul]
      change k*j * -k + ((k^2 - (w ⬝ᵥ w)/2) * j + _) = _
      ring
    have f : (-k) • v + H *ᵥ w = 0 := by
      unfold H
      rw [add_mulVec, smul_mulVec, smul_mulVec, (s.freq_tan _).proj]
      unfold v a; module
    rw [insert_apply, (s.raised ξ).1, (s.raised ξ).2, e, f, insertCov, zero_smul, mulVec_zero, zero_add]

theorem symbol_onto {ξ} (hp : Polarization d x ξ σ)
    (ht : tau d x ξ ≠ 0) (hn : pitch d x ξ ≠ 0) :
    symbol d x ξ (polarSource d x ξ σ) = σ := by
  let w := freq x ξ
  let k := tau d x ξ
  let p := pitch d x ξ
  let a := energy d x σ
  let v := mixed d x σ
  let H := angular x σ
  let W := Wall.tf x (polarSource d x ξ σ)
  have r : σ = pack a v H := s.unpack hp.symm hp.tangent
  have hs : Hᵀ = H := by unfold H angular; simp [hp.symm.eq, Matrix.mul_assoc]
  have g : (P).Plane H := s.angular_plane _
  have tr : H.trace = a := by
    have e := hp.trace
    rw [s.trace hp.tangent, neg_add_eq_zero] at e
    exact e.symm
  have e : (k*p) • W = H - (a/2) • (P).Q := by
    change (k*p) • Wall.tf _ ((k*p)⁻¹ • H) = _
    rw [wall_tf s.around, map_smul, smul_inv_smul₀ (mul_ne_zero ht hn), g.tf_eq,
      hs, tr]
    module
  have eqn : cov (a * (-k) + v ⬝ᵥ w) ((-k) • v + H *ᵥ w) = 0 := by
    have h := hp.div
    rw [r, insert_apply, (s.raised ξ).1, (s.raised ξ).2] at h; exact h
  have first : v ⬝ᵥ w = a*k := by
    have h := congrArg (b ⬝ᵥ ·) eqn
    rw [s.cov_tick, dotProduct_zero, mul_neg, neg_add_eq_zero] at h
    exact h.symm
  have second : H *ᵥ w = k • v := by
    have h := congrArg (T *ᵥ ·) eqn
    rw [s.cov_angular, mulVec_zero] at h
    change (P).Q *ᵥ _ = 0 at h
    rw [mulVec_add, mulVec_smul, (s.mixed_tan _).proj, (g.tan _).proj, neg_smul, neg_add_eq_zero] at h
    exact h.symm
  have h : (k*p) • (W *ᵥ w) = k • v - (a/2) • w := by
    rw [← smul_mulVec, e, sub_mulVec, second, smul_mulVec, (s.freq_tan ξ).proj]
  let j := w ⬝ᵥ (W *ᵥ w)
  have aeq : k*j = a := by
    apply mul_right_cancel₀ (show p ≠ 0 from hn)
    have h' := congrArg (w ⬝ᵥ ·) h
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul] at h'
    rw [dotProduct_comm w v, first, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h'
    rw [mul_right_comm, show k*p*j = _ from h']
    change _ = a * (k^2 - (w ⬝ᵥ w) / 2)
    ring
  have veq : p • (W *ᵥ w) + (j/2) • w = v := by
    apply smul_right_injective _ (show k ≠ 0 from ht)
    dsimp only
    rw [smul_add, smul_smul, h, smul_smul, ← mul_div_assoc, aeq, sub_add_cancel]
  change pack (k*j) (p • (W *ᵥ w) + (j/2) • w)
    ((k*p) • W + ((k*j)/2) • (P).Q) = _
  rw [aeq, veq, e, sub_add_cancel]
  exact r.symm

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk
