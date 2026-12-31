module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pauli vectors, rotations, characters and Lie generators

Building blocks for harmonic and spin-2 analysis on S³ in ADS chapter Q.

* `Spin.rot3`: complexified rotation by a unit quaternion.
* `Spin.turn`: the rotation on rank two tensors (rotate both indices).
* Covariance: Pauli matrices, polarizations; the `toSTF` polarization
  basis intertwines the spin-2 representation with `turn` restricted
  to symmetric traceless tensors.
* Decomposition of two-tensors via trace part, vector part, STF part;
  these intertwine `turn` with spin 0, 1, 2 respectively and together
  separate all two-tensors. (As usual `S3.spin n` has spin n/2.)
* Geometry of the Hopf map `S3.hopf`: the orbit of the first axis
  under rotations. Transitivity and conjugacy.
* Weights for `S3.axial t`, rotation around that axis by angle 2t.
* `S3.character`, Chebyshev recursion and sine formula.
* Multiplicity one for the top tensor product component, by coherent spanning.

## Ladder algebra and differentiation of spin

Lie generators in the occupation basis (`Spin.gen`, `Spin.axis`).
Conventions in `Empty.Spin`.

* Casimir by ladder calculation.
* We check the formulas for the derived representation by differentiating
  coherent vectors; matrix differentiation follows by spanning.
* Covariance of generators.
* Path derivative on unit quaternions.
* Norm bounds by diagonalization in the axial basis.

All for spin n/2, i.e., the n-th symmetric power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped RealArith

open Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace Spin

/-- Complexified rotation. -/
def rot3 (q : S3) : CM 3 := (S3.rotate q).map Complex.ofReal

/-- Rotation of a two-tensor. -/
def turn (q : S3) (A : CM 3) : CM 3 :=
  rot3 q * A * (rot3 q)ᵀ

variable (p q : S3) (A B : CM 3)

theorem rot3_one : rot3 1 = 1 := by
  rw [rot3, S3.rotate_one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

theorem rot3_mul : rot3 (p * q) = rot3 p * rot3 q := by
  rw [rot3, S3.rotate_mul]
  exact Matrix.map_mul (f := Complex.ofRealHom)

theorem rot3_inv : rot3 q⁻¹ = (rot3 q)ᵀ := by
  rw [rot3, S3.rotate_inv]; rfl

theorem rot3_orthogonal : (rot3 q)ᵀ * rot3 q = 1 := by
  rw [← rot3_inv, ← rot3_mul, inv_mul_cancel, rot3_one]

theorem rot3_orthogonal' : rot3 q * (rot3 q)ᵀ = 1 := by
  rw [← rot3_inv, ← rot3_mul, mul_inv_cancel, rot3_one]

theorem rot3_conj : (rot3 q).map (conj : ℂ → ℂ) = rot3 q :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

theorem rot3_conjTranspose : (rot3 q)ᴴ = (rot3 q)ᵀ :=
  congrArg transpose (rot3_conj q)

theorem rot3_mulVec_cast (v : V 3) :
    rot3 q *ᵥ (fun i => (v i : ℂ)) =
      fun i => (((S3.rotate q *ᵥ v) i : ℝ) : ℂ) :=
  funext fun i => (Complex.ofRealHom.map_mulVec _ _ i).symm

theorem turn_zero : turn q 0 = 0 := by
  rw [turn, Matrix.mul_zero, Matrix.zero_mul]

theorem turn_add : turn q (A + B) = turn q A + turn q B := by
  rw [turn, Matrix.mul_add, Matrix.add_mul]; rfl

theorem turn_smul (z : ℂ) : turn q (z • A) = z • turn q A := by
  rw [turn, Matrix.mul_smul, Matrix.smul_mul]; rfl

def turnL (q : S3) : CM 3 →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := turn q
    map_add' := turn_add q
    map_smul' := fun z A => turn_smul q A z
  }

theorem turnL_apply : turnL q A = turn q A := rfl

theorem turn_one : turn 1 A = A := by
  rw [turn, rot3_one, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem turn_mul : turn (p * q) A = turn p (turn q A) := by
  unfold turn
  rw [rot3_mul, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem turn_inv_turn : turn q⁻¹ (turn q A) = A := by
  rw [← turn_mul, inv_mul_cancel, turn_one]

theorem turn_turn_inv : turn q (turn q⁻¹ A) = A := by
  rw [← turn_mul, mul_inv_cancel, turn_one]

theorem turn_injective : Function.Injective (turn q) := by
  exact Function.LeftInverse.injective (turn_inv_turn q)

theorem turn_conj :
    turn q (A.map (conj : ℂ → ℂ)) = (turn q A).map (conj : ℂ → ℂ) := by
  unfold turn
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, rot3_conj]

theorem transpose_turn :
    (turn q A)ᵀ = turn q Aᵀ := by
  rw [turn, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]; rfl

theorem conjTranspose_turn :
    (turn q A)ᴴ = turn q Aᴴ := by
  change ((turn q A).map (conj : ℂ → ℂ))ᵀ = _
  rw [← turn_conj, transpose_turn]; rfl

theorem trace_turn : (turn q A).trace = A.trace := by
  rw [turn, trace_mul_cycle, rot3_orthogonal, Matrix.one_mul]

theorem turn_mul_mat :
    turn q (A * B) = turn q A * turn q B := by
  unfold turn
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (rot3 q)ᵀ, rot3_orthogonal, Matrix.mul_one]

theorem trace_turn_turn :
    ((turn q A)ᴴ * turn q B).trace = (Aᴴ * B).trace := by
  rw [conjTranspose_turn, ← turn_mul_mat, trace_turn]

theorem turn_vecMulVec (x y : CV 3) :
    turn q (vecMulVec x y) = vecMulVec (rot3 q *ᵥ x) (rot3 q *ᵥ y) := by
  rw [turn, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem isSTF_turn_iff : IsSTF (turn q A) ↔ IsSTF A := by
  unfold IsSTF
  rw [transpose_turn, trace_turn, (turn_injective q).eq_iff]

/-! ## Spin covariance -/

theorem qmat_unitary : (qmat q.1)ᴴ * qmat q.1 = 1 := by
  rw [← S3.spin_one_degree, S3.spin_unitary]

theorem qmat_unitary' : qmat q.1 * (qmat q.1)ᴴ = 1 := by
  rw [← S3.spin_one_degree, S3.spin_unitary']

theorem qmat_inv : qmat q⁻¹.1 = (qmat q.1)ᴴ := qmat_conjQ _

theorem psigma_rotate (v : V 3) :
    psigma (S3.rotate q *ᵥ v) = qmat q.1 * psigma v * (qmat q.1)ᴴ := by
  have := congrArg qmat (S3.adj_pure q v).symm
  rw [qmat_axis, S3.adj, qmat_mulQ, qmat_mulQ, qmat_inv, qmat_axis,
    Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) this

theorem slash_rotate (x : V 4) :
    slash (vecT (x 0) (S3.rotate q *ᵥ space x)) =
      qmat q.1 * slash x * (qmat q.1)ᴴ := by
  rw [slash, vecT_zero, space_vecT, psigma_rotate, slash,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, qmat_unitary']

theorem dual_rotate (x : V 4) :
    dual (vecT (x 0) (S3.rotate q *ᵥ space x)) =
      qmat q.1 * dual x * (qmat q.1)ᴴ := by
  rw [dual, vecT_zero, space_vecT, psigma_rotate, dual,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, qmat_unitary']

theorem nullVec_qmat (z : CV 2) :
    nullVec (qmat q.1 *ᵥ z) =
      vecT (nullVec z 0) (S3.rotate q *ᵥ space (nullVec z)) := by
  apply slash_injective
  rw [slash_rotate, slash_nullVec, slash_nullVec, mul_vecMulVec,
    vecMulVec_mul, star_mulVec]

theorem qmat_eps : (qmat q.1)ᵀ * eps * qmat q.1 = eps := by
  have h : eps * qmat q.1 = ((qmat q.1)ᴴ)ᵀ * eps := by
    change _ = (qmat q.1).map (conj : ℂ → ℂ) * eps
    rw [conj_qmat, Matrix.mul_assoc _ epsᵀ, transpose_mul_eps, Matrix.mul_one]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    ← transpose_mul, qmat_unitary, transpose_one, Matrix.one_mul]

private theorem qmat_eps_vec (z w : CV 2) :
    (qmat q.1 *ᵥ z) ⬝ᵥ eps *ᵥ (qmat q.1 *ᵥ w) = z ⬝ᵥ eps *ᵥ w := by
  rw [← vecMul_transpose _ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    qmat_eps]

theorem spinOne_qmat (z : CV 2) :
    spinOne (qmat q.1 *ᵥ z) = rot3 q *ᵥ spinOne z := by
  funext i
  let v := S3.rotate q⁻¹ *ᵥ Pi.single i 1
  have vr : v = S3.rotate q i := by
    unfold v
    rw [S3.rotate_inv, mulVec_single_one]
    rfl
  have h : pauli i * qmat q.1 = qmat q.1 * psigma v := by
    rw [psigma_rotate, psigma_single, qmat_inv, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, qmat_unitary', Matrix.one_mul]
  rw [spinOne, ← mulVec_mulVec, mulVec_mulVec z, h, ← mulVec_mulVec,
    qmat_eps_vec, ← dot_spinOne, vr]
  rfl

theorem pol_qmat (z : CV 2) : pol (qmat q.1 *ᵥ z) = turn q (pol z) := by
  have h (z : CV 2) : pol z = vecMulVec (spinOne z) (spinOne z) := rfl
  rw [h, h, spinOne_qmat, turn_vecMulVec]

/-- Spin-1 intertwiner. -/
theorem dipole_spin : dipole * S3.spin 2 q = rot3 q * dipole := by
  apply ext_spinVec (n := 2); intro z
  rw [← mulVec_mulVec, ← mulVec_mulVec, S3.spin_mulVec_spinVec,
    dipole_mulVec_spinVec, dipole_mulVec_spinVec, spinOne_qmat, mulVec_smul]

theorem dipole_adjoint_rot3 :
    dipoleᴴ * rot3 q = S3.spin 2 q * dipoleᴴ := by
  have h : dipoleᴴ * rot3 q * dipole = S3.spin 2 q := by
    rw [Matrix.mul_assoc, ← dipole_spin, ← Matrix.mul_assoc,
      dipole_unitary, Matrix.one_mul]
  rw [← h, Matrix.mul_assoc _ dipole, dipole_unitary', Matrix.mul_one]

theorem rot3_eq : rot3 q = dipole * S3.spin 2 q * dipoleᴴ := by
  rw [dipole_spin, Matrix.mul_assoc, dipole_unitary', Matrix.mul_one]

theorem rot3_neg : rot3 (-q) = rot3 q := by
  rw [rot3_eq, rot3_eq q, S3.spin_neg, neg_one_sq, one_smul]

theorem turn_neg_left : turn (-q) A = turn q A := by
  rw [turn, turn, rot3_neg]

/-- Polarization intertwines spin-2 with rotation of the two indices. -/
theorem toSTF_spin (x : CV 5) :
    toSTF (S3.spin 4 q *ᵥ x) = turn q (toSTF x) := by
  refine spinVec_induction (n := 4) x ?_ ?_ ?_
  · intro z
    rw [S3.spin_mulVec_spinVec, toSTF_spinVec, toSTF_spinVec, turn_smul, pol_qmat]
  · intro x y hx hy
    rw [mulVec_add, toSTF_add, toSTF_add, hx, hy, turn_add]
  · intro z x hx
    rw [mulVec_smul, toSTF_smul, toSTF_smul, hx, turn_smul]

theorem ofSTF_turn : ofSTF (turn q A) = S3.spin 4 q *ᵥ ofSTF A := by
  apply ext_star_dot_spinVec (n := 4)
  intro z
  rw [← trace_toSTF, ← trace_turn_turn q⁻¹,
    turn_inv_turn, ← toSTF_spin, trace_toSTF,
    star_mulVec, S3.spin_inv, conjTranspose_conjTranspose, ← dotProduct_mulVec]

/-! ## Spin decomposition of two-tensors -/

/-- Epsilon contraction. -/
def axialVector (A : CM 3) : CV 3 :=
  arr3 (A 1 2 - A 2 1) (A 2 0 - A 0 2) (A 0 1 - A 1 0)

theorem axialVector_add :
    axialVector (A + B) = axialVector A + axialVector B := by
  apply ext3 <;> simp [axialVector] <;> abel

theorem axialVector_smul (z : ℂ) :
    axialVector (z • A) = z • axialVector A := by
  apply ext3 <;> simp [axialVector, mul_sub]

theorem axialVector_vecMulVec (x y : CV 3) :
    axialVector (vecMulVec x y) = cross3 x y := rfl

theorem axialVector_zero_iff : axialVector A = 0 ↔ Aᵀ = A := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [axialVector, sub_eq_zero] at h0 h1 h2
    change (of.symm Aᵀ) = of.symm A
    apply ext3 <;> apply ext3 <;> first | rfl | assumption | symm; assumption
  · intro h
    have k (i j : Fin 3) : A i j - A j i = 0 :=
      sub_eq_zero.mpr <| congrArg (fun B : CM 3 => B j i) h
    exact ext3 (k _ _) (k _ _) (k _ _)

private def up (v : V 3) : CV 3 := fun i => v i

private theorem rot3_up (v : V 3) : rot3 q *ᵥ up v = up (S3.rotate q *ᵥ v) :=
  rot3_mulVec_cast q v

private theorem cross3_up (v w : V 3) :
    cross3 (up v) (up w) = up (cross3 v w) := by
  apply ext3 <;> simp [up, cross3]

private theorem single_up (i j : Fin 3) (z : ℂ) :
    single i j z =
      z • vecMulVec (up (Pi.single i 1)) (up (Pi.single j 1)) := by
  ext k l
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [vecMulVec, up, Pi.single_apply, hi, hj, Ne.symm]

theorem axialVector_turn :
    axialVector (turn q A) = rot3 q *ᵥ axialVector A := by
  induction A using Matrix.induction_on with
  | h_add A B hA hB =>
    rw [turn_add, axialVector_add, axialVector_add, mulVec_add, hA, hB]
  | h_std_basis i j z =>
    rw [single_up, turn_smul, axialVector_smul, axialVector_smul, mulVec_smul,
      turn_vecMulVec, axialVector_vecMulVec, axialVector_vecMulVec, cross3_up,
      rot3_up, rot3_up, rot3_up, cross3_up, S3.rotate_cross3]

theorem rot3_cross3 (x y : CV 3) :
    rot3 q *ᵥ cross3 x y = cross3 (rot3 q *ᵥ x) (rot3 q *ᵥ y) := by
  rw [← axialVector_vecMulVec, ← axialVector_turn, turn_vecMulVec]; rfl

/-- Extraction of trace part. -/
def tracePart : CM 3 →L[ℂ] CV 1 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A _ => A.trace
    map_add' := fun _ _ => funext fun _ => trace_add _ _
    map_smul' := fun _ _ => funext fun _ => trace_smul _ _
  }

/-- Extraction of vector part in spin basis. -/
def vectorPart : CM 3 →L[ℂ] CV 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => dipoleᴴ *ᵥ axialVector A
    map_add' := fun A B => by rw [axialVector_add, mulVec_add]
    map_smul' := fun z A => by rw [axialVector_smul, mulVec_smul]; rfl
  }

/-- Extraction of STF part in spin basis. -/
def ofSTFL : CM 3 →L[ℂ] CV 5 :=
  LinearMap.toContinuousLinearMap {
    toFun := ofSTF
    map_add' := ofSTF_add
    map_smul' := ofSTF_smul
  }

/-- Spin-two basis map as a continuous linear map. -/
def toSTFL : CV 5 →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := toSTF
    map_add' := toSTF_add
    map_smul' := toSTF_smul
  }

theorem tracePart_apply (i : Fin 1) : tracePart A i = A.trace := rfl

theorem vectorPart_apply : vectorPart A = dipoleᴴ *ᵥ axialVector A := rfl

theorem ofSTFL_apply : ofSTFL A = ofSTF A := rfl

theorem toSTFL_apply (x : CV 5) : toSTFL x = toSTF x := rfl

theorem tracePart_turn :
    tracePart (turn q A) = S3.spin 0 q *ᵥ tracePart A := by
  rw [S3.spin_zero_degree, one_mulVec]
  exact funext fun _ => trace_turn _ _

theorem vectorPart_turn :
    vectorPart (turn q A) = S3.spin 2 q *ᵥ vectorPart A := by
  rw [vectorPart_apply, vectorPart_apply, axialVector_turn, mulVec_mulVec,
    dipole_adjoint_rot3, mulVec_mulVec]

theorem ofSTFL_turn :
    ofSTFL (turn q A) = S3.spin 4 q *ᵥ ofSTFL A := ofSTF_turn q A

theorem tracePart_eq_zero_iff : tracePart A = 0 ↔ A.trace = 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

theorem vectorPart_eq_zero_iff : vectorPart A = 0 ↔ Aᵀ = A := by
  rw [← axialVector_zero_iff, vectorPart_apply]
  constructor
  · intro h
    rw [← one_mulVec (axialVector A), ← dipole_unitary',
      ← mulVec_mulVec, h, mulVec_zero]
  · intro h
    rw [h, mulVec_zero]

theorem isSTF_parts :
    IsSTF A ↔ tracePart A = 0 ∧ vectorPart A = 0 := by
  rw [tracePart_eq_zero_iff, vectorPart_eq_zero_iff, and_comm]; rfl

theorem toSTF_zero : toSTF 0 = 0 := map_zero toSTFL

theorem ofSTF_zero : ofSTF 0 = 0 := map_zero ofSTFL

theorem parts_zero {A : CM 3} (ht : tracePart A = 0)
    (hv : vectorPart A = 0) (hs : ofSTFL A = 0) : A = 0 := by
  rw [ofSTFL_apply] at hs
  rw [← toSTF_ofSTF ((isSTF_parts A).mpr ⟨ht, hv⟩), hs, toSTF_zero]

theorem parts_ext {A B : CM 3} (ht : tracePart A = tracePart B)
    (hv : vectorPart A = vectorPart B) (hs : ofSTFL A = ofSTFL B) : A = B := by
  apply sub_eq_zero.mp
  apply parts_zero <;> rw [map_sub, sub_eq_zero] <;> assumption

end Spin

/-! ## The Hopf map and conjugacy -/

namespace S3

theorem hopf_one : hopf 1 = S2.pole := S2.rotate_one _

theorem hopf_mul (p q : S3) : hopf (p * q) = S2.rotate p (hopf q) :=
  S2.rotate_mul _ _ _

theorem hopf_dot (p q : S3) :
    (hopf p).1 ⬝ᵥ (hopf q).1 = (hopf (p⁻¹ * q)).1 0 := by
  change (rotate p *ᵥ Pi.single 0 1) ⬝ᵥ (rotate q *ᵥ S2.pole.1) =
    (rotate (p⁻¹ * q) *ᵥ S2.pole.1) 0
  rw [rotate_mul, rotate_inv, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, single_one_dotProduct]

private theorem rotate_of_comm (q : S3) (x y : S2)
    (h : mulQ q.1 (packQ x.1 0) = mulQ (packQ y.1 0) q.1) :
    S2.rotate q x = y := by
  apply Subtype.ext
  change rotate q *ᵥ x.1 = _
  rw [rotate_mulVec, adj, h, mulQ_assoc, mulQ_inv_right, mulQ_one, imQ_packQ]

private def direction (v : V 3) (h : v ≠ 0) : S2 :=
  ⟨(rad v)⁻¹ • v, by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← rad_sq,
      ← mul_assoc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (rad_pos_iff.mpr h).ne')]⟩

-- The half-turn around the bisector carries x to y.

private theorem bisector (x y : S2) (h : y ≠ -x) :
    ∃ q, S2.rotate q x = y := by
  have ne : y.1 + x.1 ≠ 0 :=
    fun e => h (Subtype.ext (add_eq_zero_iff_eq_neg.mp e))
  refine ⟨equator (direction _ ne), rotate_of_comm _ _ _ ?_⟩
  let r := (rad (y.1 + x.1))⁻¹
  change mulQ (packQ (r • (y.1 + x.1)) 0) _ = mulQ _ (packQ (r • (y.1 + x.1)) 0)
  rw [mulQ_mul_pure, mulQ_mul_pure, smul_cross3, cross3_smul,
    smul_dotProduct, dotProduct_smul, add_cross3, cross3_add,
    add_dotProduct, dotProduct_add, cross3_self, cross3_self,
    x.2, y.2, add_zero, zero_add, add_comm 1]

theorem hopf_surjective : Function.Surjective hopf := by
  intro y
  by_cases h : y = -S2.pole
  · subst y
    let u : S2 := ⟨Pi.single 1 1, by simp⟩
    refine ⟨equator u, rotate_of_comm _ _ _ ?_⟩
    have perp : u.1 ⬝ᵥ S2.pole.1 = 0 := by simp [u, S2.pole]
    change mulQ (packQ u.1 0) _ = mulQ (packQ (-S2.pole.1) 0) (packQ u.1 0)
    rw [mulQ_mul_pure, mulQ_mul_pure, neg_cross3,
      neg_dotProduct, cross3_swap, dotProduct_comm S2.pole.1, perp, neg_zero, neg_zero]
  · exact bisector _ _ h

end S3

theorem S2.rotate_transitive (x y : S2) : ∃ q, rotate q x = y := by
  obtain ⟨p, rfl⟩ := S3.hopf_surjective x
  obtain ⟨q, rfl⟩ := S3.hopf_surjective y
  exact ⟨q * p⁻¹, by rw [← S3.hopf_mul, inv_mul_cancel_right]⟩

theorem S2.rotate_surjective (x : S2) : Function.Surjective (rotate · x) :=
  rotate_transitive x

namespace S3

/-- Lift of rotation by angle 2t around the pole. -/
def axial (t : ℝ) : S3 := polar t S2.pole

theorem axial_conj (q : S3) (t : ℝ) :
    q * axial t * q⁻¹ = polar t (hopf q) := by
  apply Subtype.ext
  change adj q (packQ (Real.sin t • S2.pole.1) (Real.cos t)) = _
  rw [adj_packQ, mulVec_smul]; rfl

theorem exists_axial_polar (t : ℝ) (u : S2) :
    ∃ p, polar t u = p * axial t * p⁻¹ := by
  obtain ⟨p, rfl⟩ := hopf_surjective u
  exact ⟨p, (axial_conj p t).symm⟩

private theorem direction_rad (v : V 3) : ∃ u : S2, v = rad v • u.1 := by
  by_cases h : v = 0
  · refine ⟨S2.pole, ?_⟩
    simp [h, rad]
  · exact ⟨direction v h, (smul_inv_smul₀ (rad_pos_iff.mpr h).ne' v).symm⟩

theorem exists_rotate_pole (v : V 3) :
    ∃ q, rotate q *ᵥ v = rad v • S2.pole.1 := by
  obtain ⟨u, hu⟩ := direction_rad v
  obtain ⟨q, hq⟩ := S2.rotate_transitive u S2.pole
  refine ⟨q, ?_⟩
  calc
    _ = rotate q *ᵥ (rad v • u.1) := congrArg _ hu
    _ = rad v • (S2.rotate q u).1 := mulVec_smul ..
    _ = _ := by rw [hq]

/-- Every quaternion is conjugate into this torus. -/
theorem exists_axial (q : S3) : ∃ p, q = p * axial (chi q) * p⁻¹ := by
  obtain ⟨u, hu⟩ := direction_rad (xyz q)
  obtain ⟨p, hp⟩ := exists_axial_polar (chi q) u
  refine ⟨p, Eq.trans (ext_xyz_z ?_ ?_) hp⟩
  · rw [xyz_polar, sin_chi]
    exact hu
  · rw [z_polar, cos_chi]

theorem hopf_axial (t : ℝ) : hopf (axial t) = S2.pole := by
  apply rotate_of_comm
  let a := Real.sin t
  let b := Real.cos t
  let u := S2.pole.1
  change mulQ (packQ (a • u) b) (packQ u 0) = mulQ (packQ u 0) (packQ (a • u) b)
  apply Qext
  · rw [mulQ_im, mulQ_im, reQ_packQ, reQ_packQ, imQ_packQ, imQ_packQ, zero_smul,
      add_zero, zero_add, smul_cross3, cross3_smul]
  · exact mulQ_re_swap _ _

theorem hopf_mul_axial (q : S3) (t : ℝ) : hopf (q * axial t) = hopf q := by
  rw [hopf_mul, hopf_axial]; rfl

end S3

/-! ## Weights -/

namespace Spin

variable {n : ℕ}

theorem weight_zero (n : ℕ) : weight (0 : Ix n) = n := by simp [weight]

theorem weight_last (n : ℕ) : weight (Fin.last n) = -(n : ℝ) := by
  rw [weight, Fin.val_last]; rarith

theorem weight_injective : Function.Injective (@weight n) := by
  intro i j h
  simp only [weight, sub_right_inj, mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0),
    Nat.cast_inj] at h
  exact Fin.ext h

theorem weight_le (i : Ix n) : weight i ≤ n := by
  rw [weight]; exact sub_le_self _ (by positivity)

theorem abs_weight_le (i : Ix n) : |weight i| ≤ n := by
  refine abs_le.mpr ⟨?_, weight_le i⟩
  have h : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [weight]; linarith

theorem weight_castSucc (i : Ix n) : weight i.castSucc = weight i + 1 := by
  rw [weight, weight, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; rarith

theorem weight_succ (i : Ix n) : weight i.succ = weight i - 1 := by
  rw [weight, weight, Fin.val_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]; rarith

/-- Character of the line with frequency w. -/
def axPhase (w t : ℝ) : ℂ :=
  Complex.exp (((-(w * t) : ℝ) : ℂ) * Complex.I)

theorem axPhase_re (w t : ℝ) : (axPhase w t).re = Real.cos (w * t) := by
  rw [axPhase, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem axPhase_im (w t : ℝ) : (axPhase w t).im = -Real.sin (w * t) := by
  rw [axPhase, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem axPhase_zero_left (t : ℝ) : axPhase 0 t = 1 := by simp [axPhase]

theorem axPhase_add_left (v w t : ℝ) :
    axPhase (v + w) t = axPhase v t * axPhase w t := by
  unfold axPhase
  rw [add_mul, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem axPhase_add_right (w s t : ℝ) :
    axPhase w (s + t) = axPhase w s * axPhase w t := by
  unfold axPhase
  rw [mul_add, neg_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem axPhase_pow (w t : ℝ) (m : ℕ) : axPhase w t ^ m = axPhase (m * w) t := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, axPhase_zero_left]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, axPhase_add_left]

theorem axPhase_separates {v w : ℝ} (h : ∀ t, axPhase v t = axPhase w t) :
    v = w := by
  have h' (t : ℝ) : axPhase (v - w) t = 1 := by
    rw [sub_eq_add_neg, axPhase_add_left, h, ← axPhase_add_left,
      add_neg_cancel, axPhase_zero_left]
  by_contra ne
  have := congrArg Complex.re (h' (Real.pi / (v - w)))
  rw [axPhase_re, mul_div_cancel₀ _ (sub_ne_zero.mpr ne),
    Real.cos_pi, Complex.one_re] at this
  norm_num at this

theorem axPhase_sum (w t : ℝ) :
    axPhase w t + axPhase (-w) t = 2 * (Real.cos (w * t) : ℂ) := by
  apply Complex.ext <;> simp [axPhase_re, axPhase_im, two_mul, -Complex.ofReal_cos]

theorem qmat_axial (t : ℝ) :
    qmat (S3.axial t).1 = diagonal (arr2 (axPhase 1 t) (axPhase (-1) t)) := by
  rw [qmat_eq]
  have hi : imQ (S3.axial t).1 = Real.sin t • S2.pole.1 := S3.xyz_polar _ _
  have hr : reQ (S3.axial t).1 = Real.cos t := S3.z_polar _ _
  rw [hi, hr]
  apply mat2_ext <;> apply Complex.ext <;>
    simp [mat2, S2.pole, axPhase_re, axPhase_im]

end Spin

namespace S3

open Spin

theorem spin_axial (n : ℕ) (t : ℝ) :
    spin n (axial t) = diagonal (fun i => axPhase (weight i) t) := by
  rw [spin, qmat_axial, sym_diagonal]
  apply congrArg diagonal
  funext i
  rw [arr2_0, arr2_1, axPhase_pow, axPhase_pow, ← axPhase_add_left,
    mul_one, mul_neg_one, weight, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  congr 1
  rarith

theorem axial_add (s t : ℝ) : axial (s + t) = axial s * axial t := by
  apply Subtype.ext
  apply qmat_injective
  rw [← spin_one_degree, ← spin_one_degree, spin_mul, spin_axial,
    spin_axial, spin_axial, diagonal_mul_diagonal]
  exact congrArg _ (funext fun i => axPhase_add_right (weight i) s t)

theorem axial_zero : axial 0 = 1 := by
  have h := axial_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem axial_neg (t : ℝ) : axial (-t) = (axial t)⁻¹ :=
  mul_left_cancel (a := axial t) (by rw [← axial_add, add_neg_cancel, axial_zero, mul_inv_cancel])

/-! ## Characters -/

theorem ofReal_character (n : ℕ) (q : S3) : (character n q : ℂ) = (spin n q).trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [trace, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp Fin.revPerm _)
  change conj (spin n q i i) = spin n q i.rev i.rev
  rw [conj_spin, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem character_comm (n : ℕ) (p q : S3) : character n (p * q) = character n (q * p) := by
  rw [character, spin_mul, trace_mul_comm, ← spin_mul]; rfl

theorem character_conj (n : ℕ) (p q : S3) : character n (p * q * p⁻¹) = character n q := by
  rw [character_comm, inv_mul_cancel_left]

theorem character_one (n : ℕ) : character n 1 = n + 1 := by
  rw [character, spin_one, trace_one, Fintype.card_fin]; simp

theorem character_inv (n : ℕ) (q : S3) : character n q⁻¹ = character n q := by
  rw [character, spin_inv, trace_conjTranspose]; rfl

theorem character_neg (n : ℕ) (q : S3) :
    character n (-q) = (-1) ^ n * character n q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    ofReal_character, ofReal_character, spin_neg, trace_smul]; rfl

theorem abs_character_le (n : ℕ) (q : S3) : |character n q| ≤ n + 1 := by
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [trace]
  calc
    _ ≤ ∑ _ : Ix n, (1 : ℝ) :=
      norm_sum_le_of_le _ fun i _ => norm_spin_le n q i i
    _ = _ := by simp [Ix]

theorem character_zero_degree (q : S3) : character 0 q = 1 := by
  rw [character, spin_zero_degree]; simp

theorem character_one_degree (q : S3) : character 1 q = 2 * z q := by
  rw [character, spin_one_degree, qmat_eq, trace, Fin.sum_univ_two, Complex.add_re,
    two_mul]; rfl

theorem character_axial (n : ℕ) (t : ℝ) :
    (character n (axial t) : ℂ) = ∑ i : Ix n, axPhase (weight i) t := by
  rw [ofReal_character, spin_axial, trace_diagonal]

theorem character_polar (n : ℕ) (t : ℝ) (u : S2) :
    character n (polar t u) = character n (axial t) := by
  obtain ⟨p, hp⟩ := exists_axial_polar t u
  rw [hp, character_conj]

theorem character_chi (n : ℕ) (q : S3) : character n q = character n (axial (chi q)) := by
  obtain ⟨p, hp⟩ := exists_axial q
  exact (congrArg (character n) hp).trans (character_conj ..)

private theorem char_step (n : ℕ) (t : ℝ) :
    (character (n + 1) (axial t) : ℂ) =
      character n (axial t) * axPhase 1 t + axPhase (-(n + 1 : ℝ)) t := by
  rw [character_axial, character_axial, Fin.sum_univ_castSucc,
    weight_last, Nat.cast_add, Nat.cast_one, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [weight_castSucc, axPhase_add_left]

/-- Sine formula in the form valid even at ±1. -/
theorem character_sin_axial (n : ℕ) (t : ℝ) :
    Real.sin t * character n (axial t) = Real.sin ((n + 1 : ℝ) * t) := by
  have h := congrArg Complex.im (char_step n t)
  rw [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, axPhase_im, axPhase_im,
    one_mul, neg_mul, Real.sin_neg] at h
  linarith

theorem character_sin (n : ℕ) (t : ℝ) (u : S2) :
    Real.sin t * character n (polar t u) = Real.sin ((n + 1 : ℝ) * t) := by
  rw [character_polar, character_sin_axial]

/-- Chebyshev recursion. -/
theorem character_rec (n : ℕ) (q : S3) :
    2 * z q * character (n + 1) q = character (n + 2) q + character n q := by
  rw [character_chi (n + 1) q, character_chi (n + 2) q, character_chi n q, ← cos_chi]
  generalize chi q = t
  apply Complex.ofReal_injective
  have E := axPhase_sum 1 t
  rw [one_mul] at E
  have h : (character (n + 1) (axial t) : ℂ) * axPhase (-1) t =
      character n (axial t) + axPhase (-((n + 1 : ℕ) + 1 : ℝ)) t := by
    rw [char_step, add_mul, mul_assoc, ← axPhase_add_left, ← axPhase_add_left,
      add_neg_cancel, axPhase_zero_left, mul_one, Nat.cast_add, Nat.cast_one,
      ← neg_add]
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, ← E, mul_comm (_ + _), mul_add, h, char_step (n + 1)]
  abel

open scoped ContDiff
variable {k : ℕ∞ω}

theorem cm_spin (n : ℕ) : Cm S3 k (spin n) :=
  (sph.cd_incl k).cm.postcomp (contDiff_sym_qmat n)

theorem cm_spin_apply (n : ℕ) (i j : Ix n) :
    Cm S3 k (fun q => spin n q i j) :=
  (sph.cd_incl k).cm.postcomp (contDiff_sym_qmat_apply n i j)

theorem cm_character (n : ℕ) : Cm S3 k (character n) :=
  ((cm_spin n).postcomp
    (traceLinearMap _ ℝ ℂ).toContinuousLinearMap.contDiff).postcomp
    Complex.reCLM.contDiff

theorem continuous_character (n : ℕ) : Continuous (character n) :=
  (cm_character (k := 0) n).continuous

end S3

/-! ## Intertwiners

The first column (image of the highest weight vector) determines an
intertwiner out of a spin representation, by covariance and coherent
spanning. Its weight often then suffices for uniqueness.
-/

namespace Spin

open S3
open scoped Kronecker

variable {m n k : ℕ}

section General
variable {ι : Type*} [Fintype ι]
    {D : S3 → Matrix ι ι ℂ} {A B : Matrix ι (Ix k) ℂ}

theorem intertwiner_ext (ha : ∀ q, A * spin k q = D q * A)
    (hb : ∀ q, B * spin k q = D q * B)
    (h : ∀ i, A i 0 = B i 0) :
    A = B := by
  refine ext_orbit fun q => ?_
  rw [mulVec_mulVec, mulVec_mulVec, ha, hb,
    ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_single_one, mulVec_single_one, show A.col 0 = B.col 0 from funext h]

variable [DecidableEq ι] {w : ι → ℝ}

theorem intertwiner_top_ext
    (hd : ∀ t, D (axial t) = diagonal (fun i => axPhase (w i) t))
    (ha : ∀ q, A * spin k q = D q * A)
    (hb : ∀ q, B * spin k q = D q * B)
    (h : ∀ i, w i = k → A i 0 = B i 0) :
    A = B := by
  refine intertwiner_ext ha hb fun i => ?_
  by_cases hw : w i = k
  · exact h i hw
  suffices aux : ∀ X : Matrix ι (Ix k) ℂ,
      (∀ q, X * spin k q = D q * X) → X i 0 = 0 by
    rw [aux A ha, aux B hb]
  intro X hX
  by_contra hne
  apply hw
  refine axPhase_separates fun t => mul_right_cancel₀ hne ?_
  have e := congrArg (fun M => M i 0) (hX (axial t)).symm
  rw [hd, spin_axial, diagonal_mul, mul_diagonal, weight_zero] at e
  exact e.trans (mul_comm _ _)

private theorem intertwiner_trace
    (hd : ∀ t, D (axial t) = diagonal (fun i => axPhase (w i) t))
    (ha : ∀ q, A * spin k q = D q * A)
    (hb : ∀ q, B * spin k q = D q * B)
    (isom : Bᴴ * B = 1)
    (i : ι) (hi : B i 0 = 1)
    (uniq : ∀ j, w j = k → j = i) :
    A = ((Bᴴ * A).trace / (k + 1 : ℂ)) • B := by
  let c := A i 0
  have e : A = c • B := by
    refine intertwiner_top_ext hd ha (fun q => ?_) fun j hj => ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, hb]
    · rw [uniq j hj, Matrix.smul_apply, hi, smul_eq_mul, mul_one]
  rw [e, Matrix.mul_smul, isom, trace_smul, trace_one, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, smul_eq_mul,
    mul_div_cancel_right₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]

end General

/-- Schur lemma for spin matrices. -/
theorem intertwiner_scalar {A : CM (n + 1)}
    (h : ∀ q, A * spin n q = spin n q * A) :
    A = (A.trace / (n + 1 : ℂ)) • (1 : CM (n + 1)) := by
  simpa only [conjTranspose_one, Matrix.one_mul] using
    intertwiner_trace (B := 1) (spin_axial n) h
      (fun q => by rw [Matrix.one_mul, Matrix.mul_one])
      (by rw [conjTranspose_one, Matrix.one_mul]) 0 (one_apply_eq _)
      (fun i hi => weight_injective (hi.trans (weight_zero n).symm))

private theorem intertwiner_high {A : Matrix (Ix m) (Ix n) ℂ}
    (h : ∀ q, A * spin n q = spin m q * A) (high : m < n) : A = 0 :=
  intertwiner_top_ext (spin_axial m) h (fun q => by rw [Matrix.zero_mul, Matrix.mul_zero])
    fun i hi => by
      have : (m : ℝ) < n := by exact_mod_cast high
      exact False.elim (not_lt.mpr (weight_le i) (hi.symm ▸ this))

theorem intertwiner_zero {A : Matrix (Ix m) (Ix n) ℂ}
    (h : ∀ q, A * spin n q = spin m q * A) (hne : m ≠ n) : A = 0 := by
  rcases lt_or_gt_of_ne hne with high | high
  · exact intertwiner_high h high
  · have h' (q : S3) : Aᴴ * spin m q = spin n q * Aᴴ := by
      have e := congrArg conjTranspose (h q⁻¹).symm
      rwa [spin_inv, spin_inv, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e
    rw [← conjTranspose_conjTranspose A, intertwiner_high h' high, conjTranspose_zero]

private theorem kron_axial (m n : ℕ) (t : ℝ) :
    spin m (axial t) ⊗ₖ spin n (axial t) =
      diagonal (fun i => axPhase (weight i.1 + weight i.2) t) := by
  rw [spin_axial, spin_axial]
  simp only [axPhase_add_left]
  exact diagonal_kronecker_diagonal _ _

/-- No intertwiner from k to m ⊗ n if k > n + m. -/
theorem intertwiner_tensor_high {A : Matrix (Ix m × Ix n) (Ix k) ℂ}
    (h : ∀ q, A * spin k q = (spin m q ⊗ₖ spin n q) * A)
    (high : n + m < k) : A = 0 := by
  refine intertwiner_top_ext (kron_axial m n) h
    (fun q => by rw [Matrix.zero_mul, Matrix.mul_zero]) fun i hi => ?_
  have : n + (m : ℝ) < k := by exact_mod_cast high
  linarith [weight_le i.1, weight_le i.2]

/-- Multiplicity one for top spin, with a projection formula. -/
theorem intertwiner_tensor_top {A : Matrix (Ix m × Ix n) (Ix (n + m)) ℂ}
    (h : ∀ q, A * spin (n + m) q = (spin m q ⊗ₖ spin n q) * A) :
    A = (((cup m n)ᴴ * A).trace / ((n + m : ℕ) + 1 : ℂ)) • cup m n := by
  refine intertwiner_trace (kron_axial m n) h (cup_spin m n) (cup_isometry m n)
    (0, 0) (cup_zero_zero m n) fun i hi => ?_
  rw [Nat.cast_add] at hi
  refine Prod.ext (weight_injective ?_) (weight_injective ?_)
  · change weight i.1 = weight (0 : Ix m)
    rw [weight_zero]; linarith [weight_le i.1, weight_le i.2]
  · change weight i.2 = weight (0 : Ix n)
    rw [weight_zero]; linarith [weight_le i.1, weight_le i.2]

end Spin

namespace Spin

open Complex (I)

/-! ## Ladder algebra -/

variable {n : ℕ}

theorem gen_zero (n : ℕ) : gen n 0 = (-I) • cartan n := rfl

theorem gen_one (n : ℕ) : gen n 1 = (-I) • (raise n + (raise n)ᵀ) := rfl

theorem gen_two (n : ℕ) : gen n 2 = (raise n)ᵀ - raise n := rfl

theorem cartan_conjTranspose (n : ℕ) : (cartan n)ᴴ = cartan n := by
  rw [cartan, diagonal_conjTranspose]
  simp

theorem raise_conjTranspose (n : ℕ) : (raise n)ᴴ = (raise n)ᵀ := by
  ext i j
  simp [raise]
  split <;> simp

theorem lower_conjTranspose (n : ℕ) : ((raise n)ᵀ)ᴴ = raise n := by
  rw [← raise_conjTranspose, conjTranspose_conjTranspose]

theorem gen_conjTranspose (n : ℕ) (i : Fin 3) : (gen n i)ᴴ = -gen n i := by
  suffices (fun j => (gen n j)ᴴ) = fun j => -gen n j from congrFun this i
  apply ext3
  · rw [gen_zero, conjTranspose_smul, cartan_conjTranspose]
    simp
  · rw [gen_one, conjTranspose_smul, conjTranspose_add,
      lower_conjTranspose, raise_conjTranspose]
    simp
  · rw [gen_two, conjTranspose_sub, lower_conjTranspose, raise_conjTranspose, neg_sub]

/-- Nonzero ladder coefficient. -/
def step (i : Fin n) : ℝ := Real.sqrt ((i.val + 1 : ℝ) * (n - i.val))

private theorem gap_pos (i : Fin n) : 0 < (n : ℝ) - i.val := by
  rw [sub_pos]
  exact_mod_cast i.isLt

theorem step_pos (i : Fin n) : 0 < step i :=
  Real.sqrt_pos_of_pos (mul_pos (by positivity) (gap_pos i))

theorem step_sq (i : Fin n) :
    step i ^ 2 = (i.val + 1 : ℝ) * (n - i.val) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (gap_pos i).le)

theorem cast_step_sq (i : Fin n) :
    (step i : ℂ) ^ 2 = (i.val + 1 : ℂ) * (n - i.val) := by
  exact_mod_cast step_sq i

private theorem bin_neighbor (i : Fin n) :
    bin n i.succ ^ 2 * (i.val + 1 : ℝ) = bin n i.castSucc ^ 2 * (n - i.val : ℝ) := by
  rw [bin_sq, bin_sq, Fin.val_castSucc, Fin.val_succ,
    ← Nat.cast_sub i.isLt.le]
  exact_mod_cast Nat.choose_succ_right_eq n i.val

theorem step_mul_bin_succ (i : Fin n) :
    step i * bin n i.succ = bin n i.castSucc * (n - i.val : ℝ) := by
  apply (sq_eq_sq₀
    (mul_nonneg (step_pos i).le (bin_pos i.succ).le)
    (mul_nonneg (bin_pos i.castSucc).le (gap_pos i).le)).mp
  rw [mul_pow, mul_pow, step_sq]
  linear_combination ((n : ℝ) - i.val) * bin_neighbor i

theorem step_mul_bin_castSucc (i : Fin n) :
    step i * bin n i.castSucc = bin n i.succ * (i.val + 1 : ℝ) := by
  apply (sq_eq_sq₀
    (mul_nonneg (step_pos i).le (bin_pos i.castSucc).le)
    (mul_nonneg (bin_pos i.succ).le (by positivity))).mp
  rw [mul_pow, mul_pow, step_sq]
  linear_combination -(i.val + 1 : ℝ) * bin_neighbor i

theorem raise_last (j : Ix n) : raise n (Fin.last n) j = 0 := by
  have h : (Fin.last n).val + 1 ≠ j.val := Ne.symm j.isLt.ne
  rw [raise, of_apply, ite_eq_right h]

theorem raise_zero (i : Ix n) : raise n i 0 = 0 := by simp [raise]

theorem raise_castSucc (i : Fin n) (j : Ix n) :
    raise n i.castSucc j = if i.succ = j then (step i : ℂ) else 0 := by
  simp [raise, Fin.ext_iff, step]

theorem raise_succ (i : Ix n) (j : Fin n) :
    raise n i j.succ = if i = j.castSucc then (step j : ℂ) else 0 := by
  by_cases h : i = j.castSucc
  · subst i
    simp [raise_castSucc]
  · rw [ite_eq_right h, raise, of_apply, Fin.val_succ]
    exact ite_eq_right (fun he => h (Fin.ext (Nat.succ.inj he)))

theorem cartan_mulVec (x : CV (n + 1)) (i : Ix n) :
    (cartan n *ᵥ x) i = weight i * x i :=
  mulVec_diagonal _ _ _

theorem raise_mulVec_castSucc (x : CV (n + 1)) (i : Fin n) :
    (raise n *ᵥ x) i.castSucc = step i * x i.succ := by
  simp [mulVec, dotProduct, raise_castSucc]

theorem lower_mulVec_succ (x : CV (n + 1)) (i : Fin n) :
    ((raise n)ᵀ *ᵥ x) i.succ = step i * x i.castSucc := by
  simp [mulVec, dotProduct, raise_succ]

theorem raise_mulVec_last (x : CV (n + 1)) : (raise n *ᵥ x) (Fin.last n) = 0 := by
  simp [mulVec, dotProduct, raise_last]

theorem lower_mulVec_zero (x : CV (n + 1)) : ((raise n)ᵀ *ᵥ x) 0 = 0 := by
  simp [mulVec, dotProduct, raise_zero]

theorem raise_lower (n : ℕ) :
    raise n * (raise n)ᵀ =
      diagonal (fun i => (i.val + 1 : ℂ) * (n - i.val)) := by
  apply ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  funext i
  rw [mulVec_diagonal]
  induction i using Fin.lastCases with
  | last => rw [raise_mulVec_last, Fin.val_last, sub_self, mul_zero, zero_mul]
  | cast i =>
    rw [raise_mulVec_castSucc, lower_mulVec_succ, ← mul_assoc, ← sq,
      cast_step_sq, Fin.val_castSucc]

theorem lower_raise (n : ℕ) :
    (raise n)ᵀ * raise n =
      diagonal (fun i => (i.val : ℂ) * (n + 1 - i.val)) := by
  apply ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec]
  funext i
  rw [mulVec_diagonal]
  induction i using Fin.cases with
  | zero => simp [lower_mulVec_zero]
  | succ i =>
    rw [lower_mulVec_succ, raise_mulVec_castSucc, ← mul_assoc, ← sq,
      cast_step_sq, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      add_sub_add_right_eq_sub]

theorem raise_comm (n : ℕ) :
    raise n * (raise n)ᵀ - (raise n)ᵀ * raise n = cartan n := by
  rw [raise_lower, lower_raise, diagonal_sub, cartan]
  apply congrArg diagonal
  funext i
  rw [weight]
  push_cast
  ring

private theorem scale_square (A : CM (n + 1)) :
    ((-I) • A) * ((-I) • A) = -(A * A) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul]

private theorem square_pair (R L : CM (n + 1)) :
    -((R + L) * (R + L)) + (L - R) * (L - R) =
      (-2 : ℂ) • (R * L + L * R) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    neg_smul, two_smul ℂ]
  abel

theorem casimir (n : ℕ) :
    ∑ i, gen n i * gen n i = (-(n * (n + 2) : ℂ)) • (1 : CM (n + 1)) := by
  rw [Fin.sum_univ_three, gen_zero, gen_one, gen_two, scale_square, scale_square,
    add_assoc _ (-_), square_pair, raise_lower, lower_raise, diagonal_add,
    cartan, diagonal_mul_diagonal, diagonal_neg, ← diagonal_smul, diagonal_add,
    ← diagonal_one, ← diagonal_smul]
  apply congrArg diagonal
  funext i
  rw [weight, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ## Traceless derived action via coherent differentiation -/

private def dpow (k : ℕ) (z : ℂ) : ℂ := k * z ^ (k - 1)

private theorem dpow_mul (k : ℕ) (z : ℂ) : dpow k z * z = k * z ^ k := by
  cases k with
  | zero => simp [dpow]
  | succ k => rw [dpow, Nat.succ_sub_one, mul_assoc, pow_succ]

private def dx (z : CV 2) (i : Ix n) : ℂ :=
  bin n i * dpow (n - i.val) (z 0) * z 1 ^ i.val

private def dy (z : CV 2) (i : Ix n) : ℂ :=
  bin n i * z 0 ^ (n - i.val) * dpow i.val (z 1)

private theorem cartan_spinVec (z : CV 2) (i : Ix n) :
    (cartan n *ᵥ spinVec n z) i = dx z i * z 0 - dy z i * z 1 := by
  rw [cartan_mulVec, spinVec, dx, dy, weight]
  push_cast
  have hx := dpow_mul (n - i.val) (z 0)
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)] at hx
  linear_combination
    -(bin n i : ℂ) * z 1 ^ i.val * hx +
    (bin n i : ℂ) * z 0 ^ (n - i.val) * dpow_mul i.val (z 1)

private theorem raise_spinVec (z : CV 2) (i : Ix n) :
    (raise n *ᵥ spinVec n z) i = dx z i * z 1 := by
  induction i using Fin.lastCases with
  | last => simp [raise_mulVec_last, dx, dpow]
  | cast i =>
    have h := congrArg Complex.ofReal (step_mul_bin_succ i)
    push_cast at h
    rw [raise_mulVec_castSucc, spinVec, dx, dpow, Fin.val_succ, Fin.val_castSucc,
      ← mul_assoc, ← mul_assoc, h, pow_succ, Nat.cast_sub i.isLt.le,
      Nat.sub_sub]
    ring

private theorem lower_spinVec (z : CV 2) (i : Ix n) :
    ((raise n)ᵀ *ᵥ spinVec n z) i = dy z i * z 0 := by
  induction i using Fin.cases with
  | zero => simp [lower_mulVec_zero, dy, dpow]
  | succ i =>
    have h := congrArg Complex.ofReal (step_mul_bin_castSucc i)
    push_cast at h
    have e : n - i.val = n - (i.val + 1) + 1 := by omega
    rw [lower_mulVec_succ, spinVec, dy, dpow, Fin.val_succ, Fin.val_castSucc,
      ← mul_assoc, ← mul_assoc, h, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, e, pow_succ]
    ring

/-- Derived representation, evaluated at `mat2 a b c (-a)`. -/
def derive (n : ℕ) (a b c : ℂ) : CM (n + 1) :=
  a • cartan n + b • raise n + c • (raise n)ᵀ

private theorem derive_spinVec (z : CV 2) (i : Ix n) (a b c : ℂ) :
    (derive n a b c *ᵥ spinVec n z) i =
      let w := mat2 a b c (-a) *ᵥ z
      dx z i * w 0 + dy z i * w 1 := by
  rw [derive, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    mat2_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, arr2_0, arr2_1]
  rw [cartan_spinVec, raise_spinVec, lower_spinVec]
  ring

variable {a b c : ℂ} {t : ℝ}

theorem hasDerivAt_spinVec (n : ℕ) {z : ℝ → CV 2}
    (hz : HasDerivAt z (mat2 a b c (-a) *ᵥ z t) t) :
    HasDerivAt (fun s => spinVec n (z s))
      (derive n a b c *ᵥ spinVec n (z t)) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hx := (hasDerivAt_pi.mp hz 0).fun_pow (n - i.val)
  have hy := (hasDerivAt_pi.mp hz 1).fun_pow i.val
  refine ((hx.const_mul (bin n i : ℂ)).fun_mul hy).congr_deriv ?_
  rw [derive_spinVec, dx, dy, dpow, dpow]
  ring

/-! ## Path derivatives of matrices -/

section

variable {ι κ μ : Type*} [Fintype κ] [Fintype μ]
  {A : ℝ → Matrix ι κ ℂ} {A' : Matrix ι κ ℂ}
  {B : ℝ → Matrix κ μ ℂ} {B' : Matrix κ μ ℂ}
  {x : ℝ → (κ → ℂ)} {x' : κ → ℂ}

theorem hasDerivAt_matrix :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t :=
  show HasDerivAt (fun s i j => A s i j) (fun i j => A' i j) t ↔ _ from
    hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

theorem hasDerivAt_mulVec (ha : HasDerivAt A A' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => A s *ᵥ x s) (A' *ᵥ x t + A t *ᵥ x') t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  rw [Pi.add_apply]
  unfold mulVec dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_matrix.mp ha i j).mul (hasDerivAt_pi.mp hx j)

theorem hasDerivAt_matrix_mul (ha : HasDerivAt A A' t) (hb : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t :=
  hasDerivAt_matrix.mpr fun i j => by
    have h : HasDerivAt (fun s k => B s k j) (fun k => B' k j) t :=
      hasDerivAt_pi.mpr fun k => hasDerivAt_matrix.mp hb k j
    exact hasDerivAt_pi.mp (hasDerivAt_mulVec ha h) i

theorem hasDerivAt_mulVec_const (ha : HasDerivAt A A' t) (x : κ → ℂ) :
    HasDerivAt (fun s => A s *ᵥ x) (A' *ᵥ x) t := by
  simpa using hasDerivAt_mulVec ha (hasDerivAt_const _ x)

theorem hasDerivAt_mul_const (ha : HasDerivAt A A' t) (B : Matrix κ μ ℂ) :
    HasDerivAt (fun s => A s * B) (A' * B) t := by
  simpa using hasDerivAt_matrix_mul ha (hasDerivAt_const _ B)

theorem hasDerivAt_const_mul [Fintype ι] (A : Matrix ι κ ℂ) (hb : HasDerivAt B B' t) :
    HasDerivAt (fun s => A * B s) (A * B') t := by
  simpa using hasDerivAt_matrix_mul (hasDerivAt_const _ A) hb

end

theorem hasDerivAt_sym (n : ℕ) {A : ℝ → CM 2}
    (h : HasDerivAt A (mat2 a b c (-a) * A t) t) :
    HasDerivAt (fun s => sym n (A s)) (derive n a b c * sym n (A t)) t := by
  have hv (x : CV (n + 1)) :
      HasDerivAt (fun s => sym n (A s) *ᵥ x) ((derive n a b c * sym n (A t)) *ᵥ x) t := by
    induction x using spinVec_induction with
    | spin v =>
      rw [← mulVec_mulVec, sym_mulVec_spinVec]
      have h₁ := hasDerivAt_mulVec_const h v
      rw [← mulVec_mulVec] at h₁
      exact (hasDerivAt_spinVec n h₁).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => sym_mulVec_spinVec ..)
    | add x y hx hy =>
      simpa only [mulVec_add] using hx.fun_add hy
    | smul z x hx =>
      simpa only [mulVec_smul] using hx.fun_const_smul z
  exact hasDerivAt_matrix.mpr fun i j => by
    simpa only [mulVec_single_one, col_apply] using hasDerivAt_pi.mp (hv (Pi.single j 1)) i

private theorem at_identity (n : ℕ) (a b c : ℂ) :
    HasDerivAt (fun t : ℝ => sym n (1 + t • mat2 a b c (-a))) (derive n a b c) 0 := by
  have h : HasDerivAt (fun t : ℝ => 1 + t • mat2 a b c (-a))
      (mat2 a b c (-a) * (1 + (0 : ℝ) • mat2 a b c (-a))) 0 := by
    simpa only [zero_smul, add_zero, Matrix.mul_one, one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (mat2 a b c (-a))).const_add 1
  simpa only [zero_smul, add_zero, sym_one, Matrix.mul_one] using hasDerivAt_sym n h

theorem derive_intertwine (n : ℕ) {A : CM 2} {r s u : ℂ}
    (h : A * mat2 a b c (-a) = mat2 r s u (-r) * A) :
    sym n A * derive n a b c = derive n r s u * sym n A := by
  have h₁ := hasDerivAt_const_mul (sym n A) (at_identity n a b c)
  have h₂ := hasDerivAt_mul_const (at_identity n r s u) (sym n A)
  refine h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  dsimp only
  rw [← sym_mul, ← sym_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, h]

/-! ## Quaternion generators -/

/-- Lie generator along an arbitrary quaternion direction. -/
def axis (n : ℕ) (v : V 3) : CM (n + 1) :=
  ∑ i, (v i : ℂ) • gen n i

theorem axis_single (n : ℕ) (i : Fin 3) : axis n (Pi.single i 1) = gen n i := by
  simp [axis, Pi.single_apply]

theorem axis_add (n : ℕ) (v w : V 3) : axis n (v + w) = axis n v + axis n w := by
  simp [axis, add_smul, Finset.sum_add_distrib]

theorem axis_smul (n : ℕ) (r : ℝ) (v : V 3) :
    axis n (r • v) = (r : ℂ) • axis n v := by
  simp only [axis, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

theorem axis_conjTranspose (n : ℕ) (v : V 3) :
    (axis n v)ᴴ = -axis n v := by
  simp only [axis, conjTranspose_sum, conjTranspose_smul, gen_conjTranspose,
    smul_neg, Finset.sum_neg_distrib, Complex.star_def, Complex.conj_ofReal]

private theorem pure_eq (v : V 3) :
    qmat (packQ v 0) =
      mat2 (-I * v 0) (-I * v 1 - v 2) (-I * v 1 + v 2) (-(-I * v 0)) := by
  rw [qmat_eq, imQ_packQ, reQ_packQ]
  congr 1 <;> apply Complex.ext <;> simp

theorem axis_derive (n : ℕ) (v : V 3) :
    axis n v = derive n (-I * v 0) (-I * v 1 - v 2) (-I * v 1 + v 2) := by
  rw [axis, Fin.sum_univ_three, gen_zero, gen_one, gen_two, derive]
  module

theorem spin_axis (n : ℕ) (q : S3) (v : V 3) :
    S3.spin n q * axis n v = axis n (S3.rotate q *ᵥ v) * S3.spin n q := by
  rw [axis_derive, axis_derive, S3.spin]
  apply derive_intertwine
  rw [← pure_eq, ← pure_eq, ← S3.adj_pure, S3.adj,
    qmat_mulQ, qmat_mulQ, Matrix.mul_assoc _ (qmat q⁻¹.1), qmat_inv, qmat_unitary,
    Matrix.mul_one]

theorem axis_rotate (n : ℕ) (q : S3) (v : V 3) :
    axis n (S3.rotate q *ᵥ v) =
      S3.spin n q * axis n v * (S3.spin n q)ᴴ := by
  rw [spin_axis, Matrix.mul_assoc, S3.spin_unitary', Matrix.mul_one]

def qmatL : V 4 →L[ℝ] CM 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := qmat
    map_add' := qmat_add
    map_smul' := fun r q => by
      rw [qmat_smul, Complex.coe_smul]; rfl
  }

theorem qmatL_apply (v : V 4) : qmatL v = qmat v := rfl

theorem hasDerivAt_qmat {v : ℝ → V 4} {v' : V 4} (h : HasDerivAt v v' t) :
    HasDerivAt (fun s => qmat (v s)) (qmat v') t :=
  qmatL.hasFDerivAt.comp_hasDerivAt t h

end Spin

namespace S3

open Spin

variable {q : ℝ → S3} {t : ℝ} {v : V 3}

/-- Spin derivative along a path, in the right-invariant frame. -/
theorem hasDerivAt_spin (n : ℕ)
    (h : HasDerivAt (fun s => (q s).1) (basisAt (q t) v) t) :
    HasDerivAt (fun s => spin n (q s)) (axis n v * spin n (q t)) t := by
  rw [axis_derive]
  apply hasDerivAt_sym
  rw [← pure_eq, ← qmat_mulQ]
  exact hasDerivAt_qmat h

/-- Spin derivative along a path, in the left-invariant frame. -/
theorem hasDerivAt_spin_right (n : ℕ)
    (h : HasDerivAt (fun s => (q s).1) (mulQ (q t).1 (packQ v 0)) t) :
    HasDerivAt (fun s => spin n (q s)) (spin n (q t) * axis n v) t := by
  rw [spin_axis]
  apply hasDerivAt_spin
  rw [basisAt, ← adj_pure, adj, mulQ_assoc, mulQ_inv_left, mulQ_one]
  exact h

end S3

/-! ## Hilbert norms -/

namespace Spin

section Norm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Euclidean norm. -/
def l2Sq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem sq_le_l2Sq (x : ι → ℂ) (i : ι) : ‖x i‖ ^ 2 ≤ l2Sq x :=
  Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem ofReal_l2Sq (x : ι → ℂ) : (l2Sq x : ℂ) = star x ⬝ᵥ x := by
  simp [l2Sq, dotProduct, Complex.conj_mul']

theorem l2Sq_nonneg (x : ι → ℂ) : 0 ≤ l2Sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2Sq_single [DecidableEq ι] (i : ι) (z : ℂ) :
    l2Sq (Pi.single i z) = ‖z‖ ^ 2 := by
  rw [l2Sq, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem l2Sq_spin (n : ℕ) (q : S3) (x : CV (n + 1)) :
    l2Sq (S3.spin n q *ᵥ x) = l2Sq x := by
  apply Complex.ofReal_injective
  rw [ofReal_l2Sq, ofReal_l2Sq, S3.star_dot_spin_mulVec]

/-- Squared Frobenius norm. -/
def hsSq (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem hsSq_nonneg (A : Matrix ι κ ℂ) : 0 ≤ hsSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ofReal_hsSq (A : Matrix ι κ ℂ) : (hsSq A : ℂ) = (Aᴴ * A).trace := by
  rw [hsSq, Finset.sum_comm]
  simp [trace, mul_apply, Complex.conj_mul']

theorem sq_le_hsSq (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ^ 2 ≤ hsSq A :=
  (sq_le_l2Sq (A i) j).trans <|
    Finset.single_le_sum (f := fun i => l2Sq (A i))
      (fun _ _ => l2Sq_nonneg _) (Finset.mem_univ i)

theorem hsSq_smul (A : Matrix ι κ ℂ) (z : ℂ) :
    hsSq (z • A) = ‖z‖ ^ 2 * hsSq A := by
  simp [hsSq, mul_pow, Finset.mul_sum]

theorem hsSq_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (z : ℂ) :
    hsSq (single i j z) = ‖z‖ ^ 2 := by
  rw [hsSq, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ h; simp [Ne.symm h]
  · simp
  · intro a _ h; simp [Ne.symm h]
  · simp

theorem hsSq_conjTranspose (A : Matrix ι κ ℂ) : hsSq Aᴴ = hsSq A := by
  apply Complex.ofReal_injective
  rw [ofReal_hsSq, conjTranspose_conjTranspose, ofReal_hsSq, trace_mul_comm]

theorem hsSq_spin_mul (n : ℕ) (q : S3) (A : Matrix (Ix n) ι ℂ) :
    hsSq (S3.spin n q * A) = hsSq A := by
  apply Complex.ofReal_injective
  rw [ofReal_hsSq, ofReal_hsSq, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (S3.spin n q), S3.spin_unitary, Matrix.one_mul]

theorem hsSq_mul_spin (n : ℕ) (q : S3) (A : Matrix ι (Ix n) ℂ) :
    hsSq (A * S3.spin n q) = hsSq A := by
  rw [← hsSq_conjTranspose, conjTranspose_mul, ← S3.spin_inv, hsSq_spin_mul,
    hsSq_conjTranspose]

end Norm

variable {m n : ℕ}

open Complex (I)

/-- Change to a basis diagonalizing the Lie action by a group element. -/
theorem diagonalize_axis (n : ℕ) (v : V 3) :
    ∃ q : S3, S3.spin n q * axis n v =
      diagonal (fun i => rad v * (-I * weight i)) * S3.spin n q := by
  obtain ⟨q, h⟩ := S3.exists_rotate_pole v
  refine ⟨q, ?_⟩
  rw [spin_axis, h, axis_smul, show S2.pole.1 = Pi.single 0 1 from rfl,
    axis_single, gen_zero, cartan,
    ← diagonal_smul, ← diagonal_smul]
  rfl

theorem diagonalize_axis_bound (n : ℕ) (v : V 3) :
    ∃ (q : S3) (w : CV (n + 1)),
      (∀ i, ‖w i‖ ≤ n * rad v) ∧
      S3.spin n q * axis n v = diagonal w * S3.spin n q ∧
      axis n v * S3.spin n q⁻¹ = S3.spin n q⁻¹ * diagonal w := by
  obtain ⟨q, h⟩ := diagonalize_axis n v
  refine ⟨q, _, fun i => ?_, h, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (rad_nonneg _), norm_neg, Complex.norm_I,
      one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_weight_le i) (rad_nonneg _)
  · rw [S3.spin_inv]
    have hh := congrArg (fun M => (S3.spin n q)ᴴ * M * (S3.spin n q)ᴴ) h
    rwa [← Matrix.mul_assoc, S3.spin_unitary, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, S3.spin_unitary', Matrix.mul_one] at hh

private theorem diag_bound {c : ℝ} {z : ℂ} (hz : ‖z‖ ≤ c) (x : ℂ) :
    ‖z * x‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)

theorem l2Sq_axis_le (v : V 3) (x : CV (n + 1)) :
    l2Sq (axis n v *ᵥ x) ≤ (n * rad v) ^ 2 * l2Sq x := by
  obtain ⟨q, w, hw, hd, -⟩ := diagonalize_axis_bound n v
  rw [← l2Sq_spin n q, mulVec_mulVec, hd, ← mulVec_mulVec,
    ← l2Sq_spin n q x, l2Sq, l2Sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  exact diag_bound (hw i) _

theorem l2Sq_gen_le (i : Fin 3) (x : CV (n + 1)) :
    l2Sq (gen n i *ᵥ x) ≤ (n : ℝ) ^ 2 * l2Sq x := by
  simpa [axis_single, rad] using l2Sq_axis_le (Pi.single i 1) x

theorem l2Sq_gen_prod_le (is : List (Fin 3)) (x : CV (n + 1)) :
    l2Sq ((is.map (gen n)).prod *ᵥ x) ≤ ((n : ℝ) ^ is.length) ^ 2 * l2Sq x := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ' _ is.length, mul_pow, mul_assoc,
      ← mulVec_mulVec]
    exact (l2Sq_gen_le _ _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem norm_gen_prod_spin_le (is : List (Fin 3)) (q : S3) (i j : Ix n) :
    ‖((is.map (gen n)).prod * S3.spin n q) i j‖ ≤ (n : ℝ) ^ is.length := by
  have h := (sq_le_l2Sq _ i).trans (l2Sq_gen_prod_le is (S3.spin n q *ᵥ Pi.single j 1))
  rw [mulVec_mulVec, mulVec_single_one, l2Sq_spin, l2Sq_single, norm_one, one_pow, mul_one] at h
  exact le_of_sq_le_sq h (by positivity)

private theorem hsSq_diag_le {f : CV (m + 1)} {g : CV (n + 1)} {s t : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ s) (hg : ∀ j, ‖g j‖ ≤ t)
    (A : Matrix (Ix m) (Ix n) ℂ) :
    hsSq (A * diagonal g - diagonal f * A) ≤ (s + t) ^ 2 * hsSq A := by
  rw [hsSq, hsSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm (A i j), ← sub_mul,
    add_comm s]
  exact diag_bound ((norm_sub_le _ _).trans (add_le_add (hg j) (hf i))) _

/-- Operator bound for the infinitesimal action on matrices. -/
theorem hsSq_axis_sub_le (u v : V 3) (A : Matrix (Ix m) (Ix n) ℂ) :
    hsSq (A * axis n v - axis m u * A) ≤
      (m * rad u + n * rad v) ^ 2 * hsSq A := by
  obtain ⟨p, f, hf, hm, -⟩ := diagonalize_axis_bound m u
  obtain ⟨q, g, hg, -, hn⟩ := diagonalize_axis_bound n v
  rw [← hsSq_spin_mul m p, ← hsSq_mul_spin n q⁻¹, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc _ (axis m u), hm,
    Matrix.mul_assoc, Matrix.mul_assoc A, hn]
  have h := hsSq_diag_le hf hg (S3.spin m p * A * S3.spin n q⁻¹)
  rw [hsSq_mul_spin, hsSq_spin_mul] at h
  simpa only [Matrix.mul_assoc] using h

end Spin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
