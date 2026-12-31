module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Truncated symbol algebra

Our frequency argument is always **normalized**: if `η` is the physical covector and
`r = len x` the radius, we take `ξ = r η`. Quantization (`DSS.op`) is in the left
convention; here we work with Weyl subprincipals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- First jet (`a`, `dx`, `dk`) of the principal symbol, plus Weyl subprincipal (`q`).
Derivatives in physical variables, with reciprocal scalings (see `nx`, `nk`). -/
abbrev Sheet := Staff × (Fin 4 → Staff) × (Fin 4 → Staff) × Staff

/-- Position, normalized frequency. -/
abbrev Loc := X 4 × X 4

namespace Sheet

abbrev a (w : Sheet) := w.1
abbrev dx (w : Sheet) := w.2.1
abbrev dk (w : Sheet) := w.2.2.1
abbrev q (w : Sheet) := w.2.2.2

/-- Composition. -/
def hash (w v : Sheet) : Sheet :=
  (w.a * v.a,
    fun i => w.dx i * v.a + w.a * v.dx i,
    fun i => w.dk i * v.a + w.a * v.dk i,
    w.q * v.a + w.a * v.q +
      (-Complex.I / 2) • ∑ i, (w.dk i * v.dx i - w.dx i * v.dk i))

/-- Density factor in a product, divided by its value at the point. -/
def vol (x : X 4) : Sheet :=
  (1, fun i => (-4 * x i / len x) • (1 : Staff), 0, 0)

/-- For a pair of operators `W,V`, sheet of `W* ρ V` (adjoint for flat density),
`ρ = r⁻⁴`. Divide the whole sheet by `ρ` at the point. -/
def test (x : X 4) (w v : Sheet) : Sheet :=
  hash (star w) (hash (vol x) v)

/-- Pure subprincipal. -/
def sub (b : Staff) : Sheet :=
  (0, 0, 0, b)

end Sheet

open scoped Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `r ∂x` at fixed `η`. -/
def nx (i : Fin 4) (p : Loc → E) (z : Loc) : E :=
  len z.1 • pd (.inl i) p z + (z.1 i / len z.1) • ∑ j, z.2 j • pd (.inr j) p z

/-- `∂ξ`, i.e., `r⁻¹ ∂η`. -/
abbrev nk (i : Fin 4) (p : Loc → E) := pd (.inr i) p

/-- Left symbol (principal only) translated to Weyl. -/
def left (p : Loc → Staff) (z : Loc) : Sheet :=
  (p z, fun i => nx i p z, fun i => nk i p z,
   (Complex.I / 2) • ∑ i, nk i (nx i p) z)

/-- As `left`, for scalar symbols. -/
def scalar (p : Loc → ℂ) (z : Loc) : Sheet :=
  (p z • 1, fun i => nx i p z • 1, fun i => nk i p z • 1,
   (Complex.I / 2 * ∑ i, nk i (nx i p) z) • 1)

/-- Symbol estimates with classically sharp bounds for first and mixed derivatives. -/
structure Sharp (r : DSS.Regime) (m : ℝ) (c : ℋ ℝ) (p : ℋ (Loc → E)) : Prop where
  sym : r.S m c p
  dx (i) : r.S m c (nx i p)
  dk (i) : r.S (m - 1) c (nk i p)
  mix (i j) : r.S (m - 1) c (nk i (nx j p))

/-! ## Algebra identities -/

namespace Sheet

/-- Bilinearity. -/
def hashLM : Sheet →ₗ[ℝ] Sheet →ₗ[ℝ] Sheet := by
  refine LinearMap.mk₂ ℝ hash ?addL ?smulL ?addR ?smulR
  case addL | addR =>
    intro A B C
    simp only [hash, a, dx, dk, q, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
      add_sub_add_comm, Finset.sum_add_distrib, smul_add]
    have swap (a b c d e f : Staff) :
        a + b + (c + d) + (e + f) = a + c + e + (b + d + f) := by
      rw [add_add_add_comm a b, add_add_add_comm]
    exact Prod.ext rfl (Prod.ext (funext fun _ => add_add_add_comm ..)
      (Prod.ext (funext fun _ => add_add_add_comm ..) (swap ..)))
  case smulL | smulR =>
    intro r A B
    simp only [hash, a, dx, dk, q, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_mul_assoc,
      mul_smul_comm, ← smul_add, ← smul_sub, ← Finset.smul_sum, smul_comm (_ : ℂ) r]
    rfl

theorem zero_hash (A : Sheet) : hash 0 A = 0 := (hashLM.flip A).map_zero
theorem hash_zero (A : Sheet) : hash A 0 = 0 := (hashLM A).map_zero

theorem add_hash (A B C : Sheet) : hash (A + B) C = hash A C + hash B C :=
  (hashLM.flip C).map_add A B

theorem hash_add (A B C : Sheet) : hash A (B + C) = hash A B + hash A C :=
  (hashLM A).map_add B C

theorem hash_subSheet (A : Sheet) (b : Staff) : hash A (sub b) = sub (A.a * b) := by
  simp only [hash, sub, a, dx, dk, q, Pi.zero_apply, mul_zero, add_zero, zero_add, sub_self,
    Finset.sum_const_zero, smul_zero]
  rfl

theorem test_add (x) (A B C : Sheet) : test x A (B + C) = test x A B + test x A C := by
  simp only [test, hash_add]

theorem add_test (x) (A B C : Sheet) : test x (A + B) C = test x A C + test x B C := by
  simp only [test, star_add, add_hash]

theorem hash_a (A B : Sheet) : (hash A B).a = A.a * B.a := rfl

theorem test_a (x) (A B : Sheet) : (test x A B).a = star A.a * B.a := by
  change star A.a * (1 * B.a) = _
  rw [one_mul]

theorem hash_dk (A B : Sheet) (i) : (hash A B).dk i = A.dk i * B.a + A.a * B.dk i := rfl

theorem add_a (A B : Sheet) : (A + B).a = A.a + B.a := rfl
theorem add_q (A B : Sheet) : (A + B).q = A.q + B.q := rfl
theorem sub_a (b : Staff) : (sub b).a = 0 := rfl

/-! ## Changing frequency units -/

/-- Reweighting preserving the hash product (with amplitude factors
multiplying). E.g., rescale frequency in symbol jets: pull back in the
frequency variable along multiplication by `r`, and weight amplitude
by `c`. Subprincipal slot gets the extra factor `r` just like a
frequency derivative. -/
def weight (r c : ℝ) (S : Sheet) : Sheet :=
  (c • S.a, c • S.dx, (r * c) • S.dk, (r * c) • S.q)

theorem weight_add (r c) (S T : Sheet) :
    weight r c (S + T) = weight r c S + weight r c T := by
  simp [weight, a, dx, dk, q, smul_add]

theorem weight_star (r c) (S : Sheet) :
    weight r c (star S) = star (weight r c S) := by
  simp only [weight, a, dx, dk, q, Prod.star_def, star_smul, star_trivial (_ : ℝ)]

theorem weight_subSheet (r c) (b : Staff) :
    weight r c (sub b) = sub ((r * c) • b) := by
  simp [weight, sub, a, dx, dk, q]

theorem weight_hash (r c d) (S T : Sheet) :
    weight r (c * d) (hash S T) = hash (weight r c S) (weight r d T) := by
  simp only [weight, hash, a, dx, dk, q, Pi.smul_def, smul_mul_smul_comm, mul_assoc,
    mul_left_comm c r, ← smul_sub, ← Finset.smul_sum, smul_comm (-Complex.I / 2), ← smul_add]

theorem weight_test (r c d) {x y} (h : vol x = vol y) (S T : Sheet) :
    weight r (c * d) (test x S T) = test y (weight r c S) (weight r d T) := by
  have V : weight r 1 (vol x) = vol y := by
    rw [h]
    simp [weight, vol, a, dx, dk, q]
  have k := weight_hash r 1 d (vol x) T
  rw [one_mul, V] at k
  rw [test, weight_hash, weight_star, k]
  rfl

end Sheet

/-! ## Quadratic forms of operator matrices -/

namespace StaffForm

open Matrix

abbrev Vec := IX → ℂ

/-- Squared Euclidean norm. -/
def size (v : Vec) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma size_nonneg (v : Vec) : 0 ≤ size v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_self (v : Vec) : (star v ⬝ᵥ v).re = size v := by
  simp [dotProduct, size, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma dot_move (A : Staff) (v w : Vec) :
    star v ⬝ᵥ (A *ᵥ w) = star (star A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]

/-- Real quadratic form at `v`, linear in the matrix argument. -/
def qeval (v : Vec) : Staff →ₗ[ℝ] ℝ where
  toFun A := (star v ⬝ᵥ (A *ᵥ v)).re
  map_add' A B := by rw [add_mulVec, dotProduct_add, Complex.add_re]
  map_smul' r A := by
    rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]; rfl

lemma qeval_apply (v : Vec) (A : Staff) : qeval v A = (star v ⬝ᵥ (A *ᵥ v)).re := rfl

lemma qeval_star (v : Vec) (A : Staff) : qeval v (star A) = qeval v A := by
  rw [qeval_apply, dot_move, star_star, Matrix.star_dotProduct]
  rfl

lemma qeval_one (v : Vec) : qeval v 1 = size v := by rw [qeval_apply, one_mulVec, dot_self]

lemma qeval_square (v : Vec) (A : Staff) (h : star A = A) :
    qeval v (A * A) = size (A *ᵥ v) := by
  rw [qeval_apply, ← mulVec_mulVec, dot_move, h, dot_self]

lemma qeval_smul (t : ℝ) (v : Vec) (A : Staff) :
    qeval (t • v) A = t ^ 2 * qeval v A := by
  rw [qeval_apply, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, Complex.real_smul, Complex.re_ofReal_mul, sq]
  rfl

lemma qeval_zero (A : Staff) : qeval 0 A = 0 := by simp [qeval_apply]

lemma size_scale (v : Vec) (r : ℝ) : size (r • v) = r ^ 2 * size v := by
  rw [← qeval_one, qeval_smul, qeval_one]

lemma continuous_qeval : Continuous (fun x : Vec × Staff => qeval x.1 x.2) := by
  simp only [qeval_apply]
  fun_prop

end StaffForm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
