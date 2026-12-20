module
public import OAI.NumberTheory.BSD.C04.Herm.CastAdd

/-!
# Algebraic API for Hermitian matrices
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm
open scoped Matrix

variable {ι κ σ R S T : Type*}

section
variable [Star R] [Star S] [Star T] [TrivialStar S] [TrivialStar T]
  [SMul S R] [SMul T R] [StarModule S R] [StarModule T R]

instance [SMul T S] [IsScalarTower T S R] : IsScalarTower T S (Herm ι R) :=
  ⟨fun _ _ _ => ext fun _ _ => smul_assoc ..⟩

instance [SMulCommClass T S R] : SMulCommClass T S (Herm ι R) :=
  ⟨fun _ _ _ => ext fun _ _ => smul_comm ..⟩
end

section Restrict
variable [AddCommGroup R] [StarAddMonoid R]

def resAdd (e : κ → ι) : Herm ι R →+ Herm κ R where
  toFun A := res A e
  map_add' _ _ := rfl
  map_zero' := rfl

@[simp] theorem resAdd_apply (e : κ → ι) (A : Herm ι R) :
    resAdd e A = res A e := rfl

theorem res_zero (e : κ → ι) : res (0 : Herm ι R) e = 0 :=
  map_zero (resAdd e)

theorem res_add (e : κ → ι) (A B : Herm ι R) :
    res (A+B) e = res A e + res B e :=
  map_add (resAdd e) A B

theorem res_neg (e : κ → ι) (A : Herm ι R) :
    res (-A) e = -res A e :=
  map_neg (resAdd e) A

theorem res_sub (e : κ → ι) (A B : Herm ι R) :
    res (A-B) e = res A e - res B e :=
  map_sub (resAdd e) A B

theorem res_sum (e : κ → ι) {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    res (∑ i ∈ s, f i) e = ∑ i ∈ s, res (f i) e :=
  map_sum (resAdd e) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]

theorem res_smul (e : κ → ι) (c : S) (A : Herm ι R) :
    res (c • A) e = c • res A e := rfl

variable (S)
def resLinear (e : κ → ι) : Herm ι R →ₗ[S] Herm κ R where
  __ := resAdd e
  map_smul' := res_smul e

@[simp] theorem resLinear_apply (e : κ → ι) (A : Herm ι R) :
    resLinear S e A = res A e := rfl

end

end Restrict

section
variable [Ring R] [StarRing R]

section Diag
variable [TrivialStar R]

def diagAdd  : (ι → R) →+ Herm ι R where
  toFun A := diag A
  map_add' A B := by classical ext i j; by_cases h : i = j <;> simp [h]
  map_zero' := by classical ext; simp

@[simp] theorem diagAdd_apply  (A : ι → R) :
    diagAdd A = diag A := rfl

theorem diag_zero : diag (0 : ι → R) = 0 :=
  map_zero (diagAdd)

theorem diag_add (A B : ι → R) :
    diag (A+B) = diag A + diag B :=
  map_add (diagAdd) A B

theorem diag_neg (A : ι → R) :
    diag (-A) = -diag A :=
  map_neg (diagAdd) A

theorem diag_sub (A B : ι → R) :
    diag (A-B) = diag A - diag B :=
  map_sub (diagAdd) A B

theorem diag_sum {I : Type*} (s : Finset I) (f : I → ι → R) :
    diag (∑ i ∈ s, f i) = ∑ i ∈ s, diag (f i) :=
  map_sum (diagAdd) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]

theorem diag_smul (c : S) (A : ι → R) :
    diag (c • A) = c • diag A := by classical ext; simp

variable (S)
def diagLinear : (ι → R) →ₗ[S] Herm ι R where
  __ := diagAdd
  map_smul' := diag_smul

@[simp] theorem diagLinear_apply (A : ι → R) :
    diagLinear S A = diag A := rfl

end

end Diag

section
variable [Finite ι]

def pushAdd (M : Matrix κ ι R) : Herm ι R →+ Herm κ R where
  toFun A := push A M
  map_add' A B := by
    let := Fintype.ofFinite ι
    apply mat_injective
    simp [Matrix.mul_add, Matrix.add_mul]
  map_zero' := by
    let := Fintype.ofFinite ι
    apply mat_injective
    simp

@[simp] theorem pushAdd_apply (M : Matrix κ ι R) (A : Herm ι R) :
    pushAdd M A = push A M := rfl

theorem push_zero (M : Matrix κ ι R) : push (0 : Herm ι R) M = 0 :=
  map_zero (pushAdd M)

theorem push_add (M : Matrix κ ι R) (A B : Herm ι R) :
    push (A+B) M = push A M + push B M :=
  map_add (pushAdd M) A B

theorem push_neg (M : Matrix κ ι R) (A : Herm ι R) :
    push (-A) M = -push A M :=
  map_neg (pushAdd M) A

theorem push_sub (M : Matrix κ ι R) (A B : Herm ι R) :
    push (A-B) M = push A M - push B M :=
  map_sub (pushAdd M) A B

theorem push_sum (M : Matrix κ ι R) {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    push (∑ i ∈ s, f i) M = ∑ i ∈ s, push (f i) M :=
  map_sum (pushAdd M) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R]
  [StarModule S R] [SMulCommClass S R R] [IsScalarTower S R R]

theorem push_smul (M : Matrix κ ι R) (c : S) (A : Herm ι R) :
    push (c • A) M = c • push A M := by
    let := Fintype.ofFinite ι
    apply mat_injective
    simp

variable (S)
def pushLinear (M : Matrix κ ι R) : Herm ι R →ₗ[S] Herm κ R where
  __ := pushAdd M
  map_smul' := push_smul M

@[simp] theorem pushLinear_apply (M : Matrix κ ι R) (A : Herm ι R) :
    pushLinear S M A = push A M := rfl

end

def traceAdd  : Herm ι R →+ R where
  toFun A := trace A
  map_add' A B := by
    let := Fintype.ofFinite ι
    simp [trace_eq]
  map_zero' := by
    let := Fintype.ofFinite ι
    simp [trace_eq]

@[simp] theorem traceAdd_apply  (A : Herm ι R) :
    traceAdd A = trace A := rfl

theorem trace_zero : trace (0 : Herm ι R) = 0 :=
  map_zero (traceAdd)

theorem trace_add (A B : Herm ι R) :
    trace (A+B) = trace A + trace B :=
  map_add (traceAdd) A B

theorem trace_neg (A : Herm ι R) :
    trace (-A) = -trace A :=
  map_neg (traceAdd) A

theorem trace_sub (A B : Herm ι R) :
    trace (A-B) = trace A - trace B :=
  map_sub (traceAdd) A B

theorem trace_sum {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    trace (∑ i ∈ s, f i) = ∑ i ∈ s, trace (f i) :=
  map_sum (traceAdd) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]

theorem trace_smul (c : S) (A : Herm ι R) :
    trace (c • A) = c • trace A := by
    let := Fintype.ofFinite ι
    simp [trace_eq]

variable (S)
def traceLinear : Herm ι R →ₗ[S] R where
  __ := traceAdd
  map_smul' := trace_smul

@[simp] theorem traceLinear_apply (A : Herm ι R) :
    traceLinear S A = trace A := rfl

end

def quadAdd (v : ι → R) : Herm ι R →+ R where
  toFun A := quad A v
  map_add' A B := by
    let := Fintype.ofFinite ι
    simp [quad_eq, Matrix.add_mulVec, dotProduct_add]
  map_zero' := by
    let := Fintype.ofFinite ι
    simp [quad_eq]

@[simp] theorem quadAdd_apply (v : ι → R) (A : Herm ι R) :
    quadAdd v A = quad A v := rfl

theorem quad_zero (v : ι → R) : quad (0 : Herm ι R) v = 0 :=
  map_zero (quadAdd v)

theorem quad_add (v : ι → R) (A B : Herm ι R) :
    quad (A+B) v = quad A v + quad B v :=
  map_add (quadAdd v) A B

theorem quad_neg (v : ι → R) (A : Herm ι R) :
    quad (-A) v = -quad A v :=
  map_neg (quadAdd v) A

theorem quad_sub (v : ι → R) (A B : Herm ι R) :
    quad (A-B) v = quad A v - quad B v :=
  map_sub (quadAdd v) A B

theorem quad_sum (v : ι → R) {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    quad (∑ i ∈ s, f i) v = ∑ i ∈ s, quad (f i) v :=
  map_sum (quadAdd v) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R]
  [StarModule S R] [SMulCommClass S R R] [IsScalarTower S R R]

theorem quad_smul (v : ι → R) (c : S) (A : Herm ι R) :
    quad (c • A) v = c • quad A v := by
    let := Fintype.ofFinite ι
    simp [quad_eq, Matrix.smul_mulVec, dotProduct_smul]

variable (S)
def quadLinear (v : ι → R) : Herm ι R →ₗ[S] R where
  __ := quadAdd v
  map_smul' := quad_smul v

@[simp] theorem quadLinear_apply (v : ι → R) (A : Herm ι R) :
    quadLinear S v A = quad A v := rfl

end

end

theorem res_id (A : Herm ι R) : A.res id = A := rfl

theorem res_res (A : Herm σ R) (f : κ → σ) (g : ι → κ) :
    (A.res f).res g = A.res (f ∘ g) := rfl

theorem res_one {f : κ → ι} (hf : Function.Injective f) :
    (1 : Herm ι R).res f = 1 := by
  classical
  ext
  simp [Matrix.one_apply, hf.eq_iff]

theorem res_outer (v : ι → R) (f : κ → ι) : (outer v).res f = outer (v ∘ f) := rfl

theorem outer_zero : outer (0 : ι → R) = 0 := by ext; simp

theorem outer_neg (v : ι → R) : outer (-v) = outer v := by
  ext; simp [Matrix.vecMulVec]

section
variable [TrivialStar R]

theorem diag_one : diag (1 : ι → R) = 1 := by classical ext; simp

theorem diag_diag (d : ι → R) (i : ι) : diag d i i = d i := by classical simp

theorem res_diag (d : ι → R) {f : κ → ι} (hf : Function.Injective f) :
    (diag d).res f = diag (d ∘ f) := by
  classical
  ext; simp [Matrix.diagonal_apply, hf.eq_iff]

end

theorem push_outer [Fintype ι] (M : Matrix κ ι R) (v : ι → R) :
    (outer v).push M = outer (M *ᵥ v) := by
  apply mat_injective
  rw [mat_push, mat_outer, mat_outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem push_one [Finite ι] [DecidableEq ι] (A : Herm ι R) : A.push 1 = A := by
  let := Fintype.ofFinite ι
  apply mat_injective
  simp

theorem push_zero_matrix [Finite ι] (A : Herm ι R) : A.push (0 : Matrix κ ι R) = 0 := by
  let := Fintype.ofFinite ι
  apply mat_injective
  simp

theorem push_push [Finite ι] [Fintype κ] (A : Herm ι R) (M : Matrix κ ι R) (N : Matrix σ κ R) :
    (A.push M).push N = A.push (N*M) := by
  let := Fintype.ofFinite ι
  apply mat_injective
  simp [Matrix.mul_assoc]

theorem res_push [Finite ι] (A : Herm ι R) (M : Matrix κ ι R) (f : σ → κ) :
    (A.push M).res f = A.push (M.submatrix f id) := by
  let := Fintype.ofFinite ι
  apply mat_injective
  rw [mat_res, mat_push, mat_push]
  rfl

theorem res_eq_push [Finite ι] [DecidableEq ι] (A : Herm ι R) (f : κ → ι) :
    A.res f = A.push ((1 : Matrix ι ι R).submatrix f id) := by
  rw [← res_push, push_one]

theorem quad_push [Finite ι] [Fintype κ] (A : Herm ι R) (M : Matrix κ ι R) (v : κ → R) :
    (A.push M).quad v = A.quad (Mᴴ *ᵥ v) := by
  let := Fintype.ofFinite ι
  rw [quad_eq, quad_eq, mat_push, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

theorem quad_zero_vec [Finite ι] (A : Herm ι R) : A.quad 0 = 0 := by
  let := Fintype.ofFinite ι
  simp [quad_eq]

theorem quad_neg_vec [Finite ι] (A : Herm ι R) (v : ι → R) : A.quad (-v) = A.quad v := by
  let := Fintype.ofFinite ι
  simp [quad_eq, Matrix.mulVec_neg]

theorem quad_single [Finite ι] [DecidableEq ι] (A : Herm ι R) (i : ι) :
    A.quad (Pi.single i 1) = A i i := by
  let := Fintype.ofFinite ι
  simp [quad_eq]

theorem star_quad [Finite ι] (A : Herm ι R) (v : ι → R) : star (A.quad v) = A.quad v := by
  let := Fintype.ofFinite ι
  rw [quad_eq, ← Matrix.star_dotProduct_star, Matrix.star_mulVec, conjTranspose_mat, star_star,
    Matrix.dotProduct_mulVec]

theorem quad_one [Fintype ι] (v : ι → R) : (1 : Herm ι R).quad v = star v ⬝ᵥ v := by
  classical
  simp [quad_eq]

theorem quad_outer [Fintype ι] (u v : ι → R) :
    (outer u).quad v = star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
  rw [quad_eq, mat_outer, Matrix.vecMulVec_mulVec, dotProduct_smul,
    ← Matrix.star_dotProduct_star, star_star]
  rfl

theorem trace_outer [Fintype ι] (v : ι → R) : (outer v).trace = v ⬝ᵥ star v := by
  rw [trace_eq, mat_outer, Matrix.trace_vecMulVec]

theorem trace_one [Finite ι] : (1 : Herm ι R).trace = Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  simp [trace_eq, Nat.card_eq_fintype_card]

theorem trace_diag [TrivialStar R] [Fintype ι] (d : ι → R) :
    (diag d).trace = ∑ i, d i := by classical simp [trace_eq]

theorem outer_smul [CommMonoid S] [Star S] [TrivialStar S] [MulAction S R] [StarModule S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (c : S) (v : ι → R) :
    outer (c • v) = (c^2) • outer v := by
  ext
  simp [outer_apply, smul_mul_assoc, mul_smul_comm, pow_two, mul_smul]
  rfl

end

section
variable [CommRing R] [StarRing R] (T) [Ring T] [StarRing T] [Algebra R T] [StarModule R T]

theorem cast_zero : cast T (0 : Herm ι R) = 0 :=
  map_zero (castAdd T)

theorem cast_add (A B : Herm ι R) :
    cast T (A+B) = cast T A + cast T B :=
  map_add (castAdd T) A B

theorem cast_neg (A : Herm ι R) :
    cast T (-A) = -cast T A :=
  map_neg (castAdd T) A

theorem cast_sub (A B : Herm ι R) :
    cast T (A-B) = cast T A - cast T B :=
  map_sub (castAdd T) A B

theorem cast_sum {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    cast T (∑ i ∈ s, f i) = ∑ i ∈ s, cast T (f i) :=
  map_sum (castAdd T) f s

section
variable [Semiring S] [Star S] [TrivialStar S] [Module S R] [Module S T] [StarModule S R]
  [StarModule S T] [IsScalarTower S R T]

theorem cast_smul (c : S) (A : Herm ι R) :
    cast T (c • A) = c • cast T A := by ext; simp [Algebra.algebraMap_eq_smul_one, smul_assoc]

variable (S)
def castLinear : Herm ι R →ₗ[S] Herm ι T where
  __ := castAdd T
  map_smul' := cast_smul T

@[simp] theorem castLinear_apply (A : Herm ι R) :
    castLinear S T A = cast T A := rfl

end

theorem cast_one : (1 : Herm ι R).cast T = 1 := by
  classical
  ext i j; by_cases h : i = j <;> simp [h]

theorem cast_res (A : Herm ι R) (f : κ → ι) :
    (A.res f).cast T = (A.cast T).res f := rfl

theorem cast_outer (v : ι → R) :
    (outer v).cast T = outer (algebraMap R T ∘ v) := by
  ext
  rw [cast_apply, outer_apply, outer_apply, map_mul, algebraMap_star_comm]
  rfl

theorem cast_diag [TrivialStar R] [TrivialStar T] (d : ι → R) :
    (diag d).cast T = diag (algebraMap R T ∘ d) := by
  classical
  ext i j; by_cases h : i = j <;> simp [h]

theorem cast_cast (S : Type*) [CommRing S] [StarRing S] [Algebra R S] [Algebra S T]
    [StarModule R S] [StarModule S T] [IsScalarTower R S T] (A : Herm ι R) :
    (A.cast S).cast T = A.cast T :=
  ext fun _ _ => (IsScalarTower.algebraMap_apply R S T _).symm

theorem cast_injective [FaithfulSMul R T] : Function.Injective (cast T : Herm ι R → _) :=
  fun _ _ h => ext fun i j => FaithfulSMul.algebraMap_injective R T (congrArg (fun A => A.mat i j) h)

variable [Finite ι]

theorem trace_cast (A : Herm ι R) : (A.cast T).trace = algebraMap R T A.trace := by
  let := Fintype.ofFinite ι
  simp [trace_eq, Matrix.trace]

theorem cast_push (A : Herm ι R) (M : Matrix κ ι R) :
    (A.push M).cast T = (A.cast T).push (M.map (algebraMap R T)) := by
  let := Fintype.ofFinite ι
  ext
  simp [Matrix.mul_apply, algebraMap_star_comm]

theorem quad_cast (A : Herm ι R) (v : ι → R) :
    (A.cast T).quad (algebraMap R T ∘ v) = algebraMap R T (A.quad v) := by
  let := Fintype.ofFinite ι
  simp [quad_eq, Matrix.mulVec, dotProduct, algebraMap_star_comm]

end

section
variable [CommRing R] [StarRing R]

theorem trace_mul_outer [Fintype ι] (A : Herm ι R) (v : ι → R) :
    (A.mat * (outer v).mat).trace = A.quad v := by
  rw [mat_outer, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, quad_eq]

theorem quad_smul_vec [Finite ι] (A : Herm ι R) (c : R) (v : ι → R) :
    A.quad (c • v) = star c * c * A.quad v := by
  let := Fintype.ofFinite ι
  rw [quad_eq, quad_eq, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, ← mul_smul]
  rfl

variable [TrivialStar R]

theorem cast_smul_algebraMap (S : Type*) [CommRing S] [StarRing S] [TrivialStar S] [Algebra R S]
    [StarModule R S] (c : R) (A : Herm ι R) :
    (c • A).cast S = algebraMap R S c • A.cast S := by
  ext
  rw [cast_apply, smul_apply, smul_apply, smul_eq_mul, map_mul]
  rfl

theorem push_diag [Fintype ι] (M : Matrix κ ι R) (d : ι → R) :
    (diag d).push M = ∑ i, d i • outer (M.col i) := by
  classical
  ext j k
  rw [mat_push, mat_diag, Matrix.mul_apply, mat_sum, Matrix.sum_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, smul_apply, outer_apply, Matrix.col_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm _ (d i), mul_assoc]

theorem diag_eq_sum [Fintype ι] [DecidableEq ι] (d : ι → R) :
    diag d = ∑ i, d i • outer (Pi.single i 1) := by
  rw [← push_one (diag d), push_diag]
  have e (i : ι) : (1 : Matrix ι ι R).col i = Pi.single i 1 := by
    ext; simp [Matrix.one_apply, Pi.single_apply]
  simp only [e]

theorem quad_diag [Fintype ι] (d v : ι → R) :
    (diag d).quad v = ∑ i, d i * v i ^ 2 := by
  classical
  rw [quad_eq, mat_diag, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by
    simp [Matrix.mulVec_diagonal]
    rw [pow_two, mul_left_comm]

theorem diag_injective : Function.Injective (diag : (ι → R) → _) :=
  fun _ _ h => funext fun i => by simpa only [diag_diag] using congrArg (fun A => A.mat i i) h

end
end OAI.NumberTheory.BSD.Herm
