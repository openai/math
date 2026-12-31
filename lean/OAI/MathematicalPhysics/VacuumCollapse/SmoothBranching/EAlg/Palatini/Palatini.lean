module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Densitized inverse metric and Palatini variables

The affine variable `A` is Christoffel with a trace adjustment. The negative
Ricci tensor has the form `-div A + quad A A`. Meanwhile metric compatibility
is `∂h + mom h A = 0`, where `h` is the densitized inverse metric. The identity
`pair3 (mom h A) T = 2 * pair h (quad A T)` is the key variational symmetry.

This file develops the coefficients of these operators as arrays and proves
the algebraic identities, including over commutative real algebras. For the
geometric identities see `PalatiniGeom`. Besides use in the Einstein operator,
we'll use these formulas for the quartic calculation in Hl.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped TensorRing.Gen

/-! ### Applying coefficient arrays

Explicit real arrays for linear and bilinear expressions. This aids use e.g. in
Taylor coefficients, over dual numbers, on modes and plane-wave integrals.
-/

section

variable {I J K S : Type} [Fintype I] [Fintype J] {R : Type}

def lin₀ [AddCommMonoid R] [Module ℝ R] (L : I → ℝ) (x : I → R) : R :=
  ∑ i, L i • x i

def lin [AddCommMonoid R] [Module ℝ R] (L : K → I → ℝ) (x : I → R) : K → R :=
  fun k => lin₀ (L k) x

def bil₀ [AddCommMonoid R] [Module ℝ R] [Mul R] (B : I × J → ℝ)
    (x : I → R) (y : J → R) : R :=
  lin₀ B fun p => x p.1 * y p.2

def bil [AddCommMonoid R] [Module ℝ R] [Mul R] (B : K → I × J → ℝ)
    (x : I → R) (y : J → R) : K → R :=
  fun k => bil₀ (B k) x y

section

variable [AddCommGroup R] [Module ℝ R]

theorem lin_apply (L : K → I → ℝ) (x : I → R) (k : K) :
    lin L x k = lin₀ (L k) x := rfl

def sel (i : S) : S → ℝ := by
  classical
  exact fun j => if i = j then 1 else 0

theorem lin₀_sel (i : I) (x : I → R) : lin₀ (sel i) x = x i := by
  classical
  simp [lin₀, sel, ite_smul]

theorem lin₀_add_left (A B : I → ℝ) (x : I → R) :
    lin₀ (A + B) x = lin₀ A x + lin₀ B x := by
  simp only [lin₀, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lin₀_sub_left (A B : I → ℝ) (x : I → R) :
    lin₀ (A - B) x = lin₀ A x - lin₀ B x := by
  simp only [lin₀, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem lin₀_smul_left (r : ℝ) (A : I → ℝ) (x : I → R) :
    lin₀ (r • A) x = r • lin₀ A x := by
  simp only [lin₀, Pi.smul_apply, smul_assoc, Finset.smul_sum]

theorem lin₀_sum_left (A : S → I → ℝ) (s : Finset S) (x : I → R) :
    lin₀ (∑ j ∈ s, A j) x = ∑ j ∈ s, lin₀ (A j) x := by
  simp only [lin₀, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem lin₀_add (A : I → ℝ) (x y : I → R) :
    lin₀ A (x + y) = lin₀ A x + lin₀ A y := by
  simp only [lin₀, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem lin₀_smul [Monoid S] [DistribMulAction S R] [SMulCommClass ℝ S R]
    (A : I → ℝ) (r : S) (x : I → R) : lin₀ A (r • x) = r • lin₀ A x := by
  simp only [lin₀, Pi.smul_apply, smul_comm _ r, Finset.smul_sum]

theorem lin₀_zero (L : I → ℝ) : lin₀ L (0 : I → R) = 0 := by
  simp only [lin₀, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

theorem lin₀_neg (L : I → ℝ) (x : I → R) : lin₀ L (-x) = -lin₀ L x := by
  simp only [lin₀, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem lin₀_sum (L : I → ℝ) (s : Finset S) (x : S → I → R) :
    lin₀ L (∑ j ∈ s, x j) = ∑ j ∈ s, lin₀ L (x j) := by
  simp only [lin₀, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem lin_add (L : K → I → ℝ) (x y : I → R) :
    lin L (x + y) = lin L x + lin L y :=
  funext fun k => lin₀_add (L k) x y

theorem lin_smul [Monoid S] [DistribMulAction S R] [SMulCommClass ℝ S R]
    (L : K → I → ℝ) (r : S) (x : I → R) : lin L (r • x) = r • lin L x :=
  funext fun k => lin₀_smul (L k) r x

theorem lin_neg (L : K → I → ℝ) (x : I → R) : lin L (-x) = -lin L x :=
  funext fun k => lin₀_neg (L k) x

theorem lin_zero (L : K → I → ℝ) : lin L (0 : I → R) = 0 :=
  funext fun k => lin₀_zero (R := R) (L k)

theorem lin_sum (L : K → I → ℝ) (s : Finset S) (x : S → I → R) :
    lin L (∑ j ∈ s, x j) = ∑ j ∈ s, lin L (x j) := by
  funext k
  simp only [lin_apply, lin₀_sum, Finset.sum_apply]

end

section

variable [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

def lin₀L (L : I → ℝ) : (I → R) →L[ℝ] R :=
  LinearMap.toContinuousLinearMap
    { toFun := lin₀ L, map_add' := lin₀_add L,
      map_smul' := lin₀_smul L }

def linL (L : K → I → ℝ) : (I → R) →L[ℝ] (K → R) :=
  LinearMap.toContinuousLinearMap
    { toFun := lin L, map_add' := lin_add L,
      map_smul' := lin_smul L }

theorem lin₀L_apply (L : I → ℝ) (x : I → R) : lin₀L L x = lin₀ L x := rfl

theorem linL_apply (L : K → I → ℝ) (x : I → R) : linL L x = lin L x := rfl

end

section

variable [CommRing R] [Algebra ℝ R]

theorem bil_apply (B : K → I × J → ℝ) (x : I → R) (y : J → R) (k : K) :
    bil B x y k = bil₀ (B k) x y := rfl

theorem bil₀_add_left (B : I × J → ℝ) (x x' : I → R) (y : J → R) :
    bil₀ B (x + x') y = bil₀ B x y + bil₀ B x' y := by
  simp only [bil₀, lin₀, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

theorem bil₀_add_right (B : I × J → ℝ) (x : I → R) (y y' : J → R) :
    bil₀ B x (y + y') = bil₀ B x y + bil₀ B x y' := by
  simp only [bil₀, lin₀, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

theorem bil_add_left (B : K → I × J → ℝ) (x x' : I → R) (y : J → R) :
    bil B (x + x') y = bil B x y + bil B x' y := by
  funext k
  exact bil₀_add_left (B k) x x' y

theorem bil_add_right (B : K → I × J → ℝ) (x : I → R) (y y' : J → R) :
    bil B x (y + y') = bil B x y + bil B x y' := by
  funext k
  exact bil₀_add_right (B k) x y y'

theorem bil₀_neg_left (B : I × J → ℝ) (x : I → R) (y : J → R) :
    bil₀ B (-x) y = -bil₀ B x y := by
  simp only [bil₀, lin₀, Pi.neg_apply, neg_mul, smul_neg, Finset.sum_neg_distrib]

theorem bil₀_neg_right (B : I × J → ℝ) (x : I → R) (y : J → R) :
    bil₀ B x (-y) = -bil₀ B x y := by
  simp only [bil₀, lin₀, Pi.neg_apply, mul_neg, smul_neg, Finset.sum_neg_distrib]

theorem bil_neg_left (B : K → I × J → ℝ) (x : I → R) (y : J → R) :
    bil B (-x) y = -bil B x y := by
  funext k
  exact bil₀_neg_left (B k) x y

theorem bil_neg_right (B : K → I × J → ℝ) (x : I → R) (y : J → R) :
    bil B x (-y) = -bil B x y := by
  funext k
  exact bil₀_neg_right (B k) x y

theorem bil₀_zero_left (B : I × J → ℝ) (y : J → R) :
    bil₀ B 0 y = 0 := by
  simp only [bil₀, lin₀, Pi.zero_apply, zero_mul, smul_zero, Finset.sum_const_zero]

theorem bil₀_zero_right (B : I × J → ℝ) (x : I → R) :
    bil₀ B x 0 = 0 := by
  simp only [bil₀, lin₀, Pi.zero_apply, mul_zero, smul_zero, Finset.sum_const_zero]

theorem bil_zero_left (B : K → I × J → ℝ) (y : J → R) :
    bil B 0 y = 0 := by
  funext k
  exact bil₀_zero_left (B k) y

theorem bil_zero_right (B : K → I × J → ℝ) (x : I → R) :
    bil B x 0 = 0 := by
  funext k
  exact bil₀_zero_right (B k) x

variable [Monoid S] [DistribMulAction S R] [SMulCommClass ℝ S R]

theorem bil₀_smul_left [IsScalarTower S R R]
    (B : I × J → ℝ) (a : S) (x : I → R) (y : J → R) :
    bil₀ B (a • x) y = a • bil₀ B x y := by
  simp only [bil₀, lin₀, Pi.smul_apply, smul_mul_assoc, smul_comm _ a, Finset.smul_sum]

theorem bil₀_smul_right [SMulCommClass S R R]
    (B : I × J → ℝ) (a : S) (x : I → R) (y : J → R) :
    bil₀ B x (a • y) = a • bil₀ B x y := by
  simp only [bil₀, lin₀, Pi.smul_apply, mul_smul_comm, smul_comm _ a, Finset.smul_sum]

theorem bil_smul_left [IsScalarTower S R R]
    (B : K → I × J → ℝ) (a : S) (x : I → R) (y : J → R) :
    bil B (a • x) y = a • bil B x y := by
  funext k
  exact bil₀_smul_left (B k) a x y

theorem bil_smul_right [SMulCommClass S R R]
    (B : K → I × J → ℝ) (a : S) (x : I → R) (y : J → R) :
    bil B x (a • y) = a • bil B x y := by
  funext k
  exact bil₀_smul_right (B k) a x y

end

end

/-! ### Palatini quadratic operators -/

abbrev ConnIx := Ix × SymIx
abbrev Conn (E : Type) := ConnIx → E

def slice {R : Type} (A : Conn R) (k : Ix) : Ten R := fun s => A (k, s)

/-- Pairing, counting off-diagonal entries twice. -/
def pair {R : Type} [AddCommMonoid R] [Mul R] (x y : Ten R) : R :=
  ∑ i : Ix, ∑ j : Ix, x (ix i j) * y (ix i j)

/-- Three-index pairing. -/
def pair3 {R : Type} [AddCommMonoid R] [Mul R] (x y : Conn R) : R :=
  ∑ k : Ix, pair (slice x k) (slice y k)

def delta {R : Type} [Zero R] [One R] (i j : Ix) : R :=
  if i = j then 1 else 0

/-- The real coefficients of `quad`. -/
def quadCoeff : SymIx → ConnIx × ConnIx → ℝ :=
  let q (i j : Ix) : ConnIx × ConnIx → ℝ :=
    (∑ k : Ix, ∑ l : Ix, sel ((k, ix i l), (l, ix j k))) -
      (1/3 : ℝ) • ∑ k : Ix, ∑ l : Ix, sel ((k, ix i k), (l, ix j l))
  pack (fun i j => (1/2 : ℝ) • (q i j + q j i)) fun i j => by rw [add_comm]

/-- The real coefficients of `mom`. -/
def momCoeff : ConnIx → SymIx × ConnIx → ℝ :=
  fun (k, s) =>
    let p (i j : Ix) : SymIx × ConnIx → ℝ :=
      (∑ l : Ix, sel (ix i l, j, ix l k)) -
        (1/3 : ℝ) • (delta k j : ℝ) •
          (∑ l : Ix, ∑ m : Ix, sel (ix i l, m, ix l m))
    pack (fun i j => p i j + p j i) (fun _ _ => add_comm _ _) s

variable {R : Type} [CommRing R] [Algebra ℝ R]

/-- Negative symmetric Ricci is divergence of $-A$ plus $\operatorname{quad}(A,A)$. -/
abbrev quad (A T : Conn R) : Ten R := bil quadCoeff A T

/-- Compatibility is $D h + \operatorname{mom}(h,A) = 0$. -/
abbrev mom (h : Ten R) (A : Conn R) : Conn R := bil momCoeff h A

def traceA {R : Type} [AddCommMonoid R] (A : Conn R) (i : Ix) : R :=
  ∑ k : Ix, A (k, ix i k)

theorem quad_ix (A T : Conn R) (i j : Ix) :
    quad A T (ix i j) =
      (1/2 : ℝ) • (∑ k : Ix, ∑ l : Ix,
        (A (k, ix i l) * T (l, ix j k) + T (k, ix i l) * A (l, ix j k))) -
      (1/6 : ℝ) • (traceA A i * traceA T j + traceA T i * traceA A j) := by
  simp only [quad, bil, bil₀, quadCoeff]
  rw [pack_ix]
  simp only [lin₀_add_left, lin₀_sub_left, lin₀_smul_left, lin₀_sum_left, lin₀_sel, traceA]
  tensor_ring over ℝ

private theorem delta_smul (i j : Ix) (x : R) :
    (delta i j : ℝ) • x = delta i j * x := by
  by_cases h : i = j <;> simp [delta, h]

theorem mom_ix (h : Ten R) (A : Conn R) (k i j : Ix) :
    mom h A (k, ix i j) =
      (∑ l : Ix, (h (ix i l) * A (j, ix l k) + h (ix j l) * A (i, ix l k))) -
      (1/3 : ℝ) • (∑ l : Ix,
        (delta k j * h (ix i l) + delta k i * h (ix j l)) * traceA A l) := by
  simp only [mom, bil, bil₀, momCoeff]
  rw [pack_ix]
  simp only [lin₀_add_left, lin₀_sub_left, lin₀_smul_left, lin₀_sum_left, lin₀_sel, traceA]
  simp only [delta_smul]
  tensor_ring over ℝ

theorem conn_symm {R : Type} (A : Conn R) (k i j : Ix) :
    A (k, ix i j) = A (k, ix j i) := by rw [ix_swap]

theorem pair_mom (h : Ten R) (A T : Conn R) :
    pair3 (mom h A) T = 2 * pair h (quad A T) := by
  simp only [pair3, pair, slice, mom_ix, quad_ix, delta, traceA]
  tensor_ring over ℝ [apply_ix_swap h, conn_symm A, conn_symm T]

theorem quad_symm (A T : Conn R) : quad A T = quad T A := by
  apply ten_ext
  intro i j
  rw [quad_ix, quad_ix]
  tensor_ring over ℝ

/-! ### The connection substitution -/

def affCoeff : ConnIx → ConnIx → ℝ :=
  fun (k, s) =>
    let d (i j : Ix) : ConnIx → ℝ := (delta k i : ℝ) • ∑ l : Ix, sel (l, ix j l)
    sel (k, s) - (1/2 : ℝ) • pack (fun i j => d i j + d j i) (fun _ _ => add_comm _ _) s

/-- Affine variable from Christoffel symbol. -/
abbrev aff (Γ : Conn R) : Conn R := lin affCoeff Γ

theorem aff_ix (Γ : Conn R) (k i j : Ix) :
    aff Γ (k, ix i j) =
      Γ (k, ix i j) -
        (1/2 : ℝ) • (delta k i * traceA Γ j + delta k j * traceA Γ i) := by
  simp only [aff, lin, affCoeff]
  rw [pack_ix]
  simp only [lin₀_add_left, lin₀_sub_left, lin₀_smul_left, lin₀_sum_left, lin₀_sel]
  simp only [delta_smul, traceA]

theorem traceA_aff (Γ : Conn R) (i : Ix) :
    traceA (aff Γ) i = -((3/2 : ℝ) • traceA Γ i) := by
  simp only [traceA, aff_ix, delta, ↓reduceIte]
  tensor_ring! over ℝ

theorem mom_aff (h : Ten R) (Γ : Conn R) (k i j : Ix) :
    mom h (aff Γ) (k, ix i j) =
      (∑ l : Ix, (h (ix i l) * Γ (j, ix l k) + h (ix j l) * Γ (i, ix l k))) -
      h (ix i j) * traceA Γ k := by
  simp only [mom_ix, traceA_aff, aff_ix, delta]
  tensor_ring over ℝ [apply_ix_swap h]

theorem quad_self (A : Conn R) (i j : Ix) :
    quad A A (ix i j) =
      (∑ k : Ix, ∑ l : Ix, A (k, ix i l) * A (l, ix j k)) -
      (1/3 : ℝ) • (traceA A i * traceA A j) := by
  rw [quad_ix]
  tensor_ring over ℝ

theorem quad_aff (Γ : Conn R) (i j : Ix) :
    quad (aff Γ) (aff Γ) (ix i j) =
      (∑ k : Ix, ∑ l : Ix, Γ (k, ix i l) * Γ (l, ix j k)) -
      ∑ k : Ix, traceA Γ k * Γ (k, ix i j) := by
  simp only [quad_self, traceA_aff, aff_ix]
  simp only [delta, traceA]
  tensor_ring! over ℝ [conn_symm Γ]

/-! ### Pairings in coefficient form -/

def pairCoeff : SymIx × SymIx → ℝ :=
  ∑ i : Ix, ∑ j : Ix, sel (ix i j, ix i j)

def pair3Coeff : ConnIx × ConnIx → ℝ :=
  ∑ k : Ix, ∑ i : Ix, ∑ j : Ix, sel ((k, ix i j), k, ix i j)

theorem pair_eq (x y : Ten R) : pair x y = bil₀ pairCoeff x y := by
  simp only [pair, bil₀, pairCoeff, lin₀_sum_left, lin₀_sel]

theorem pair3_eq (x y : Conn R) : pair3 x y = bil₀ pair3Coeff x y := by
  simp only [pair3, pair, slice, bil₀, pair3Coeff, lin₀_sum_left, lin₀_sel]

theorem pair_symm {R : Type} [CommRing R] (x y : Ten R) : pair x y = pair y x := by
  simp only [pair]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair3_symm {R : Type} [CommRing R] (x y : Conn R) : pair3 x y = pair3 y x :=
  Finset.sum_congr rfl fun k _ => pair_symm (slice x k) (slice y k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini
