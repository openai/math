module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Terms

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three

/-- A Poisson bracket on a commutative ring. -/
class Poisson (R : Type*) [CommRing R] where
  pb : R → R → R
  pb_add (x y z : R) : pb x (y + z) = pb x y + pb x z
  add_pb (x y z : R) : pb (x + y) z = pb x z + pb y z
  pb_self (x : R) : pb x x = 0
  pb_mul (x y z : R) : pb x (y * z) = pb x y * z + y * pb x z
  jacobi (x y z : R) : pb x (pb y z) = pb (pb x y) z + pb y (pb x z)

export Poisson (pb)

namespace Poisson

/-- View a Poisson ring as a Lie ring. -/
def AsLie (R : Type*) := R

variable {R : Type*}

instance [AddCommGroup R] : AddCommGroup (AsLie R) :=
  inferInstanceAs (AddCommGroup R)

instance [AddCommGroup R] {K : Type*} [Semiring K] [Module K R] : Module K (AsLie R) :=
  inferInstanceAs (Module K R)

def toLie [AddCommGroup R] : R ≃+ AsLie R :=
  AddEquiv.refl R

def ofLie [AddCommGroup R] : AsLie R ≃+ R :=
  toLie.symm

@[simp] lemma ofLie_toLie [AddCommGroup R] (x : R) : ofLie (toLie x) = x := rfl

@[simp] lemma toLie_ofLie [AddCommGroup R] (x : AsLie R) : toLie (ofLie x) = x := rfl

variable [CommRing R] [Poisson R]

instance : LieRing (AsLie R) where
  bracket x y := toLie (pb (ofLie x) (ofLie y))
  add_lie x y z := add_pb (ofLie x) (ofLie y) (ofLie z)
  lie_add x y z := pb_add (ofLie x) (ofLie y) (ofLie z)
  lie_self x := pb_self (ofLie x)
  leibniz_lie x y z := jacobi (ofLie x) (ofLie y) (ofLie z)

lemma bracket_toLie (x y : R) : ⁅toLie x, toLie y⁆ = toLie (pb x y) := rfl

lemma ofLie_bracket (x y : AsLie R) : ofLie ⁅x, y⁆ = pb (ofLie x) (ofLie y) := rfl

lemma pb_skew (x y : R) : -pb y x = pb x y := lie_skew (toLie x) (toLie y)

@[simp] lemma pb_zero (x : R) : pb x 0 = 0 := lie_zero (M := AsLie R) (toLie x)

@[simp] lemma zero_pb (x : R) : pb 0 x = 0 := zero_lie (L := AsLie R) (toLie x)

lemma mul_pb (x y z : R) : pb (x * y) z = x * pb y z + pb x z * y := by
  rw [← pb_skew, pb_mul, neg_add_rev, ← mul_neg, ← neg_mul, pb_skew, pb_skew]

def pbHom (x : R) : R →+ R where
  toFun y := pb x y
  map_add' := pb_add _
  map_zero' := pb_zero _

lemma pb_smul [Module ℚ R] (x : R) (t : ℚ) (y : R) :
    pb x (t • y) = t • pb x y :=
  map_rat_smul (pbHom x) _ _

instance [Module ℚ R] : LieAlgebra ℚ (AsLie R) where
  lie_smul t x y := pb_smul (ofLie x) t (ofLie y)

lemma smul_pb [Module ℚ R] (t : ℚ) (x y : R) :
    pb (t • x) y = t • pb x y :=
  smul_lie t (toLie x) (toLie y)

def pbLinear [Module ℚ R] : R →ₗ[ℚ] Module.End ℚ R :=
  LinearMap.mk₂ ℚ pb add_pb smul_pb pb_add (fun t x y => pb_smul x t y)

lemma pb_neg (x y : R) : pb x (-y) = -pb x y :=
  lie_neg (toLie x) (toLie y)

lemma neg_pb (x y : R) : pb (-x) y = -pb x y :=
  neg_lie (toLie x) (toLie y)

lemma pb_sub (x y z : R) : pb x (y - z) = pb x y - pb x z :=
  lie_sub (toLie x) (toLie y) (toLie z)

lemma sub_pb (x y z : R) : pb (x - y) z = pb x z - pb y z :=
  sub_lie (toLie x) (toLie y) (toLie z)

variable {ι : Type*}

lemma pb_sum (x : R) (s : Finset ι) (f : ι → R) :
    pb x (∑ i ∈ s, f i) = ∑ i ∈ s, pb x (f i) :=
  map_sum (pbHom x) _ _

lemma sum_pb (s : Finset ι) (f : ι → R) (y : R) :
    pb (∑ i ∈ s, f i) y = ∑ i ∈ s, pb (f i) y :=
  sum_lie s (fun i => toLie (f i)) (toLie y)

@[simp] lemma pb_one (x : R) : pb x 1 = 0 := by
  have h := pb_mul x 1 1
  rwa [one_mul, one_mul, mul_one, left_eq_add] at h

@[simp] lemma one_pb (x : R) : pb 1 x = 0 := by rw [← pb_skew, pb_one, neg_zero]

private def pbLog (x : R) : Rˣ →* Multiplicative R where
  toFun u := Multiplicative.ofAdd (↑u⁻¹ * pb x u)
  map_one' := by simp
  map_mul' u v := by
    change _ * pb x _ = ↑u⁻¹ * pb x u + ↑v⁻¹ * pb x v
    rw [Units.val_mul, pb_mul, mul_add, mul_inv, Units.val_mul,
      mul_comm (pb x _), mul_assoc, Units.inv_mul_cancel_left,
      mul_comm (↑u⁻¹ : R) (↑v⁻¹ : R), mul_assoc, Units.inv_mul_cancel_left]

lemma pb_zpow (x : R) (u : Rˣ) (n : ℤ) :
    pb x ↑(u ^ n) = ↑(u ^ n) * (n • (↑u⁻¹ * pb x u)) := by
  have h : (↑(u ^ n)⁻¹ : R) * pb x ↑(u ^ n) = n • (↑u⁻¹ * pb x u) :=
    map_zpow (pbLog x) u n
  rw [← h, Units.mul_inv_cancel_left]

lemma zpow_pb (u : Rˣ) (n : ℤ) (y : R) :
    pb ↑(u ^ n) y = ↑(u ^ n) * (n • (↑u⁻¹ * pb (u : R) y)) := by
  rw [← pb_skew, pb_zpow, ← mul_neg, ← smul_neg, ← mul_neg, pb_skew]

variable {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Poisson (A i)]

instance : Poisson (∀ i, A i) where
  pb x y i := pb (x i) (y i)
  pb_add _ _ _ := funext fun _ => pb_add ..
  add_pb _ _ _ := funext fun _ => add_pb ..
  pb_self _ := funext fun _ => pb_self ..
  pb_mul _ _ _ := funext fun _ => pb_mul ..
  jacobi _ _ _ := funext fun _ => jacobi ..

lemma pb_apply (x y : ∀ i, A i) (i : ι) : pb x y i = pb (x i) (y i) := rfl

end Poisson
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Truncated BCH series and adjoint exponentials with Poisson bracket
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Poisson

variable {R : Type*} [CommRing R] [Poisson R]

def pbNest (n : ℕ) (x : Fin n → R) : R :=
  BCH.nest (L := AsLie R) n x

@[simp] lemma pbNest_zero (x : Fin 0 → R) : pbNest 0 x = 0 := rfl

@[simp] lemma pbNest_one (x : Fin 1 → R) : pbNest 1 x = x 0 := rfl

lemma pbNest_succ {n} (hn : 0 < n) (x : Fin (n + 1) → R) :
    pbNest (n + 1) x = pb (x 0) (pbNest n (Fin.tail x)) :=
  BCH.nest_succ (L := AsLie R) hn x

variable [Module ℚ R]

def pbIter (n : ℕ) (x y : R) := (pbLinear x ^ n) y

@[simp] lemma pbIter_zero (x y : R) : pbIter 0 x y = y := rfl

lemma pbIter_succ (n : ℕ) (x y : R) :
    pbIter (n + 1) x y = pb x (pbIter n x y) := by
  rw [pbIter, pow_succ']
  rfl

def pbTerm (n : ℕ) (xs : List R) : R :=
  BCH.term (L := AsLie R) n xs

/-- Degrees ≤ k. -/
def pbTrunc (k : ℕ) (xs : List R) : R :=
  BCH.trunc (L := AsLie R) k xs

/-- Powers < n. -/
def pbExp (n : ℕ) (x y : R) :=
  BCH.cut n (pbLinear x) y

lemma pbExp_def (n : ℕ) (x y : R) :
    pbExp n x y = ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ • pbIter i x y := rfl

lemma pbTerm_def (n : ℕ) (xs : List R) :
    pbTerm n xs = ∑ i : Fin n → Fin xs.length, BCH.coeff i • pbNest n (xs.get ∘ i) := rfl

@[simp] lemma pbTerm_zero (xs : List R) : pbTerm 0 xs = 0 :=
  BCH.term_zero (L := AsLie R) _

@[simp] lemma pbTerm_one (xs : List R) : pbTerm 1 xs = xs.sum :=
  BCH.term_one (L := AsLie R) _

lemma pbTrunc_def (k : ℕ) (xs : List R) :
    pbTrunc k xs = ∑ n ∈ Finset.range (k + 1), pbTerm n xs := rfl

lemma pbTrunc_succ (k : ℕ) (xs : List R) :
    pbTrunc (k + 1) xs = pbTrunc k xs + pbTerm (k + 1) xs :=
  BCH.trunc_succ (L := AsLie R) k xs

lemma pbExp_zero {n : ℕ} (hn : 0 < n) (y : R) : pbExp n 0 y = y := by
  unfold pbExp
  apply BCH.cut_fixed _ hn
  exact zero_pb y

end OAI.MathematicalPhysics.NewtonianGravity.Three
