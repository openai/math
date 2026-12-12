module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Prod

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Vector with `n` lanes of signals on label set `E`. -/
abbrev Sig (n : ℕ) (E R : Type) := Fin n → E → R

variable {n : ℕ} {E R S : Type}

/-- Re-index the vector, at label `e`, by moving each lane index `j` to `π e j`. -/
def scramble (π : E → Equiv.Perm (Fin n)) (x : Sig n E R) : Sig n E R :=
  fun i e ↦ x ((π e).symm i) e

theorem scramble_apply (π : E → Equiv.Perm (Fin n)) (x : Sig n E R)
    (i : Fin n) (e : E) :
    scramble π x i e = x ((π e).symm i) e := rfl

variable [CommRing R] [CommRing S]

/-- Pointwise homomorphism of vectors. -/
def sigMap (f : R →+* S) : Sig n E R →+* Sig n E S :=
  (f.compLeft E).compLeft (Fin n)

@[simp]
theorem sigMap_apply (f : R →+* S) (x : Sig n E R) (i : Fin n) (e : E) :
    sigMap f x i e = f (x i e) := rfl

variable (π : E → Equiv.Perm (Fin n))

theorem sigMap_scramble (f : R →+* S) (x : Sig n E R) :
    sigMap f (scramble π x) = scramble π (sigMap f x) := rfl

variable (R) in
/-- The controller signal for incidence of output `i` and input `j`. -/
def permEntry (i j : Fin n) : E → R :=
  fun e ↦ if j = (π e).symm i then 1 else 0

theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]

variable (R)

theorem sum_permEntry (i : Fin n) :
    ∑ j, permEntry R π i j = 1 := by
  funext e
  simp [permEntry]

theorem permEntry_inv (i j : Fin n) :
    permEntry R π⁻¹ i j = permEntry R π j i := by
  funext e
  change (if j = π e i then (1 : R) else 0) = if i = (π e).symm j then 1 else 0
  simp only [Equiv.eq_symm_apply]
  simp only [eq_comm]

theorem permEntry_mul (i j l : Fin n) :
    permEntry R π i j * permEntry R π i l =
      if j = l then permEntry R π i j else 0 := by
  funext e
  rw [ite_apply]
  by_cases h : j = (π e).symm i
  · simp [permEntry, h, eq_comm]
  · simp [permEntry, h]

variable {R}
variable (φ : (E → R) →+* S)

private theorem proj_row (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π i j) * ∑ l, φ (permEntry R π i l) * x l =
      φ (permEntry R π i j) * x j := by
  simp [Finset.mul_sum, ← mul_assoc, ← map_mul, permEntry_mul, apply_ite φ, ite_mul]

private theorem proj_col (x : Fin n → S) (i j : Fin n) :
    φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l =
      φ (permEntry R π⁻¹ i j) * x i := by
  rw [permEntry_inv]
  exact proj_row π φ x j i

private theorem rows_inv (x : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π⁻¹ i j) * ∑ l, φ (permEntry R π j l) * x l = x i := by
  simp_rw [proj_col π φ x]
  rw [← Finset.sum_mul, ← map_sum, sum_permEntry, map_one, one_mul]

private theorem rows_mul (x y : Fin n → S) (i : Fin n) :
    ∑ j, φ (permEntry R π i j) * (x j * y j) =
      (∑ j, φ (permEntry R π i j) * x j) * ∑ j, φ (permEntry R π i j) * y j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm, proj_row, mul_right_comm, mul_assoc]

/-- Extension of the permutation action, still an automorphism, when
`φ` maps the genuine signals to some larger ring. -/
@[no_expose] def scrambleOver (φ : (E → R) →+* S) (π : E → Equiv.Perm (Fin n)) :
    (Fin n → S) ≃+* (Fin n → S) where
  toFun x i := ∑ j, φ (permEntry R π i j) * x j
  invFun x i := ∑ j, φ (permEntry R π⁻¹ i j) * x j
  left_inv x := funext (rows_inv π φ x)
  right_inv x := by
    funext i
    simpa only [inv_inv] using rows_inv π⁻¹ φ x i
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_mul' x y := funext (rows_mul π φ x y)

theorem scrambleOver_apply (x : Fin n → S) (i : Fin n) :
    scrambleOver φ π x i = ∑ j, φ (permEntry R π i j) * x j := by rfl

theorem scrambleOver_inv :
    scrambleOver φ π⁻¹ = (scrambleOver φ π).symm :=
  RingEquiv.ext fun _ ↦ rfl

/-- Controller action is compatible with `φ`, applied pointwise. -/
theorem map_scramble (x : Sig n E R) :
    φ.compLeft (Fin n) (scramble π x) =
      scrambleOver φ π (φ.compLeft (Fin n) x) := by
  funext i
  simp [scrambleOver_apply, scramble_apply_eq_sum]

/-- Lead component of a paired pulse vector. -/
def lead : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.fst R R)

/-- Full component of a paired pulse vector. -/
def full : Sig n E (R × R) →+* Sig n E R :=
  sigMap (RingHom.snd R R)

@[simp]
theorem lead_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    lead x i e = (x i e).1 := rfl

@[simp]
theorem full_apply (x : Sig n E (R × R)) (i : Fin n) (e : E) :
    full x i e = (x i e).2 := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
