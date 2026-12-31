module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Symmetric-power harmonic building blocks

Explicit choices supplementing `Empty.Spin`.
Used particularly for the linear spin-2 analysis in ADS (Chapter Q,
including qquartic and qecho).

Conventions:
* `S3.spin n` is the spin n/2 representation; its matrix coefficients
  are scalar harmonics of spatial degree n on S³. For spin fields on
  S³ we call the scalar degree in right frame the right degree
  (right double-spin).
* Rotation `q` acts on a ket by `S3.spin _ q`.
* Coherent spin v ↦ spinVec m v, polynomial **without conjugations**.
* Left Casimir acts on a spin m/2 field's **other** frame; in this
  file we use its top branch (degree n+m).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix

/-- Symmetric tracefree matrix. -/
def IsSTF {ι R : Type*} [Fintype ι] [AddCommMonoid R] (A : Matrix ι ι R) : Prop :=
  Aᵀ = A ∧ A.trace = 0

namespace IsSTF

variable {ι R : Type*} [Fintype ι]

section Add
variable [AddCommMonoid R] {A B : Matrix ι ι R}

theorem transpose (h : IsSTF A) : Aᵀ = A := h.1

theorem symm (h : IsSTF A) (i j : ι) : A i j = A j i :=
  congrArg (fun M : Matrix ι ι R => M j i) h.1

theorem trace (h : IsSTF A) : A.trace = 0 := h.2

theorem zero : IsSTF (0 : Matrix ι ι R) := ⟨transpose_zero, trace_zero _ _⟩

theorem add (hA : IsSTF A) (hB : IsSTF B) : IsSTF (A + B) :=
  ⟨by rw [transpose_add, hA.1, hB.1], by rw [trace_add, hA.2, hB.2, add_zero]⟩

theorem smul {K : Type*} [DistribSMul K R]
    (h : IsSTF A) (c : K) : IsSTF (c • A) :=
  ⟨by rw [transpose_smul, h.1], by rw [trace_smul, h.2, smul_zero]⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Matrix ι ι R}
    (h : ∀ a ∈ s, IsSTF (f a)) : IsSTF (∑ a ∈ s, f a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem map {S F : Type*} [AddCommMonoid S] [FunLike F R S] [AddMonoidHomClass F R S]
    (h : IsSTF A) (f : F) : IsSTF (A.map f) :=
  ⟨congrArg (·.map f) h.1, by rw [← AddMonoidHom.map_trace, h.2, map_zero]⟩

end Add

theorem rotate {κ : Type*} [Fintype κ] [DecidableEq ι] [CommSemiring R]
    {A : Matrix ι ι R} {U : Matrix κ ι R} (h : IsSTF A) (hU : Uᵀ * U = 1) :
    IsSTF (U * A * Uᵀ) :=
  ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc],
    by rw [trace_mul_cycle, hU, Matrix.one_mul, h.2]⟩

variable [AddCommGroup R] {A B : Matrix ι ι R}

theorem neg (h : IsSTF A) : IsSTF (-A) :=
  ⟨by rw [transpose_neg, h.1], by rw [trace_neg, h.2, neg_zero]⟩

theorem sub (hA : IsSTF A) (hB : IsSTF B) : IsSTF (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

end IsSTF

namespace Spin

open scoped Kronecker ComplexConjugate

/-- Highest weight label 0. Stemming from the occupation number basis
k=0,...,n. -/
abbrev Ix (n : ℕ) := Fin (n + 1)

/-- Eigenvalue of `cartan n`. -/
def weight {n : ℕ} (i : Ix n) : ℝ := n - 2 * (i.val : ℝ)

/-- Highest axis (first). -/
def cartan (n : ℕ) : CM (n + 1) :=
  diagonal fun i => (weight i : ℂ)

/-- Raising ladder. -/
def raise (n : ℕ) : CM (n + 1) :=
  of fun i j => if i.val + 1 = j.val then
    (Real.sqrt (((i.val : ℝ) + 1) * ((n : ℝ) - i.val)) : ℂ) else 0

/-- Quaternion generators on double spin n.
For n=1 they are `-i` times the Pauli matrices in our convention. -/
def gen (n : ℕ) : Fin 3 → CM (n + 1) :=
  arr3
    ((-Complex.I) • cartan n)
    ((-Complex.I) • (raise n + (raise n)ᵀ))
    ((raise n)ᵀ - raise n)

/-- Top Clebsch-Gordan inclusion. Maps coherent spin to product of coherents. -/
def cup (m n : ℕ) : Matrix (Ix m × Ix n) (Ix (n + m)) ℂ :=
  of fun ij k => if ij.1.val + ij.2.val = k.val then
    (((bin m ij.1 * bin n ij.2) / bin (n + m) k : ℝ) : ℂ)
    else 0

/-- Matrix coefficients for top pairing. -/
abbrev Pair (m n : ℕ) := Matrix (Ix (n + m)) (Ix n) ℂ

/-- Change basis top-spin index by p, other index (dual) by r. -/
def rebase (m n : ℕ) (p r : S3) (B : Pair m n) : Pair m n :=
  S3.spin (n + m) p * B * (S3.spin n r)ᴴ

/-- Spin m/2 field on S³ as function in the other frame. -/
def other (m : ℕ) (f : S3 → CV (m + 1)) (q : S3) : CV (m + 1) :=
  S3.spin m q⁻¹ *ᵥ f q

/-- Top pairing.
Coherent version with `B = spinVec (n+m) v * spinVec n wᴴ`:
`paired m n B q = ⟨w,Q(q)⁻¹ v⟩ⁿ spinVec m v`.
Exactly spans continuous spin m/2 fields of right degree n and left degree n+m.
Squared norm in probability Haar equals squared Frobenius norm of B
divided by n+1.
-/
def paired (m n : ℕ) (B : Pair m n) (q : S3) : CV (m + 1) :=
  fun a => ∑ i : Ix n, (cup m n * (B * S3.spin n q⁻¹)) (a, i) i

/-! ## Polarization frames -/

/-- Orthonormal columns in ℂ³. Coherent normalization: maps spinVec 2 v
to `spinOne v / √2`. -/
def dipole : CM 3 :=
  let r : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  of <| arr3 (arr3 0 (-1) 0)
              (arr3 r 0 (-r))
              (arr3 (Complex.I * r) 0 (Complex.I * r))

/-- Orthonormal STF columns used in `toSTF` (stack row-major). -/
def quadrupole : Matrix (Fin 3 × Fin 3) (Fin 5) ℂ :=
  (dipole ⊗ₖ dipole) * cup 2 2

/-- Isometry onto STF matrices. Sends spinVec 4 v to pol(v)/2. -/
def toSTF (x : CV 5) : CM 3 :=
  of fun i j => (quadrupole *ᵥ x) (i, j)

/-- Adjoint of `toSTF`. -/
def ofSTF (A : CM 3) : CV 5 :=
  quadrupoleᴴ *ᵥ fun ij => A ij.1 ij.2

end Spin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
