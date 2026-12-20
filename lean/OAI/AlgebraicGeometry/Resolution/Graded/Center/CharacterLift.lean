module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import OAI.AlgebraicGeometry.Resolution.Graded.LaurentMonomial

/-!
# Character lifts and invariant monomials

A finite tuple of nonzero functions carries degrees in a character lattice. A character
lift assigns to each lattice vector a Laurent monomial of that degree in the active
entries, additively on exponents. Dividing each entry by the lift of its degree produces
an invariant monomial.

In a saturated local ring these monomials are units exactly at the active indices.
Together with inverses of those units, they generate every invariant monomial with
denominators confined to active coordinates.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Center

noncomputable section

open Cox

variable {K J T : Type*}

lemma zpow_mem_of_nonneg [Field K] {k : Type*} [Field k] [Algebra k K]
    {R : Subalgebra k K} {x : K} {n : ℤ} (hx : x ∈ R) (hn : 0 ≤ n) : x ^ n ∈ R := by
  rw [← Int.toNat_of_nonneg hn, zpow_natCast]
  exact R.pow_mem hx _

lemma zpow_mem_of_inv_mem [Field K] {k : Type*} [Field k] [Algebra k K]
    {R : Subalgebra k K} {x : K} {n : ℤ} (hx : x ∈ R)
    (hxi : n < 0 → x⁻¹ ∈ R) : x ^ n ∈ R := by
  rcases le_or_gt 0 n with hn | hn
  · exact zpow_mem_of_nonneg hx hn
  · rw [← neg_neg n, zpow_neg, ← inv_zpow]
    exact zpow_mem_of_nonneg (hxi hn) (by omega)

/-- Exponents supported on `s`. -/
def SupportedOn (a : J → ℤ) (s : Set J) : Prop := ∀ j ∉ s, a j = 0

/-- Admissible exponents are nonnegative away from the active set. -/
def Admissible (a : J → ℤ) (s : Set J) : Prop := ∀ j ∉ s, 0 ≤ a j

lemma unit_supported {s : Set J} {j : J} (h : j ∈ s) : SupportedOn (unit j) s :=
  fun _ hi => unit_of_ne (fun hij => hi (hij.symm ▸ h))

lemma SupportedOn.admissible {s : Set J} {a : J → ℤ} (h : SupportedOn a s) :
    Admissible a s :=
  fun j hj => (h j hj).ge

lemma SupportedOn.neg {s : Set J} {a : J → ℤ} (h : SupportedOn a s) :
    SupportedOn (-a) s := by
  intro j hj
  rw [Pi.neg_apply, h j hj, neg_zero]

/-- Nonzero functions labelled by their characters, including the auxiliary units. -/
structure Coordinates (K J T : Type*) [Field K] where
  coord : J → K
  ne_zero : ∀ j, coord j ≠ 0
  degree : J → T → ℤ

variable [Field K] [Fintype J] [Fintype T]

namespace Coordinates

variable (F : Coordinates K J T)

def monomial (a : J → ℤ) : K := laurentMonomial F.coord a

/-- Character of an exponent. -/
def weight (a : J → ℤ) : T → ℤ := dot a F.degree

/-- Concretely a character lift records a representative for each basis character. -/
structure CharacterLift (s : Set J) where
  basisLift : T → J → ℤ
  supported : ∀ t, SupportedOn (basisLift t) s
  weight_basisLift : ∀ t, F.weight (basisLift t) = unit t

variable {k : Type*} [Field k] [Algebra k K]

/-- Local saturation by weight-zero monomials. -/
structure Saturated (s : Set J) (R : Subalgebra k K) : Prop where
  mem : ∀ a, Admissible a s → F.weight a = 0 → F.monomial a ∈ R
  inv : ∀ a, Admissible a s → F.weight a = 0 → (F.monomial a)⁻¹ ∈ R → SupportedOn a s
  generates : ∀ U : Subalgebra k K, U ≤ R → (∀ x ∈ U, x⁻¹ ∈ R → x⁻¹ ∈ U) →
    (∀ a, Admissible a s → F.weight a = 0 → F.monomial a ∈ U) → R ≤ U

/-- Every coordinate is a linear combination of monomials of the same character,
with exponents divisible by `p` off `P` and denominators confined to `s`. -/
def CartierExpansion (k : Type*) [Field k] [Algebra k K] (p : ℕ) (s P : Set J) : Prop :=
  ∀ j, F.coord j ∈ Submodule.span k {y | ∃ a, Admissible a s ∧ F.weight a = F.degree j ∧
    (∀ i ∉ P, (p : ℤ) ∣ a i) ∧ y = F.monomial a}

variable {F} {s : Set J}

namespace CharacterLift

variable (g : F.CharacterLift s)

def lift (c : T → ℤ) : J → ℤ := dot c g.basisLift

/-- Normalized exponent for an entry. -/
def exponent (j : J) : J → ℤ := unit j - g.lift (F.degree j)

def invariant (j : J) : K := F.monomial (g.exponent j)

def Generates (p : ℕ) (R : Subalgebra k K) (Q : Set J) : Prop :=
  ∀ U : Subalgebra k K, U ≤ R → (∀ x ∈ R, x ^ p ∈ U) →
    (∀ j ∈ Q, g.invariant j ∈ U) → R ≤ U

end CharacterLift

section

omit [Fintype T]

variable (F)

lemma weight_zero : F.weight 0 = 0 := zero_dot _

lemma weight_add (a b : J → ℤ) : F.weight (a + b) = F.weight a + F.weight b :=
  add_dot ..

lemma weight_neg (a : J → ℤ) : F.weight (-a) = -(F.weight a) :=
  map_neg (dotHom F.degree) a

lemma weight_sub (a b : J → ℤ) : F.weight (a - b) = F.weight a - F.weight b :=
  sub_dot ..

lemma weight_smul (n : ℤ) (a : J → ℤ) : F.weight (n • a) = n • F.weight a :=
  smul_dot ..

lemma weight_unit (j : J) : F.weight (unit j) = F.degree j := unit_dot ..

lemma weight_apply (a : J → ℤ) (t : T) : F.weight a t = ∑ j, a j * F.degree j t := by
  rw [weight, dot_apply, dot]
  simp only [smul_eq_mul]

lemma monomial_ne_zero (a : J → ℤ) : F.monomial a ≠ 0 := laurentMonomial_ne_zero F.ne_zero a

lemma monomial_zero : F.monomial 0 = 1 := laurentMonomial_zero _

lemma monomial_add (a b : J → ℤ) : F.monomial (a + b) = F.monomial a * F.monomial b :=
  laurentMonomial_add F.ne_zero a b

lemma monomial_sub (a b : J → ℤ) : F.monomial (a - b) = F.monomial a / F.monomial b :=
  laurentMonomial_sub F.ne_zero a b

lemma monomial_neg (a : J → ℤ) : F.monomial (-a) = (F.monomial a)⁻¹ := by
  rw [← zero_sub a, monomial_sub, monomial_zero, one_div]

lemma monomial_smul (n : ℤ) (a : J → ℤ) : F.monomial (n • a) = F.monomial a ^ n :=
  laurentMonomial_smul _ n a

lemma monomial_unit (j : J) : F.monomial (unit j) = F.coord j := laurentMonomial_unit _ j

variable {F}

lemma Saturated.inv_mem_iff {R : Subalgebra k K} (h : F.Saturated s R) {a : J → ℤ}
    (ha : Admissible a s) (hw : F.weight a = 0) :
    (F.monomial a)⁻¹ ∈ R ↔ SupportedOn a s := by
  refine ⟨h.inv a ha hw, fun hs => ?_⟩
  rw [← monomial_neg]
  exact h.mem _ hs.neg.admissible (by rw [weight_neg, hw, neg_zero])

end

namespace CharacterLift

variable (g : F.CharacterLift s)

lemma lift_zero : g.lift 0 = 0 := zero_dot _

lemma lift_supported (c : T → ℤ) : SupportedOn (g.lift c) s := by
  intro j hj
  rw [lift, dot_apply]
  rw [show (fun i => g.basisLift i j) = 0 from funext (fun i => g.supported i j hj), dot_zero]

lemma weight_lift (c : T → ℤ) : F.weight (g.lift c) = c := by
  rw [lift, weight, dot_assoc, show (fun t => dot (g.basisLift t) F.degree) = unit from
    funext g.weight_basisLift, dot_units]

lemma exponent_apply (j : J) {i : J} (hi : i ∉ s) : g.exponent j i = unit j i := by
  rw [exponent, Pi.sub_apply, g.lift_supported _ i hi, sub_zero]

lemma exponent_admissible (j : J) : Admissible (g.exponent j) s := by
  intro i hi
  rw [g.exponent_apply j hi]
  exact unit_nonneg j i

lemma exponent_supported_iff (j : J) : SupportedOn (g.exponent j) s ↔ j ∈ s := by
  constructor
  · intro h
    by_contra hj
    have := h j hj
    rw [g.exponent_apply j hj, unit_self] at this
    exact one_ne_zero this
  · intro hj i hi
    rw [g.exponent_apply j hi, unit_supported hj i hi]

lemma weight_exponent (j : J) : F.weight (g.exponent j) = 0 := by
  rw [exponent, weight_sub, weight_unit, weight_lift, sub_self]

lemma invariant_eq (j : J) : g.invariant j = F.coord j / F.monomial (g.lift (F.degree j)) := by
  rw [invariant, exponent, monomial_sub, monomial_unit]

lemma invariant_ne_zero (j : J) : g.invariant j ≠ 0 := F.monomial_ne_zero _

lemma prod_invariant (a : J → ℤ) :
    ∏ j, g.invariant j ^ a j = F.monomial a / F.monomial (g.lift (F.weight a)) := by
  simp only [invariant_eq, div_zpow, Finset.prod_div_distrib]
  unfold weight lift monomial
  rw [dot_assoc, laurentMonomial_dot F.ne_zero]
  rfl

lemma monomial_eq_prod {a : J → ℤ} (h : F.weight a = 0) :
    F.monomial a = ∏ j, g.invariant j ^ a j := by
  rw [prod_invariant, h, lift_zero, monomial_zero, div_one]

variable {R : Subalgebra k K}

lemma invariant_mem (h : F.Saturated s R) (j : J) : g.invariant j ∈ R :=
  h.mem _ (g.exponent_admissible j) (g.weight_exponent j)

lemma inv_invariant_mem_iff (h : F.Saturated s R) (j : J) : (g.invariant j)⁻¹ ∈ R ↔ j ∈ s :=
  (h.inv_mem_iff (g.exponent_admissible j) (g.weight_exponent j)).trans (g.exponent_supported_iff j)

end CharacterLift

end Coordinates

end

end OAI.AlgebraicGeometry.Resolution.Graded.Center
