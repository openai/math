module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Group.Int.Units


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

open scoped TensorProduct

abbrev Char (G : Type) [Group G] := G →* ℤˣ

variable {G M : Type} [Group G] [AddCommGroup M]
  (act : G → M →+ M)

scoped instance [Finite G] : Fintype (Char G) :=
  letI := Finite.of_injective (fun χ : Char G => (χ : G → ℤˣ)) DFunLike.coe_injective
  Fintype.ofFinite _

/-- Character sublattice. -/
def eigen (χ : Char G) : AddSubgroup M where
  carrier := { x | ∀ g, act g x = (χ g : ℤ) • x }
  zero_mem' := by simp
  add_mem' := by simp +contextual [smul_add]
  neg_mem' := by simp +contextual

/-- Their sum. -/
def E : AddSubgroup M :=
  ⨆ χ, eigen act χ

/-- A choice of generator for each character lattice. -/
def Axes (Q : Char G → M) : Prop :=
  ∀ χ, AddSubgroup.zmultiples (Q χ) = eigen act χ ∧ Q χ ≠ 0

/-- x generates a normal basis locally at p. -/
def NormalAt (p : ℕ) (x : M) : Prop :=
  LinearIndependent ℤ (fun g => act g x) ∧
  ¬ p ∣ (AddSubgroup.closure (Set.range fun g => act g x)).index

variable [Finite G]

/-- One-place test with ℓ derived e.g. from a homomorphism on local points. -/
structure Test (l : M →+ ℤ_[2]) : Prop where
  regular :
    ∃ T : ℤ_[2] ⊗[ℤ] M ≃ₗ[ℤ_[2]] (G → ℤ_[2]),
      ∀ x g, T (1 ⊗ₜ x) g = l (act g⁻¹ x)
  unit {Q} : Axes act Q → ∀ χ, IsUnit (l (Q χ))
  membership {Q} : Axes act Q → ∀ a : Char G → ℤ,
    (∃ x, Nat.card G • x = ∑ χ, a χ • Q χ) ↔
      ∀ g, (Nat.card G : ℤ_[2]) ∣ ∑ χ, (χ g : ℤ) • a χ • l (Q χ)

/-- The local freeness, Smith type and one-place membership assertions
on the ℤ[G]-lattice. -/
structure Lattice : Prop where
  regular (p : ℕ) : p.Prime → ∃ x, NormalAt act p x
  axes : ∃ Q, Axes act Q
  independent {X : Char G → M} :
    (∀ χ, X χ ∈ eigen act χ) → (∑ χ, X χ) = 0 → ∀ χ, X χ = 0
  multiple (x : M) : Nat.card G • x ∈ E act
  smith : ∃ m : ℕ, Nat.card G = 2 ^ m ∧
    Nonempty ((M ⧸ E act) ≃+ ((s : Finset (Fin m)) → ZMod (2 ^ s.card)))
  index : (E act).index ^ 2 = Nat.card G ^ Nat.card G
  test (l : M →+ ℤ_[2]) (x) : (∀ g, act g x = x) → IsUnit (l x) → Test act l

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
