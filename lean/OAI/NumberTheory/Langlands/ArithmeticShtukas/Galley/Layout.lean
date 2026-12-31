module

public import OAI.NumberTheory.Langlands.StorageBasic
public import Mathlib.Data.Set.BooleanAlgebra

/-!
# Slot layouts

Roles and workspace banks, for seeds and testers. A third pair always left
free. A uniform numeric gap is convenient for the layouts used in this proof.

In the two-strand role convention, R₁ and R₂ are the two parts of ordinary
seed roles (R); R₀ contains ordinary tester roles. Each layout uses a split
of these three blocks. Definitions of R and R₀ agree literally with
`LatticeModifications.Costume`'s.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

structure Layout (S : Store.{0}) where
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionSeed : S.Region
  regionTest : S.Region

namespace Layout
variable {S : Store}

def Frequent (r : Set ℕ) : Prop := ∀ n, ∃ j ∈ r, n ≤ j ∧ j ≤ n + 8

structure Banks (a b : S.Region) : Prop where
  regionSeed : S.Bank a
  regionTest : S.Bank b
  region_disjoint : Disjoint a b
  region_room : S.Bank (a ⊔ b)ᶜ

structure Valid (x : Layout S) : Prop extends Banks x.regionSeed x.regionTest where
  rolesSeed : Frequent x.rolesSeed
  rolesTest : Frequent x.rolesTest
  roles_disjoint : Disjoint x.rolesSeed x.rolesTest
  roles_room : Frequent (x.rolesSeed ∪ x.rolesTest)ᶜ

def R := {n : ℕ | n % 4 = 0}
def R₁ := {n : ℕ | n % 8 = 0}
def R₂ := {n : ℕ | n % 8 = 4}
def R₀ := {n : ℕ | n % 4 = 1}

theorem split : R₁ ∪ R₂ = R := by
  ext n
  change n % 8 = 0 ∨ n % 8 = 4 ↔ n % 4 = 0
  omega

theorem sub₁ : R₁ ⊆ R := split ▸ Set.subset_union_left
theorem sub₂ : R₂ ⊆ R := split ▸ Set.subset_union_right

theorem disjoint : Disjoint R R₀ :=
  Set.disjoint_left.mpr (by rintro n (h : n % 4 = 0) (h' : n % 4 = 1); omega)

theorem disjoint₁₂ : Disjoint R₁ R₂ :=
  Set.disjoint_left.mpr (by rintro n (h : n % 8 = 0) (h' : n % 8 = 4); omega)

theorem Frequent.mono {r s} (h : Frequent r) (e : r ⊆ s) : Frequent s := fun n =>
  let ⟨j, hj, hj'⟩ := h n
  ⟨j, e hj, hj'⟩

theorem frequent_mod (k : ℕ) (hk : k < 8) : Frequent {n | n % 8 = k} := by
  intro n
  refine ⟨n + (8 + k - n % 8) % 8, ?_⟩
  simp only [Set.mem_ofPred_eq]
  omega

theorem frequent₁ : Frequent R₁ := frequent_mod 0 (by decide)
theorem frequent₂ : Frequent R₂ := frequent_mod 4 (by decide)
theorem frequent : Frequent R := frequent₁.mono sub₁
theorem frequent₀ : Frequent R₀ :=
  (frequent_mod 1 (by decide)).mono fun n (h : n % 8 = 1) => show n % 4 = 1 by omega

theorem frequent_room : Frequent (R ∪ R₀)ᶜ :=
  (frequent_mod 2 (by decide)).mono fun n (h : n % 8 = 2) => show ¬(n % 4 = 0 ∨ n % 4 = 1) by omega

variable (a b : S.Region)

/-- Ordinary layout. -/
abbrev big : Layout S := ⟨R, R₀, a, b⟩
/-- One-strand layout. -/
abbrev first : Layout S := ⟨R₁, R₂ ∪ R₀, a, b⟩
/-- Other one-strand layout. -/
abbrev second : Layout S := ⟨R₂, R₁ ∪ R₀, a, b⟩

variable {a b}

theorem Banks.big (h : Banks a b) : (big a b).Valid :=
  ⟨h, frequent, frequent₀, disjoint, frequent_room⟩

theorem Banks.first (h : Banks a b) : (first a b).Valid where
  toBanks := h
  rolesSeed := frequent₁
  rolesTest := frequent₀.mono Set.subset_union_right
  roles_disjoint := Set.disjoint_union_right.mpr ⟨disjoint₁₂, disjoint.mono_left sub₁⟩
  roles_room := by
    change Frequent (R₁ ∪ (R₂ ∪ R₀))ᶜ
    rw [← Set.union_assoc, split]
    exact frequent_room

theorem Banks.second (h : Banks a b) : (second a b).Valid where
  toBanks := h
  rolesSeed := frequent₂
  rolesTest := frequent₀.mono Set.subset_union_right
  roles_disjoint := Set.disjoint_union_right.mpr ⟨disjoint₁₂.symm, disjoint.mono_left sub₂⟩
  roles_room := by
    change Frequent (R₂ ∪ (R₁ ∪ R₀))ᶜ
    rw [← Set.union_assoc, Set.union_comm R₂, split]
    exact frequent_room

end Layout
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

