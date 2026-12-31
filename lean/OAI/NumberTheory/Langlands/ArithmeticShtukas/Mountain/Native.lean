module

public import OAI.NumberTheory.Langlands.Lanes
public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack

/-!
# Native Era room allocation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Set LatticeModifications


/-- Room plan recovering Era seed/test choice as the Y room. -/
abbrev eraNative : Kit :=
  ⟨Costume.seedRoles, Costume.testRoles, .mk seedLane, .mk testLane⟩

theorem eraNative_fits : eraNative.Fits := by
  refine ⟨?_, ?_, ?_, ?_, seedLane_infinite, testLane_infinite,
    lane_disjoint, lane_spare_infinite.nonempty⟩
  · intro n
    refine ⟨(n/4+1)*4, ?_, by omega, by omega⟩
    change _ % 4 = 0
    omega
  · intro n
    refine ⟨(n/4+1)*4+1, ?_, by omega, by omega⟩
    change _ % 4 = 1
    omega
  · exact disjoint_left.2 fun x (h : x % 4 = 0) (k : x % 4 = 1) => by omega
  · intro n
    refine ⟨(n/4+1)*4+2, ?_, by omega, by omega⟩
    change ¬ (_ % 4 = 0 ∨ _ % 4 = 1)
    omega


/-- Smaller X plan for a given Y plan. -/
def Kit.substrate (y : Kit) : Kit :=
  let p := Knapsack.halve (Knapsack.halve y.seed.lanes).1
  { y with seed := .mk p.1, test := .mk p.2 }

/-- Provision both plans when only Y matters. -/
abbrev Kit.stack (y : Kit) := Knapsack.pair y.substrate y

theorem Kit.Fits.stack {y : Kit} (h : y.Fits) : y.stack.Sound := by
  obtain ⟨i, j, s, t, d⟩ := Knapsack.halve_spec h.seed
  obtain ⟨i', j', s', t', d'⟩ := Knapsack.halve_spec i
  have spare : (y.seed.lanes \ (y.substrate.seed.lanes ∪ y.substrate.test.lanes)).Infinite :=
    j.mono (subset_sdiff.mpr ⟨t, d.symm.mono_right (union_subset s' t')⟩)
  exact Knapsack.pair_sound
    ⟨h.rolesSeed, h.rolesTest, h.roles_disjoint, h.roles_room, i', j', d',
      spare.nonempty.mono (sdiff_subset_compl ..)⟩
    h (s'.trans s) (t'.trans s) spare rfl rfl

/-- Wallet workspace. -/
lemma eraNative_workspace :
    let k := eraNative.stack
    let w := (k.X.rolesSeed ∪ k.Y.rolesSeed) ∪ (k.X.rolesTest ∪ k.Y.rolesTest)
    ∃ v, Galley.Layout.Frequent v ∧ Disjoint v w ∧ Galley.Layout.Frequent (w ∪ v)ᶜ := by
  change ∃ v, Galley.Layout.Frequent v ∧
    let w := (eraNative.rolesSeed ∪ eraNative.rolesSeed) ∪ (eraNative.rolesTest ∪ eraNative.rolesTest)
    Disjoint v w ∧ Galley.Layout.Frequent (w ∪ v)ᶜ
  rw [Set.union_self, Set.union_self]
  refine ⟨{n | n % 4 = 2}, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(n/4+1)*4+2, ?_, by omega, by omega⟩
    change _ % 4 = 2
    omega
  · exact disjoint_left.2 fun x (h : x % 4 = 2) (k : x % 4 = 0 ∨ x % 4 = 1) => by omega
  · intro n
    refine ⟨(n/4+1)*4+3, ?_, by omega, by omega⟩
    change ¬ ((_ % 4 = 0 ∨ _ % 4 = 1) ∨ _ % 4 = 2)
    omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
