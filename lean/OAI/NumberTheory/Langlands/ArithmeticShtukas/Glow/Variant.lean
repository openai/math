module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack.Ascend

/-!
# Reserving variant storage in an itinerary

Use uniform lanes, and transfer roles through the extra reservation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Emission Galley Mountain Filter

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I}
  (x : Years A T)

/-- Layout change around an active reservation. -/
abbrev pass (a : ∀ i, Layout (x i).bench.S) : Pass x where
  rolesSeed i := (a i).rolesSeed
  rolesTest i := (a i).rolesTest
  regionSeed i := (a i).regionSeed
  regionTest i := (a i).regionTest

variable (place : ∀ i, Set ℕ → (x i).bench.S.Region)

abbrev passX (k : Knapsack) :=
  pass x (fun i => k.X.layout (place i))

/-- Reserve criterion. -/
theorem spare {U : UFrame I} {k : Knapsack} {v : Set ℕ}
    (h : k.Pass v)
    (sound : ∀ᶠ i in U.f, (∀ a b, place i (a ∪ b) = place i a ⊔ place i b) ∧
      ∀ s : Set ℕ, s.Infinite → (x i).bench.S.Bank (place i s)) :
    (passX x place (k.ascend v)).Spare (passX x place (k.sibling v)) U := by
  constructor
  · obtain ⟨_,bank,left,right,_⟩ := Knapsack.halve_spec h.ascend.x.test
    apply sound.mono
    rintro i ⟨union,size⟩
    have le {a b} (e : a ⊆ b) : place i a ≤ place i b := by
      have u := union a b
      rw [Set.union_eq_right.mpr e] at u
      exact le_sup_left.trans_eq u.symm
    have lo {a} (e : a ⊆ k.X.test.lanes) : place i a ≤ k.X.test.eval (place i) :=
      (le e).trans_eq (k.X.test.eval_eq _ union).symm
    let p := Knapsack.halve k.X.test.lanes
    refine ⟨Set.subset_union_left, Set.subset_union_left,
      show k.X.seed.eval (place i) ≤ _ ⊔ place i p.2 from le_sup_left,
      lo left, (size p.2 bank).mono (le_inf (lo right) ?_)⟩
    exact (show place i p.2 ≤ k.X.seed.eval (place i) ⊔ place i p.2 from le_sup_right)
  · exact ⟨8, Eventually.of_forall fun _ =>
      h.roles.mono (Set.subset_inter Set.subset_union_right Set.subset_union_right)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
