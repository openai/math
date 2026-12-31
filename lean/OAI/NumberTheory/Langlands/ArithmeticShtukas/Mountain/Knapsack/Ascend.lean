module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack.Spare

/-!
# Allocating workspace at a terminal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack

open Galley Set

variable {k : Knapsack} {v : Set ℕ}

/-- Spend `v` from the reserve as extra X test roles.
Keeping the entire Y workspace untouched is important for
compatibility of static operators. -/
abbrev ascend (k : Knapsack) (v : Set ℕ) : Knapsack :=
  {k with X := {k.X with rolesTest := k.X.rolesTest ∪ v}}

/-- Move the extra roles and some X test space into the seeds. -/
abbrev sibling (k : Knapsack) (v : Set ℕ) : Knapsack :=
  let p := halve k.X.test.lanes
  {k with X :=
    {k.X with
      rolesSeed := k.X.rolesSeed ∪ v
      seed := k.X.seed.join (.mk p.2)
      test := .mk p.1}}

/-- Valid use of a reservation. -/
structure Pass (k : Knapsack) (v : Set ℕ) : Prop where
  ascend : (k.ascend v).Sound
  sibling : (k.sibling v).Sound
  roles : Layout.Frequent v

lemma Reserved.pass (s : k.Reserved) : ∃ v, k.Pass v := by
  obtain ⟨v,h,d,r⟩ := s.more
  -- roles
  let x := k.X.rolesSeed
  let y := k.Y.rolesSeed
  let i := k.X.rolesTest
  let j := k.Y.rolesTest
  have l : Disjoint (x ∪ y) v := d.symm.mono_left subset_union_left
  have b : Disjoint v (i ∪ j) := d.mono_right subset_union_right
  have r' : Layout.Frequent ((x ∪ i) ∪ v)ᶜ :=
    r.mono (compl_subset_compl.mpr (union_subset_union
      (union_subset_union subset_union_left subset_union_left) Subset.rfl))

  have sw (a c : Set ℕ) : a ∪ v ∪ c = a ∪ c ∪ v := by
    rw [union_assoc, union_comm v, union_assoc]
  refine ⟨v, ?_, ?_, h⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine {s.toFits with x := ?_}
      refine {s.x with
        rolesTest := s.x.rolesTest.mono subset_union_left
        roles_disjoint := disjoint_union_right.mpr
          ⟨s.x.roles_disjoint,l.mono_left subset_union_left⟩
        roles_room := ?_}
      change Layout.Frequent (x ∪ (i ∪ v))ᶜ
      rwa [← union_assoc]
    · change Disjoint (x ∪ y) (i ∪ v ∪ j)
      rw [sw]
      exact disjoint_union_right.mpr ⟨s.roles,l⟩
    · change Layout.Frequent ((x ∪ y) ∪ (i ∪ v ∪ j))ᶜ
      rw [sw, ← union_assoc]
      exact r
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, _, l₁, l₂, e⟩ := halve_spec s.x.test
      refine {s.toFits with
        x := ?_
        seed_le := union_subset s.seed_le (l₂.trans s.test_le)
        test_le := l₁.trans s.test_le
        seed_gap := disjoint_union_left.mpr ⟨s.seed_gap, s.test_gap.mono_left l₂⟩
        test_gap := s.test_gap.mono_left l₁
        seed_gapX := disjoint_union_left.mpr ⟨s.seed_gapX, s.test_gapX.mono_left l₂⟩
        test_gapX := s.test_gapX.mono_left l₁}
      refine ⟨s.x.rolesSeed.mono subset_union_left, s.x.rolesTest,
        disjoint_union_left.mpr ⟨s.x.roles_disjoint,b.mono_right subset_union_left⟩,
        ?_, s.x.seed.mono subset_union_left, p,
        disjoint_union_left.mpr ⟨s.x.disjoint.mono_right l₁,e.symm⟩,
        s.x.room.mono (compl_subset_compl.mpr (union_subset
          (union_subset subset_union_left (l₂.trans subset_union_right))
          (l₁.trans subset_union_right)))⟩
      change Layout.Frequent ((x ∪ v) ∪ i)ᶜ
      rwa [sw]
    · change Disjoint (x ∪ v ∪ y) (i ∪ j)
      rw [sw]
      exact disjoint_union_left.mpr ⟨s.roles,b⟩
    · change Layout.Frequent ((x ∪ v ∪ y) ∪ (i ∪ j))ᶜ
      rw [sw, sw]
      exact r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack
