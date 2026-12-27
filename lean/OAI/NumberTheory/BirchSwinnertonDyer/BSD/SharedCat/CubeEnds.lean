module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# End terms of cubes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Cell

variable {I : Type*} [Preorder I] (c : Cell I) [c.HasCochain C] (X : I ⥤ C)

/-- Degree containing only one cell. -/
def Solo (n : ℤ) (i : I) : Prop := ∀ j, c.deg j = n ↔ j = i

namespace Solo

variable {c} {n : ℤ} {i : I} (h : c.Solo n i)
include h

lemma deg : c.deg i = n := (h i).mpr rfl

@[reassoc] lemma π_ι : c.π X n i ≫ c.ι X n i = 𝟙 _ := by
  apply π_ext
  intro j hj
  rw [(h j).mp hj, Category.assoc, c.ι_π X h.deg, Category.comp_id, Category.id_comp]

lemma isIso_π : IsIso (c.π X n i) := ⟨_, h.π_ι X, c.ι_π X h.deg⟩
lemma isIso_ι : IsIso (c.ι X n i) := ⟨_, c.ι_π X h.deg, h.π_ι X⟩

@[reassoc]
lemma d_π (j) :
    (c.cochain X).d n (n+1) ≫ c.π X (n+1) j = c.π X n i ≫ c.edge X i j := by
  rw [← c.ι_d_π X h.deg j (m := n+1), h.π_ι_assoc]

@[reassoc]
lemma ι_d {m : ℤ} {j} (hj : c.deg j = m) (hm : m + 1 = n) :
    c.ι X m j ≫ (c.cochain X).d m n = c.edge X j i ≫ c.ι X n i := by
  rw [← c.ι_d_π X hj i hm, Category.assoc, Category.assoc, h.π_ι, Category.comp_id]

end Solo

lemma isStrictlyGE_cochain (a) (h : ∀ i, a ≤ c.deg i) :
    (c.cochain X).IsStrictlyGE a :=
  ((c.cochain X).isStrictlyGE_iff _).mpr fun n hn =>
    c.isZero_cochain_X X n fun i hi => (hn.not_ge (hi ▸ h i)).elim

lemma isStrictlyLE_cochain (a) (h : ∀ i, c.deg i ≤ a) :
    (c.cochain X).IsStrictlyLE a :=
  ((c.cochain X).isStrictlyLE_iff _).mpr fun n hn =>
    c.isZero_cochain_X X n fun i hi => (hn.not_ge (hi ▸ h i)).elim

end Cell

variable {I : Type*} [LinearOrder I]

namespace Cube

lemma solo_empty : (cube I).Solo 0 ∅ := by intro; simp

lemma solo_univ [Fintype I] : (cube I).Solo (Fintype.card I) Finset.univ := by
  intro s
  rw [cube_deg, Nat.cast_inj]
  exact Finset.card_eq_iff_eq_univ s

lemma solo_singleton [Subsingleton I] (i : I) : (cube I).Solo 1 {i} := by
  intro s
  simp only [cube_deg, Nat.cast_eq_one, Finset.card_eq_one]
  exact ⟨by rintro ⟨j,rfl⟩; rw [Subsingleton.elim j i], fun h => ⟨i,h⟩⟩

lemma inc_singleton (i : I) : (cube I).inc ∅ {i} = 1 := by
  simpa using cube_inc_insert (s := ∅) (i := i) (by simp)

variable [(cube I).HasCochain C] (X : Finset I ⥤ C)

lemma isStrictlyGE : ((cube I).cochain X).IsStrictlyGE 0 :=
  (cube I).isStrictlyGE_cochain X 0 fun _ => Int.natCast_nonneg _

lemma isStrictlyLE [Fintype I] : ((cube I).cochain X).IsStrictlyLE (Fintype.card I) :=
  (cube I).isStrictlyLE_cochain X _ fun s => Int.ofNat_le.mpr (Finset.card_le_univ s)

lemma isStrictlyLE_one [Subsingleton I] : ((cube I).cochain X).IsStrictlyLE 1 := by
  let := Fintype.ofFinite I
  have := isStrictlyLE X
  exact CochainComplex.isStrictlyLE_of_le _ (Fintype.card I) _ (by
    exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr inferInstance)

@[reassoc]
lemma d_π_singleton (i : I) :
    ((cube I).cochain X).d 0 1 ≫ (cube I).π X 1 {i} =
      (cube I).π X 0 ∅ ≫ X.map (homOfLE (Finset.empty_subset {i})) := by
  simpa [(cube I).edge_of_le X (Finset.empty_subset {i}), inc_singleton]
    using solo_empty.d_π X {i}

end Cube

namespace CubeFr

variable (s : Finset I)

lemma solo_empty : (cubeFr s).Solo 0 ⟨∅, Finset.empty_subset _⟩ := by
  rintro ⟨t,ht⟩
  simp

lemma solo_self : (cubeFr s).Solo s.card ⟨s, le_rfl⟩ := by
  rintro ⟨t,ht⟩
  simp only [cubeFr_deg, Nat.cast_inj, Subtype.mk.injEq]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le ht h.ge, by rintro rfl; rfl⟩

variable [(cubeFr s).HasCochain C] (X : Subsets s ⥤ C)

lemma isStrictlyGE : ((cubeFr s).cochain X).IsStrictlyGE 0 :=
  (cubeFr s).isStrictlyGE_cochain X 0 fun _ => Int.natCast_nonneg _

lemma isStrictlyLE : ((cubeFr s).cochain X).IsStrictlyLE s.card :=
  (cubeFr s).isStrictlyLE_cochain X _ fun t => Int.ofNat_le.mpr (Finset.card_le_card t.2)

@[reassoc]
lemma d_π_singleton (i : I) (hi : i ∈ s) :
    ((cubeFr s).cochain X).d 0 1 ≫
      (cubeFr s).π X 1 ⟨{i}, Finset.singleton_subset_iff.mpr hi⟩ =
    (cubeFr s).π X 0 ⟨∅, Finset.empty_subset _⟩ ≫ X.map (homOfLE (Finset.empty_subset _)) := by
  refine ((solo_empty s).d_π X _).trans ?_
  rw [(cubeFr s).edge_of_le X _, cubeFr_inc, Cube.inc_singleton, one_smul]


end CubeFr

namespace Simplex

variable (s : Finset I)

lemma solo_self (hs : s.Nonempty) : (simplex s).Solo s.card ⟨s, le_rfl, hs⟩ := by
  rintro ⟨t,ht,ht'⟩
  simp only [simplex_deg, Nat.cast_inj, Subtype.mk.injEq]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le ht h.ge, by rintro rfl; rfl⟩

variable [(simplex s).HasCochain C] (X : Faces s ⥤ C)

lemma isStrictlyGE : ((simplex s).cochain X).IsStrictlyGE 1 :=
  (simplex s).isStrictlyGE_cochain X 1 fun t => Int.ofNat_le.mpr t.2.2.card_pos

lemma isStrictlyLE : ((simplex s).cochain X).IsStrictlyLE s.card :=
  (simplex s).isStrictlyLE_cochain X _ fun t => Int.ofNat_le.mpr (Finset.card_le_card t.2.1)

end Simplex
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
