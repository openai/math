module

public import OAI.NumberTheory.Langlands.BiproData.On.Basket
public import OAI.NumberTheory.Langlands.BiproGrade
import OAI.NumberTheory.Langlands.Layout.Align
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splits and layouts in a biproduct basket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {ι κ : Type*} {X : ι → C} {A : C}

namespace BiproData.On

variable (P : On X A)

section

variable [Finite ι]

def mix (S : ∀ i, Split (X i) κ) : Split A κ where
  proj s := P.map P fun i => (S i).proj s
  proj_univ := P.ext_out (by simp)
  proj_empty := P.ext_out (by simp)
  proj_seq _ _ := P.ext_out (by
    intro i
    rw [← Mor.seq_assoc, incl_map, Mor.seq_assoc, incl_map, ← Mor.seq_assoc, Split.proj_seq,
      incl_map])
  proj_add_compl _ := P.ext_out (by simp [Mor.seq_add, ← Mor.add_seq])

def split : Split A ι := P.mix (fun i => .single _ i)

theorem proj_mix (S : ∀ i, Split (X i) κ) (s : Set κ) :
    (P.mix S).proj s = P.map P (fun i => (S i).proj s) := rfl

open Classical

theorem proj_split (s : Set ι) :
    P.split.proj s = P.map P (fun i => if i ∈ s then aid (X i) else 0) := rfl

theorem split_proj (s : Set ι) (i) :
    P.split.proj s ≫ₐ P.proj i = if i ∈ s then P.proj i else 0 := by
  rw [proj_split, map_proj]
  split <;> simp

theorem incl_split (s : Set ι) (i) :
    P.incl i ≫ₐ P.split.proj s = if i ∈ s then P.incl i else 0 := by
  rw [proj_split, incl_map]
  split <;> simp

theorem split_singleton (i) :
    P.split.proj {i} = P.proj i ≫ₐ P.incl i := by
  refine P.ext_out fun j => ?_
  rw [incl_split, ← Mor.seq_assoc]
  by_cases h : j = i
  · subst j; rw [diag]; simp
  · simp [h, P.off h]

variable [Abel C]

theorem part_mix (S : ∀ i, Split (X i) κ) (s : Set κ) :
    (P.mix S).part s = P.collect (fun i => (S i).part s) := by
  simpa [Split.part, proj_mix] using P.map_push_collect P (fun i => (S i).proj s) (fun _ => ⊤)

theorem part_split (s : Set ι) :
    P.split.part s = P.collect (fun i => if i ∈ s then ⊤ else ⊥) := by
  rw [split, part_mix]
  simp only [Split.part_single]

theorem mem_part_split (s : Set ι) (x : El A) :
    x ∈ P.split.part s ↔ ∀ i ∉ s, P.proj i x = 0 := by
  rw [part_split, mem_collect]
  apply forall_congr'; intro i
  by_cases h : i ∈ s <;> simp [h]

theorem block_split (i) : P.split.block i = (P.incl i).range := by
  rw [Split.block, Split.part, split_singleton]
  apply le_antisymm (Mor.range_seq_le _ _)
  conv_lhs => rw [← Mor.aid_seq (P.incl i), ← P.diag i, Mor.seq_assoc]
  exact Mor.range_seq_le _ _

def assemble (L : ∀ i, Layout (X i) κ) : Layout A κ :=
  (Layout.pi L).post P.iso.inv.asRel

theorem map_assemble (L : ∀ i, Layout (X i) κ) {μ : Type*} (f : κ → μ) :
    (P.assemble L).map f = P.assemble (fun i => (L i).map f) := rfl

theorem image_assemble (L : ∀ i, Layout (X i) κ) (k) :
    (P.assemble L).image k = P.collect (fun i => (L i).image k) := by
  simp [assemble, collect]

/-- The relation of an assembled layout is given componentwise. -/
theorem rel_assemble (L : ∀ i, Layout (X i) κ)
    (x : El (bipro fun i => (L i).obj)) (y : El A) :
    (P.assemble L).pack x y ↔
      ∀ i, (L i).pack (bipro.proj (fun i => (L i).obj) i x) (P.proj i y) := by
  change (∃ z, (RelA.pi (fun i => (L i).pack)) x z ∧ P.iso.inv z = y) ↔ _
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [← Mor.seq_apply, iso_inv_proj]
    exact hz i
  · intro h
    refine ⟨P.iso.hom y, fun i => ?_, by simp⟩
    rw [← Mor.seq_apply, iso_hom_proj]
    exact h i

end
end BiproData.On

variable [Abel C] {B : C}

theorem Layout.defect_iso (ℓ : Length C ℝ) (L : Layout A κ) (e : IsoA A B) :
    (L.post e.hom.asRel).defect ℓ = L.defect ℓ := by
  apply le_antisymm
  · exact (L.defect_post ℓ e.hom.asRel).trans_eq <| by
      rw [RelA.defect_isIso _ e.hom_isIso, add_zero]
  · have h := (L.post e.hom.asRel).defect_post (ℓ := ℓ) e.inv.asRel
    simpa [← RelA.seq_asRel, RelA.defect_isIso _ e.inv_isIso] using h

open BiproData

variable [Fintype ι] (P : On X A) {ℓ : Length C ℝ}

theorem BiproData.On.defect_assemble (ℓ : Length C ℝ) (L : ∀ i, Layout (X i) κ) :
    (P.assemble L).defect ℓ = ∑ i, (L i).defect ℓ :=
  ((Layout.pi L).defect_iso ℓ P.iso.symm).trans (Layout.defect_pi ..)

theorem Layout.Aligns.assemble {L L' : ∀ i, Layout (X i) κ} {ε : ι → ℝ}
    (h : ∀ i, (L i).Aligns ℓ (L' i) (ε i)) :
    (P.assemble L).Aligns ℓ (P.assemble L') (∑ i, ε i) :=
  (pi h).post _

theorem Layout.Refines.assemble {μ : Type*} {L : ∀ i, Layout (X i) κ} {L' : ∀ i, Layout (X i) μ}
    {f : κ → μ} {ε : ι → ℝ}
    (h : ∀ i, (L i).Refines ℓ (L' i) f (ε i)) :
    (P.assemble L).Refines ℓ (P.assemble L') f (∑ i, ε i) :=
  (pi h).post _

/-- To cover up to ε total, bound the codimension on each summand. -/
theorem BiproData.On.codim_le {δ : ι → ℝ} (T : Sb A)
    (h : ∀ i, ℓ (X i) - ℓ.sb ((P.incl i).pull T) ≤ δ i) :
    ℓ A - ℓ.sb T ≤ ∑ i, δ i := by
  have h' : P.collect (fun i => (P.incl i).pull T) ≤ T :=
    P.collect_le.mpr fun i => le_rfl
  refine (sub_le_sub_left (ℓ.sb_mono h') _).trans ?_
  rw [P.length_eq ℓ, P.sb_collect, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem BiproData.On.codim_le_mul {r : ℝ} (T : Sb A)
    (h : ∀ i, ℓ (X i) - ℓ.sb ((P.incl i).pull T) ≤ r * ℓ (X i)) :
    ℓ A - ℓ.sb T ≤ r * ℓ A := by
  simpa only [← Finset.mul_sum, ← P.length_eq ℓ] using P.codim_le T h

theorem Length.Spans.collect {S : ∀ i, κ → Sb (X i)} {δ : ι → ℝ}
    (h : ∀ i, ℓ.Spans (S i) (δ i)) :
    ℓ.Spans (fun k => P.collect (fun i => S i k)) (∑ i, δ i) :=
  fun T ht => P.codim_le T (fun i => h i _ (fun k => P.collect_le.mp (ht k) i))

end OAI.NumberTheory.Langlands
