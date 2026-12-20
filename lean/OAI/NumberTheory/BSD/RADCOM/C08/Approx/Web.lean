module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Graph

/-!
# Sparse graph bookkeeping
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

variable {I : Type} {d : ℕ}

namespace Web

variable (G : Web I d)

def patch (s : I → ℕ) (i : I) := s '' (G.nb i : Set I)

lemma patch_self (s : I → ℕ) (i : I) : s i ∈ G.patch s i := ⟨i,G.refl i,rfl⟩

lemma patch_sub (s : I → ℕ) (i : I) : G.patch s i ⊆ Set.range s :=
  Set.image_subset_range _ _

lemma clash [Fintype I] {s : I → ℕ} (inj : Function.Injective s) (i : I) :
    ∑ j, mark (¬Disjoint (G.patch s i) (G.patch s j)) ≤ (d : ℝ)^2 := by
  rw [sum_mark]
  norm_cast
  let t := (G.nb i).biUnion G.nb
  have sub : univ.filter (fun j ↦ ¬Disjoint (G.patch s i) (G.patch s j)) ⊆ t := by
    intro j hj
    obtain ⟨_,⟨k,hk,rfl⟩,l,hl,h⟩ := Set.not_disjoint_iff.mp (mem_filter.mp hj).2
    obtain rfl := inj h
    exact mem_biUnion.mpr ⟨_,hk,G.symm hl⟩
  rw [sq]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ d (fun j _ ↦ G.degree j)).trans
    (Nat.mul_le_mul_right _ (G.degree i)))


variable [LinearOrder I]

def Arc (i j : I) : Prop := i ≤ j ∧ j ∈ G.nb i

lemma self (i : I) : G.Arc i i := ⟨le_rfl,G.refl i⟩

lemma exists_cover (i : I) :
    ∃ f : Fin d → I, ∀ j, G.Arc i j ↔ ∃ k, f k = j := by
  let t := (G.nb i).filter (i ≤ ·)
  have mem j : G.Arc i j ↔ j ∈ t := and_comm.trans mem_filter.symm
  have : Nonempty ↥t := ⟨⟨i,(mem i).mp (G.self i)⟩⟩
  have h : Fintype.card ↥t ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_filter_le ..).trans (G.degree i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun k ↦ (Function.invFun e k).val, fun j ↦ (mem j).trans ⟨fun hj ↦ ?_, ?_⟩⟩
  · obtain ⟨k,hk⟩ := Function.invFun_surjective e.injective ⟨j,hj⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k,rfl⟩
    exact (Function.invFun e k).property

def nbr (i : I) : Fin d → I := (G.exists_cover i).choose

lemma nbr_arc (i : I) (k) : G.Arc i (G.nbr i k) :=
  ((G.exists_cover i).choose_spec _).mpr ⟨k,rfl⟩

lemma cover {i j} (h : G.Arc i j) : ∃ k, G.nbr i k = j :=
  ((G.exists_cover i).choose_spec j).mp h

variable [Fintype I]

def edges : Finset (I × I) := {e | e.1 < e.2 ∧ e.2 ∈ G.nb e.1}

lemma edge {e : I × I} : e ∈ G.edges ↔ e.1 < e.2 ∧ e.2 ∈ G.nb e.1 := by
  simp [edges]

def ends (s : I → ℕ) (e : I × I) : Set ℕ := {s e.1, s e.2}

/-- Remove few edges meeting a region. -/
lemma remove [Nonempty I] {s : I → ℕ} (inj : Function.Injective s)
    (t : Finset ℕ) :
    ∃ gone : Finset (I × I), #gone ≤ #t * (2*d) ∧
      ∀ e ∈ G.edges, e ∉ gone → Disjoint (ends s e) (t : Set ℕ) := by
  let inc i := ((G.nb i).image fun j ↦ (i,j)) ∪ ((G.nb i).image fun j ↦ (j,i))
  have count i : #(inc i) ≤ 2*d := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      (card_image_le.trans (G.degree i)) (card_image_le.trans (G.degree i)))
  refine ⟨t.biUnion (fun x ↦ inc (Function.invFun s x)),
    card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ count _), ?_⟩
  rintro ⟨i,j⟩ hij h
  have hj := (G.edge.mp hij).2
  rw [ends, Set.disjoint_insert_left, Set.disjoint_singleton_left]
  constructor
  · intro hi
    refine h (mem_biUnion.mpr ⟨s i,hi,?_⟩)
    rw [Function.leftInverse_invFun inj i]
    exact mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)
  · intro hm
    refine h (mem_biUnion.mpr ⟨s j,hm,?_⟩)
    rw [Function.leftInverse_invFun inj j]
    exact mem_union_right _ (mem_image.mpr ⟨i,G.symm hj,rfl⟩)

end Web
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
