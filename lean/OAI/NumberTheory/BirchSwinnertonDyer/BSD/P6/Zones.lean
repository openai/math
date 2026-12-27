module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Embedding.Set

/-!
# Disjoint splits of finite zones of axes

A tiny language for coherent passive enlargement without casts for associativity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

variable {s t u v w : Finset ℝ}

structure SplitZone (s t w : Finset ℝ) : Prop where
  disjoint : Disjoint s t
  union_eq : s ∪ t = w

/-- Embedding of axes of one zone into a larger zone. -/
def incZone (h : s ⊆ t) : ↥s ↪ ↥t :=
  ⟨fun x => ⟨x, h x.property⟩, fun _ _ h' => Subtype.ext (congrArg (Subtype.val (p := (· ∈ t))) h')⟩

@[simp] lemma coe_incZone (h : s ⊆ t) (x : ↥s) : (incZone h x : ℝ) = x := rfl

lemma incZone_mk (h : s ⊆ t) {x} (hx : x ∈ s) :
    incZone h ⟨x, hx⟩ = ⟨x, h hx⟩ := rfl

@[simp] lemma incZone_refl : incZone (show s ⊆ s from le_rfl) = .refl _ := rfl

@[simp] lemma incZone_trans (h₁ : s ⊆ t) (h₂ : t ⊆ u) :
    (incZone h₁).trans (incZone h₂) = incZone (h₁.trans h₂) := rfl

@[simp] lemma incZone_incZone (h₁ : s ⊆ t) (h₂ : t ⊆ u) (x) :
    incZone h₂ (incZone h₁ x) = incZone (h₁.trans h₂) x := rfl

lemma incZone_strictMono (h : s ⊆ t) : StrictMono (incZone h) := fun _ _ h' => h'

lemma mem_range_incZone (h : s ⊆ t) (x : ↥t) :
    x ∈ Set.range (incZone h) ↔ (x : ℝ) ∈ s := by
  constructor
  · rintro ⟨y,rfl⟩; exact y.property
  · intro hx; exact ⟨⟨x,hx⟩,rfl⟩

namespace SplitZone

variable (h : SplitZone s t w)
include h

lemma symm : SplitZone t s w :=
  ⟨h.disjoint.symm, (Finset.union_comm ..).trans h.union_eq⟩

lemma sub_left : s ⊆ w := h.union_eq ▸ Finset.subset_union_left
lemma sub_right : t ⊆ w := h.symm.sub_left

lemma mem {x} : x ∈ w ↔ x ∈ s ∨ x ∈ t := h.union_eq ▸ Finset.mem_union

lemma notMem_right {x} (hx : x ∈ s) : x ∉ t := Finset.disjoint_left.mp h.disjoint hx
lemma notMem_left {x} (hx : x ∈ t) : x ∉ s := h.symm.notMem_right hx

lemma card : w.card = s.card + t.card :=
  h.union_eq ▸ Finset.card_union_of_disjoint h.disjoint

lemma sdiff_left : w \ s = t := by
  ext
  rw [Finset.mem_sdiff, h.mem]
  exact ⟨fun a => a.1.resolve_left a.2, fun a => ⟨.inr a,h.notMem_left a⟩⟩

lemma sdiff_right : w \ t = s := h.symm.sdiff_left

lemma range_disjoint :
    Disjoint (Set.range (incZone h.sub_left)) (Set.range (incZone h.sub_right)) := by
  simp only [Set.disjoint_left, mem_range_incZone]
  exact fun {_} => h.notMem_right

lemma range_union : Set.range (incZone h.sub_left) ∪ Set.range (incZone h.sub_right) = Set.univ := by
  ext x; rw [Set.mem_union, mem_range_incZone, mem_range_incZone, ← h.mem]; simp

@[elab_as_elim]
lemma casesOnAxis {motive : ↥w → Prop} (x : ↥w)
    (left : ∀ x, motive (incZone h.sub_left x))
    (right : ∀ x, motive (incZone h.sub_right x)) : motive x := by
  rcases h.mem.mp x.property with hl|hr
  · exact left ⟨x,hl⟩
  · exact right ⟨x,hr⟩

lemma unique_left (h' : SplitZone u t w) : s = u :=
  h.sdiff_right.symm.trans h'.sdiff_right

lemma unique_right (h' : SplitZone s u w) : t = u :=
  h.symm.unique_left h'.symm

lemma unique (h' : SplitZone s t u) : w = u :=
  h.union_eq.symm.trans h'.union_eq

omit h

lemma union (hd : Disjoint s t) : SplitZone s t (s ∪ t) := ⟨hd,rfl⟩

lemma sdiff (h : s ⊆ t) : SplitZone s (t \ s) t :=
  (show SplitZone (t \ s) s t from ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h⟩).symm

lemma empty_left (s) : SplitZone ∅ s s := ⟨by simp, by simp⟩

lemma empty_right (s) : SplitZone s ∅ s := (empty_left _).symm

lemma insert {x} (hx : x ∉ s) : SplitZone {x} s (insert x s) := ⟨by simpa, by simp⟩

lemma assoc (h : SplitZone s t u) (k : SplitZone u v w) :
    SplitZone t v (t ∪ v) ∧ SplitZone s (t ∪ v) w := by
  refine ⟨union (k.disjoint.mono_left h.sub_right), ⟨?_,?_⟩⟩
  · exact Finset.disjoint_union_right.mpr ⟨h.disjoint, k.disjoint.mono_left h.sub_left⟩
  · rw [← Finset.union_assoc, h.union_eq, k.union_eq]

lemma assoc_sdiff (h : SplitZone s t u) (k : SplitZone u v w) :
    SplitZone t v (w \ s) ∧ SplitZone s (w \ s) w := by
  obtain ⟨ha,hb⟩ := h.assoc k
  rw [hb.sdiff_left]
  exact ⟨ha,hb⟩

lemma chain (h : s ⊆ t) (k : t ⊆ u) : SplitZone (t \ s) (u \ t) (u \ s) :=
  ((sdiff h).assoc_sdiff (sdiff k)).1

lemma restrict (h : SplitZone s t w) (k : u ⊆ w) : SplitZone (u ∩ s) (u ∩ t) u :=
  ⟨h.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right, by
    rw [← Finset.inter_union_distrib_left, h.union_eq, Finset.inter_eq_left.mpr k]⟩

end SplitZone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
