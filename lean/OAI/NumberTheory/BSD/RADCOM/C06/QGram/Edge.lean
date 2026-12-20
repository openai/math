module

public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Eul
open scoped Quaternion

/-- A request for a quaternionic test: tail a, head b, unit label q.
The colors of a and b may be the same or different.
-/
@[ext] structure Edge where
  a : ℕ
  b : ℕ
  q : ℍ
  ne : a ≠ b
  unit : ‖q‖ = 1

namespace Edge

instance : DecidableEq Edge := Classical.typeDecidableEq _

variable (e : Edge)

/-- Marker footprint. -/
def supp : Finset ℕ := {e.a, e.b}

@[simp] lemma a_mem : e.a ∈ e.supp := by simp [supp]
@[simp] lemma b_mem : e.b ∈ e.supp := by simp [supp]

lemma supp_nonempty : e.supp.Nonempty := ⟨_, e.a_mem⟩

@[simp] lemma card_supp : e.supp.card = 2 := by simp [supp, e.ne]

lemma ne_of_disjoint {e f : Edge} (h : Disjoint e.supp f.supp) : e ≠ f := by
  rintro rfl
  exact Finset.disjoint_left.mp h e.a_mem e.a_mem

/-- Reverse edge. -/
def rev : Edge := ⟨e.b, e.a, star e.q, e.ne.symm, by rw [norm_star, e.unit]⟩

@[simp] lemma rev_a : e.rev.a = e.b := rfl
@[simp] lemma rev_b : e.rev.b = e.a := rfl
@[simp] lemma rev_q : e.rev.q = star e.q := rfl
@[simp] lemma rev_rev : e.rev.rev = e := by ext1 <;> simp
@[simp] lemma rev_supp : e.rev.supp = e.supp := by ext; simp [supp, or_comm]

/-- `f` is one of the two possible readings of `e`. This allows us not to insist
that the test at `rev e` is identified in any way with the test at `e`. -/
def Reads (e f : Edge) : Prop := f = e ∨ f = e.rev

lemma reads_self : e.Reads e := .inl rfl
lemma reads_rev : e.Reads e.rev := .inr rfl

variable {e f : Edge}

lemma Reads.supp (h : e.Reads f) : f.supp = e.supp := by rcases h with rfl | rfl <;> simp
lemma Reads.rev (h : e.Reads f) : e.Reads f.rev := by
  rcases h with rfl | rfl
  · exact reads_rev _
  rw [rev_rev]
  exact reads_self _

end Edge

/-- Footprint of a set of tests. -/
def footprint (S : Finset Edge) : Finset ℕ := S.biUnion Edge.supp

variable {s t : Finset ℕ} {S T : Finset Edge} {e : Edge}

lemma supp_subset (h : e ∈ S) : e.supp ⊆ footprint S := fun _ hi =>
  Finset.mem_biUnion.mpr ⟨e, h, hi⟩

lemma footprint_mono (h : S ⊆ T) : footprint S ⊆ footprint T := by
  intro i hi
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
  exact supp_subset (h he) hi

lemma disjoint_of_footprint (h : Disjoint (footprint S) (footprint T)) : Disjoint S T :=
  Finset.disjoint_left.mpr fun e he he' =>
    Finset.disjoint_left.mp h (supp_subset he e.a_mem) (supp_subset he' e.a_mem)

@[simp] lemma footprint_empty : footprint ∅ = ∅ := by simp [footprint]
@[simp] lemma footprint_singleton (e : Edge) : footprint {e} = e.supp := by simp [footprint]

@[simp] lemma footprint_union (S T : Finset Edge) : footprint (S ∪ T) = footprint S ∪ footprint T :=
  Finset.union_biUnion

@[simp] lemma footprint_insert (e : Edge) (S : Finset Edge) :
    footprint (insert e S) = e.supp ∪ footprint S := by simp [footprint]

/-- Valid batch of tests: footprints pairwise disjoint. -/
def Batch (S : Finset Edge) : Prop := (S : Set Edge).PairwiseDisjoint Edge.supp

/-- Fresh batch, avoiding old markers s. -/
structure Fresh (s : Finset ℕ) (S : Finset Edge) : Prop where
  batch : Batch S
  disjoint : Disjoint s (footprint S)

namespace Batch

lemma subset (hT : Batch T) (h : S ⊆ T) : Batch S :=
  Set.PairwiseDisjoint.subset hT h

@[simp] lemma empty : Batch ∅ := by simp [Batch]
@[simp] lemma singleton (e : Edge) : Batch {e} := by simp [Batch]

lemma union (hS : Batch S) (hT : Batch T) (hd : Disjoint (footprint S) (footprint T)) :
    Batch (S ∪ T) := by
  rw [Batch, Finset.coe_union, Set.pairwiseDisjoint_union]
  exact ⟨hS, hT, fun _ hi _ hj _ => hd.mono (supp_subset hi) (supp_subset hj)⟩

lemma insert (hS : Batch S) (hd : Disjoint e.supp (footprint S)) : Batch (insert e S) := by
  have := (singleton e).union hS (by simpa)
  simpa using this

lemma disjoint_footprint (h : Batch (S ∪ T)) (hd : Disjoint S T) :
    Disjoint (footprint S) (footprint T) := by
  refine Finset.disjoint_left.mpr fun i his hit => ?_
  obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp his
  obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.mp hit
  have hne : e ≠ f := by
    rintro rfl
    exact Finset.disjoint_left.mp hd he hf
  have hef : Disjoint e.supp f.supp :=
    h (Finset.mem_union_left T he) (Finset.mem_union_right S hf) hne
  exact Finset.disjoint_left.mp hef hie hif

lemma fresh (h : Batch S) : Fresh ∅ S := ⟨h, by simp⟩

end Batch

namespace Fresh

lemma subset (hT : Fresh s T) (h : S ⊆ T) : Fresh s S :=
  ⟨hT.batch.subset h, hT.disjoint.mono_right (footprint_mono h)⟩

lemma mono (h : Fresh t S) (hst : s ⊆ t) : Fresh s S :=
  ⟨h.batch, h.disjoint.mono_left hst⟩

@[simp] lemma old_empty : Fresh ∅ S ↔ Batch S := ⟨batch, Batch.fresh⟩

@[simp] lemma empty (s) : Fresh s ∅ := ⟨Batch.empty, by simp⟩

@[simp] lemma singleton : Fresh s {e} ↔ Disjoint s e.supp :=
  ⟨fun h => by simpa using h.disjoint, fun h => ⟨Batch.singleton _, by simpa⟩⟩

@[simp] lemma old_union : Fresh (s ∪ t) S ↔ Fresh s S ∧ Fresh t S := by
  constructor
  · exact fun h => ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩
  · rintro ⟨h, k⟩
    exact ⟨h.batch, Finset.disjoint_union_left.mpr ⟨h.disjoint, k.disjoint⟩⟩

lemma union (h : Fresh s S) (k : Fresh s T)
    (hd : Disjoint (footprint S) (footprint T)) : Fresh s (S ∪ T) := by
  refine ⟨h.batch.union k.batch hd, ?_⟩
  rw [footprint_union, Finset.disjoint_union_right]
  exact ⟨h.disjoint, k.disjoint⟩

lemma append (h : Fresh s S) (k : Fresh (s ∪ footprint S) T) : Fresh s (S ∪ T) :=
  h.union (old_union.mp k).1 (old_union.mp k).2.disjoint

lemma tail (h : Fresh s (S ∪ T)) (hd : Disjoint S T) : Fresh (s ∪ footprint S) T :=
  let ht := h.subset Finset.subset_union_right
  old_union.mpr ⟨ht, ht.batch, h.batch.disjoint_footprint hd⟩

lemma insert (h : Fresh s S) (hd : Disjoint (s ∪ footprint S) e.supp) :
    Fresh s (insert e S) := by
  have ha := h.append (singleton.mpr hd)
  rw [Finset.union_comm] at ha
  simpa using ha

end Fresh

/-! ## Supply of fresh edges -/

lemma exists_mark (s : Finset ℕ) (c : Color) : ∃ i, color i = c ∧ i ∉ s := by
  have h : {i | color i = c}.Infinite := Set.infinite_coe_iff.mp (by
    change Infinite {i // color i = c}
    infer_instance)
  exact h.exists_notMem_finset s

lemma exists_edge (s : Finset ℕ) (c d : Color) {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ e : Edge, Disjoint s e.supp ∧ color e.a = c ∧ color e.b = d ∧ e.q = q := by
  obtain ⟨a, ha, ha'⟩ := exists_mark s c
  obtain ⟨b, hb, hb'⟩ := exists_mark (insert a s) d
  rw [Finset.mem_insert, not_or] at hb'
  exact ⟨⟨a, b, q, Ne.symm hb'.1, hq⟩, by simp [Edge.supp, ha', hb'.2], ha, hb, rfl⟩

variable {ι : Type*}

/-- Pairwise disjoint fresh edges. -/
structure FreshFamily (s : Finset ℕ) (e : ι → Edge) : Prop where
  disjoint (i) : Disjoint s (e i).supp
  pair : Pairwise fun i j => Disjoint (e i).supp (e j).supp

namespace FreshFamily
variable {E : ι → Edge}

lemma inj (h : FreshFamily s E) : Function.Injective E :=
  fun _ _ he => by_contradiction fun hn => Edge.ne_of_disjoint (h.pair hn) he

lemma mono (h : FreshFamily t E) (hst : s ⊆ t) : FreshFamily s E :=
  ⟨fun i => (h.disjoint i).mono_left hst, h.pair⟩

lemma image (h : FreshFamily s E) (u : Finset ι) : Fresh s (u.image E) := by
  constructor
  · rw [Batch, Finset.coe_image]
    apply Set.Pairwise.image
    intro i _ j _ hij
    exact h.pair hij
  · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.disjoint_left.mp (h.disjoint j) hi hie

lemma sep (h : FreshFamily s E) {u v : Finset ι} (hd : Disjoint u v) :
    Disjoint (footprint (u.image E)) (footprint (v.image E)) := by
  classical
  have ht := (h.image (u ∪ v)).batch
  rw [Finset.image_union] at ht
  exact ht.disjoint_footprint ((Finset.disjoint_image h.inj).mpr hd)

end FreshFamily

lemma exists_marks [Countable ι] (s : Finset ℕ) (c : ι → Color) :
    ∃ f : ι → ℕ, Function.Injective f ∧ (∀ i, color (f i) = c i) ∧ ∀ i, f i ∉ s := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i => (c i).axis (s.sup id + 1 + g i), ?_, fun _ => color_axis .., ?_⟩
  · intro i j h
    have := congrArg (fun x => x / 2) h
    exact hg (by simpa using this)
  · intro i h
    have h₁ := Finset.le_sup (f := id) h
    simp only [id_eq] at h₁
    have h₂ := (c i).axis_div_two (s.sup id + 1 + g i)
    omega

lemma exists_edges [Countable ι] (s : Finset ℕ) (c d : ι → Color)
    {q : ι → ℍ} (hq : ∀ i, ‖q i‖ = 1) :
    ∃ E : ι → Edge, FreshFamily s E ∧ (∀ i, color (E i).a = c i) ∧
      (∀ i, color (E i).b = d i) ∧ (∀ i, (E i).q = q i) := by
  obtain ⟨f, hf, hc, hs⟩ := exists_marks s (Sum.elim c d)
  refine ⟨fun i => ⟨f (.inl i), f (.inr i), q i, hf.ne (by simp), hq i⟩, ?_,
    fun i => hc (.inl i), fun i => hc (.inr i), fun _ => rfl⟩
  constructor
  · simp [Edge.supp, hs]
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    simp [Edge.supp, hf.eq_iff, hij]

end OAI.NumberTheory.BSD.RADCOM.Eul
