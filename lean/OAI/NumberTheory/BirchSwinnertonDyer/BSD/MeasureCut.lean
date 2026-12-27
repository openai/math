module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Order.CompleteLattice.Finset

/-!
# Boolean actions of measurable sets

Finitely additive Boolean actions by projections, with no continuity
hypotheses. Used for phase masks on pinned objects in finite realizations.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Action of measurable sets by projections (data outside measurable sets
don't matter). -/
structure MCut (Ω : Type*) [MeasurableSpace Ω] (X : C) where
  cut : Set Ω → (X ⟶ X)
  empty : cut ∅ = 0
  univ : cut Set.univ = 𝟙 X
  compl : ∀ {s}, MeasurableSet s → cut sᶜ = 𝟙 X - cut s
  inter : ∀ {s t}, MeasurableSet s → MeasurableSet t → cut (s ∩ t) = cut s ≫ cut t

namespace MCut

attribute [simp] empty univ

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {X Y Z : C}
  {s t : Set Ω}

/-- The pushforward action; acts through preimage of measurable sets. -/
def push (P : MCut Ω X) {f : Ω → Ω'} (hf : Measurable f) : MCut Ω' X where
  cut s := P.cut (f ⁻¹' s)
  empty := P.empty
  univ := P.univ
  compl hs := P.compl (hf hs)
  inter hs ht := P.inter (hf hs) (hf ht)

lemma push_cut (P : MCut Ω X) {f : Ω → Ω'} (hf : Measurable f) (s : Set Ω') :
    (P.push hf).cut s = P.cut (f ⁻¹' s) := rfl

/-- Apply an additive functor. -/
def map (P : MCut Ω X) (F : C ⥤ D) [F.Additive] : MCut Ω (F.obj X) where
  cut s := F.map (P.cut s)
  empty := by rw [P.empty, F.map_zero]
  univ := by rw [P.univ, F.map_id]
  compl hs := by rw [P.compl hs, F.map_sub, F.map_id]
  inter hs ht := by rw [P.inter hs ht, F.map_comp]

lemma map_cut (P : MCut Ω X) (F : C ⥤ D) [F.Additive] :
    (P.map F).cut s = F.map (P.cut s) := rfl

/-- The arrow intertwines the actions for all measurable sets. -/
def Twine (P : MCut Ω X) (Q : MCut Ω Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃s⦄, MeasurableSet s → P.cut s ≫ f = f ≫ Q.cut s

/-- Action concentrated on a set. -/
def Supported (P : MCut Ω X) (A : Set Ω) : Prop :=
  ∀ ⦃s⦄, MeasurableSet s → Disjoint s A → P.cut s = 0

section algebra

variable (P : MCut Ω X)

@[reassoc]
lemma idem (hs : MeasurableSet s) :
    P.cut s ≫ P.cut s = P.cut s := by
  rw [← P.inter hs hs, Set.inter_self]

@[reassoc]
lemma commute (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.cut s ≫ P.cut t = P.cut t ≫ P.cut s := by
  rw [← P.inter hs ht, ← P.inter ht hs, Set.inter_comm]

lemma twine_cut (hs : MeasurableSet s) : P.Twine P (P.cut s) :=
  fun _ ht ↦ P.commute ht hs

@[reassoc]
lemma of_subset (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    P.cut s ≫ P.cut t = P.cut s := by
  rw [← P.inter hs ht, Set.inter_eq_self_of_subset_left h]

@[reassoc]
lemma of_superset (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    P.cut s ≫ P.cut t = P.cut t := by
  rw [P.commute hs ht, P.of_subset ht hs h]

@[reassoc]
lemma of_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    P.cut s ≫ P.cut t = 0 := by
  rw [← P.inter hs ht, Set.disjoint_iff_inter_eq_empty.mp h, P.empty]

lemma split (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.cut (s ∩ t) + P.cut (s \ t) = P.cut s := by
  rw [Set.sdiff_eq, P.inter hs ht, P.inter hs ht.compl, P.compl ht,
    Preadditive.comp_sub, Category.comp_id, add_sub_cancel]

lemma union (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    P.cut (s ∪ t) = P.cut s + P.cut t := by
  have e : (s ∪ t) \ s = t := Set.union_sdiff_cancel_left
    (Set.disjoint_iff_inter_eq_empty.mp h).subset
  rw [← P.split (hs.union ht) hs, e, Set.union_inter_cancel_left]

lemma biUnion {ι : Type*} {I : Finset ι} {A : ι → Set Ω}
    (hm : ∀ i ∈ I, MeasurableSet (A i))
    (h : (I : Set ι).PairwiseDisjoint A) :
    P.cut (⋃ i ∈ I, A i) = ∑ i ∈ I, P.cut (A i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert i I hi ih =>
    have hm' : ∀ i ∈ I, MeasurableSet (A i) := fun j hj ↦ hm j (Finset.mem_insert_of_mem hj)
    have un := I.measurableSet_biUnion hm'
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
      P.union (hm i (Finset.mem_insert_self ..)) un, ih hm']
    · exact h.subset (Finset.coe_subset.mpr (Finset.subset_insert ..))
    · simp only [Set.disjoint_iUnion_right]
      exact fun j hj ↦ h (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)

lemma iUnion {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hm : ∀ i, MeasurableSet (A i))
    (h : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    P.cut (⋃ i, A i) = ∑ i, P.cut (A i) := by
  simpa using P.biUnion (I := Finset.univ) (fun i _ ↦ hm i) (fun _ _ _ _ hne ↦ h hne)

lemma sum_fiber {ι : Type*} [Fintype ι] {f : Ω → ι}
    (hm : ∀ i, MeasurableSet {w | f w = i}) :
    ∑ i, P.cut {w | f w = i} = 𝟙 X := by
  have e : (⋃ i, {w | f w = i}) = Set.univ := by ext; simp
  rw [← P.iUnion hm, e, P.univ]
  exact fun i j h ↦ Set.disjoint_left.mpr fun _ hi hj ↦ h (hi.symm.trans hj)

lemma supported_univ : P.Supported Set.univ := by
  intro s _ hs
  rw [Set.disjoint_univ.mp hs, P.empty]

end algebra

namespace Twine

variable {P : MCut Ω X} {Q : MCut Ω Y} {R : MCut Ω Z} {f : X ⟶ Y} {g : Y ⟶ Z}

@[reassoc]
lemma comm (hf : P.Twine Q f) (hs : MeasurableSet s) :
    P.cut s ≫ f = f ≫ Q.cut s := hf hs

lemma id (P : MCut Ω X) : P.Twine P (𝟙 X) := by
  intro s _
  simp

lemma comp (hf : P.Twine Q f) (hg : Q.Twine R g) : P.Twine R (f ≫ g) := by
  intro s hs
  rw [hf.comm_assoc hs, hg.comm hs, Category.assoc]

lemma of_epi [Epi f] (hf : P.Twine Q f) (h : P.Twine R (f ≫ g)) :
    Q.Twine R g := by
  intro s hs
  rw [← cancel_epi f, ← hf.comm_assoc hs, h.comm hs, Category.assoc]

lemma of_mono [Mono g] (hg : Q.Twine R g) (h : P.Twine R (f ≫ g)) :
    P.Twine Q f := by
  intro s hs
  rw [← cancel_mono g, Category.assoc, Category.assoc, hg.comm hs, h.comm hs, Category.assoc]

lemma iso {e : X ≅ Y} (h : P.Twine Q e.hom) : Q.Twine P e.inv :=
  h.of_epi (by rw [e.hom_inv_id]; exact .id _)

lemma add {f' : X ⟶ Y} (hf : P.Twine Q f) (hf' : P.Twine Q f') :
    P.Twine Q (f + f') := by
  intro s hs
  rw [Preadditive.comp_add, Preadditive.add_comp, hf hs, hf' hs]

lemma push (hf : P.Twine Q f) {r : Ω → Ω'} (hr : Measurable r) :
    (P.push hr).Twine (Q.push hr) f :=
  fun _ hs ↦ hf (hr hs)

lemma map (hf : P.Twine Q f) (F : C ⥤ D) [F.Additive] :
    (P.map F).Twine (Q.map F) (F.map f) := by
  intro s hs
  rw [map_cut, map_cut, ← F.map_comp, ← F.map_comp, hf hs]

end Twine

namespace Supported

variable {P : MCut Ω X} {A B : Set Ω}

lemma zero (h : P.Supported A) (hs : MeasurableSet s) (u : ∀ w ∈ A, w ∉ s) :
    P.cut s = 0 :=
  h hs (Set.disjoint_right.mpr fun w hw ↦ u w hw)

lemma mono (h : P.Supported A) (hAB : A ⊆ B) : P.Supported B :=
  fun _ hs hd ↦ h hs (Disjoint.mono_right hAB hd)

@[reassoc]
lemma imp (h : P.Supported A) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (u : ∀ w ∈ A, w ∈ s → w ∈ t) :
    P.cut s ≫ P.cut t = P.cut s := by
  have e := P.split hs ht
  rw [P.inter hs ht, h.zero (hs.diff ht) (fun w hw v ↦ v.2 (u w hw v.1)), add_zero] at e
  exact e

lemma congr (h : P.Supported A) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (u : ∀ w ∈ A, w ∈ s ↔ w ∈ t) :
    P.cut s = P.cut t := by
  rw [← h.imp hs ht (fun w hw ↦ (u w hw).mp), P.commute hs ht,
    h.imp ht hs (fun w hw ↦ (u w hw).mpr)]

lemma full (h : P.Supported A) (hs : MeasurableSet s) (u : A ⊆ s) :
    P.cut s = 𝟙 X :=
  (h.congr hs .univ (fun _ hw ↦ iff_of_true (u hw) trivial)).trans P.univ

lemma push {r : Ω → Ω'} {A' : Set Ω'} (h : P.Supported A)
    (hr : Measurable r) (hA : Set.MapsTo r A A') :
    (P.push hr).Supported A' := by
  intro t ht hd
  exact h.zero (hr ht) (fun _ hw ↦ Set.disjoint_right.mp hd (hA hw))

lemma map (h : P.Supported A) (F : C ⥤ D) [F.Additive] :
    (P.map F).Supported A := by
  intro t ht hd
  rw [map_cut, h ht hd, F.map_zero]

lemma epi {Q : MCut Ω Y} {f : X ⟶ Y} [Epi f] (h : P.Supported A) (hf : P.Twine Q f) :
    Q.Supported A := by
  intro t ht hd
  rw [← cancel_epi f, ← hf ht, h ht hd, Limits.zero_comp, Limits.comp_zero]

lemma mono_of {Q : MCut Ω Y} {f : Y ⟶ X} [Mono f] (h : P.Supported A) (hf : Q.Twine P f) :
    Q.Supported A := by
  intro t ht hd
  rw [← cancel_mono f, hf ht, h ht hd, Limits.zero_comp, Limits.comp_zero]

end Supported

lemma supported_iff (P : MCut Ω X) (hs : MeasurableSet s) :
    P.Supported s ↔ P.cut s = 𝟙 X := by
  refine ⟨fun h ↦ h.full hs (Set.Subset.refl _), ?_⟩
  intro h t ht hd
  simpa only [h, Category.comp_id] using P.of_disjoint ht hs hd

end MCut
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
