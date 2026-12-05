module

public import OAI.DifferentialTopology.Handles.AttachmentHomology

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X D : Type}
 [TopologicalSpace X]
 [TopologicalSpace D]

variable {I : Type}
abbrev indexedCopies (I D : Type) := Σ _ : I, D

open Classical

def selectComponents (f : I → D → X) (a : D) (s : Finset I) (x : indexedCopies I D) :=
 if x.1 ∈ s then f x.1 x.2 else f x.1 a

def selectComponent (a : D) (i : I) (x : indexedCopies I D) :=
 if x.1 = i then x.2 else a

lemma isOpen_sigma_index (s : Set I) :
 IsOpen {x : indexedCopies I D | x.1 ∈ s} :=
 isOpen_sigma_iff.mpr fun _ =>
  isOpen_iff_mem_nhds.mpr fun _ m => Eventually.of_forall fun _ => m

variable {f : I → D → X}

lemma selectComponents_cont (c : ∀ i, Continuous (f i)) (a : D) (s) : Continuous
    (selectComponents f a s) := by
 rw [continuous_sigma_iff]
 intro i
 by_cases w : i ∈ s
 · simpa only [selectComponents, w, ite_true] using c i
 simp [selectComponents, w, continuous_const]

lemma selectComponent_cont (a : D) (i : I) : Continuous (selectComponent a i) := by
 rw [continuous_sigma_iff]
 intro k
 by_cases w : k = i <;> simp [selectComponent, w, continuous_id', continuous_const]

lemma selectComponents_empty [Nonempty X] (a : D) (d : SphereExtensionProperty X 1) :
    inducedMapH₂ (selectComponents f a ∅) = 0 := by
 obtain ⟨x⟩ := ‹Nonempty X›
 let p i := (d.joined (f i a) x).somePath
 let g (y : timeParameter × indexedCopies I D) := p y.2.1 y.1
 have c : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((p z.2.1).continuous.comp continuous_fst).continuousAt.congr
       ((continuous_snd.continuousAt (x := z)).eventually
          ((isOpen_sigma_index ({z.2.1} : Set I)).mem_nhds (mem_singleton z.2.1))
          |>.mono fun y m => by
            dsimp [g]; rw [ show y.2.1 = z.2.1 from m])
 have w := homotopicOn_of_unitInterval (f := selectComponents f a ∅) c
    (fun y => by simp [g, selectComponents])
    (g := fun _ => x)
    (fun y => by exact (p y.1).target)
 rw [inducedMapH₂_homotopicOn w, inducedMapH₂_const]

lemma inducedMap_selectComponents [Nonempty X] (a : D) (d : SphereExtensionProperty X 1)
    (c : ∀ i, Continuous (f i)) (s : Finset I)
    (y : reducedH₂ (indexedCopies I D)) :
 inducedMapH₂ (selectComponents f a s) y = ∑ i ∈ s, inducedMapH₂ (f i) (inducedMapH₂ (selectComponent a i) y) := by
 induction s using Finset.induction with
 | empty => simp [selectComponents_empty a d]
 | @insert i s n e =>
    rw [Finset.sum_insert n,←e,←sub_eq_iff_eq_add, inducedMapH₂_comp (selectComponent_cont a i) (c _)]
    convert! inducedMap_sub_eq_on_cover ?_ (selectComponents_cont c a (insert i s)) (selectComponents_cont c a s)
       ((c i).comp (selectComponent_cont a i))
       (continuous_const (y := f i a))
       (A := {z : indexedCopies I D | z.1 ∈ ({i} : Set I)ᶜ})
       (B := {z : indexedCopies I D | z.1 ∈ ({i} : Set I)}) ?_ ?_ ?_ ?_ y using 1
    · simp [inducedMapH₂_const]
    · rw [(isOpen_sigma_index _).interior_eq, (isOpen_sigma_index _).interior_eq]; exact fun _ _ => or_comm.mp (Classical.em _)
    · exact fun z m => by simp [selectComponents, show z.1 ≠ i from m]
    · exact fun z m => by simp [selectComponent, show z.1 ≠ i from m]
    · rintro z e; simp [selectComponents, selectComponent, show z.1 = i from e]
    · exact fun z m => by simp [selectComponents, n, show z.1 = i from m]

lemma inducedMap_sigma_eq_sum [Nonempty X] [Fintype I] (d : SphereExtensionProperty X 1)
     {p : indexedCopies I D → X} (c : Continuous p) (a : D)
     (y : reducedH₂ (indexedCopies I D)) :
 inducedMapH₂ p y = ∑ i, inducedMapH₂ (fun z => p ⟨i, z⟩) (inducedMapH₂ (selectComponent a i) y) := by
 convert! inducedMap_selectComponents a d (continuous_sigma_iff.mp c) Finset.univ y using 3
 exact funext fun z => by simp [selectComponents]

end DifferentialTopology.Handles

end

end

end OAI
