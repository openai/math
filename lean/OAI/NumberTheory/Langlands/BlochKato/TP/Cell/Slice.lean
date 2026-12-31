module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell

/-!
# Pullback and slices
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC

variable {C D E : Cell R ι}

/-! Pullback by monotone maps on the face poset. -/

section

variable {κ : Type}

@[instance_reducible] def pull (C : Cell R ι) (u : Finset κ → Finset ι)
    (hu : Monotone u) : Cell R κ where
  live s := C.live (u s)
  X s := C.X (u s)
  res a := C.res (hu a)
  convex a b := C.convex (hu a) (hu b)
  res_self s := C.res_self (u s)
  res_res a b := C.res_res (hu a) (hu b)

theorem pull_arr (C : Cell R ι) (u : Finset κ → Finset ι) (hu : Monotone u)
    {s t : Finset κ} (a : s ⊆ t) :
    (C.pull u (@hu)).arr a = C.arr (hu a) := rfl

def Hom.pull (f : C ⟶c D) (u : Finset κ → Finset ι) (hu : Monotone u) :
    C.pull u (@hu) ⟶c D.pull u (@hu) where
  map s := f.map (u s)
  natural a := f.natural (hu a)

theorem Hom.pull_map (f : C ⟶c D) (u : Finset κ → Finset ι) (hu : Monotone u) (s) :
    (f.pull u (@hu)).map s = f.map (u s) := rfl

def pullArr (C : Cell R ι) {u v : Finset κ → Finset ι} (hu : Monotone u) (hv : Monotone v)
    (h : u ≤ v) : C.pull u (@hu) ⟶c C.pull v (@hv) where
  map s := C.arr (h s)
  natural a x := (C.arr_arr _ (hv a) _).trans (C.arr_arr (hu a) _ x).symm

theorem pullArr_map (C : Cell R ι) {u v : Finset κ → Finset ι}
    (hu : Monotone u) (hv : Monotone v) (h : u ≤ v) (s) :
    (C.pullArr (@hu) (@hv) h).map s = C.arr (h s) := rfl

end

/-! Functoriality of `cut`. -/

section
variable {p : Finset ι → Prop} {s t : Finset ι}

/-- Project to a cut at an individual face. -/
def cutAt (C : Cell R ι) (hp : FaceConvex p) (s) :
    C.full s ⟶d (C.cut p (@hp)).full s :=
  piLift fun h ↦ padEval _ h.down.1

theorem cutAt_f (C : Cell R ι) (hp : FaceConvex p) (x) (k) :
    (C.cutAt (@hp) s).f x ⟨k⟩ = x ⟨k.1⟩ := rfl

theorem cutAt_surjective (C : Cell R ι) (hp : FaceConvex p) (s) :
    Surjective (C.cutAt (@hp) s).f := by
  intro y
  by_cases hs : p s
  · exact ⟨fun h ↦ y ⟨⟨h.down, hs⟩⟩, rfl⟩
  · exact ⟨0, funext fun h ↦ (hs h.down.2).elim⟩

theorem cutAt_bijective (C : Cell R ι) (hp : FaceConvex p) (hs : p s) :
    Bijective (C.cutAt (@hp) s).f :=
  ⟨fun _ _ e ↦ funext fun h ↦ congrFun e ⟨⟨h.down, hs⟩⟩, C.cutAt_surjective hp s⟩

theorem cutAt_arr (C : Cell R ι) (hp : FaceConvex p) (hs : p s) (a : s ⊆ t) (x) :
    ((C.cut p (@hp)).arr a).f ((C.cutAt (@hp) s).f x) =
      (C.cutAt (@hp) t).f ((C.arr a).f x) := by
  by_cases hc : C.live s
  · funext ⟨k⟩
    rw [(C.cut p hp).arr_f a ⟨hc, hs⟩, cutAt_f, cutAt_f, C.arr_f _ hc]
    rfl
  · rw [(C.dead hc).elim x 0]; simp

namespace Hom

open Classical in
def cutMap (f : C ⟶c D) (hp : FaceConvex p) (s) :
    (C.cut p (@hp)).full s ⟶d (D.cut p (@hp)).full s :=
  if hs : p s then
    (D.cutAt hp s).comp ((f.map s).comp ((C.cutAt hp s).inv (C.cutAt_bijective hp hs)))
  else 0

theorem cutMap_cutAt (f : C ⟶c D) (hp : FaceConvex p) (s) (x) :
    (f.cutMap (@hp) s).f ((C.cutAt (@hp) s).f x) = (D.cutAt (@hp) s).f ((f.map s).f x) := by
  by_cases hs : p s
  · simp [cutMap, hs]
  · exact funext fun h ↦ (hs h.down.2).elim

def cut (f : C ⟶c D) (p : Finset ι → Prop) (hp : FaceConvex p) :
    C.cut p (@hp) ⟶c D.cut p (@hp) where
  map := f.cutMap hp
  natural {s t} a x := by
    by_cases hs : p s
    · obtain ⟨x, rfl⟩ := C.cutAt_surjective hp s x
      rw [cutMap_cutAt, D.cutAt_arr _ hs, C.cutAt_arr _ hs, cutMap_cutAt, f.natural]
    · have e : x = 0 := funext fun h ↦ (hs h.down.2).elim
      rw [e]; simp

theorem cut_map (f : C ⟶c D) (hp : FaceConvex p) (s) (x) :
    ((f.cut p (@hp)).map s).f ((C.cutAt (@hp) s).f x) = (D.cutAt (@hp) s).f ((f.map s).f x) :=
  cutMap_cutAt ..

theorem cut_app (f : C ⟶c D) (hp : FaceConvex p) (s h k) :
    (f.cut p (@hp)).app s h k = f.app s h.1 k.1 := by
  apply DC.Hom.ext_apply
  intro x
  exact congrFun (f.cut_map hp s (fun _ ↦ x)) ⟨k⟩

@[simp] theorem cut_comp (g : D ⟶c E) (f : C ⟶c D) (hp : FaceConvex p) :
    (g.comp f).cut p (@hp) = (g.cut p (@hp)).comp (f.cut p (@hp)) := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext_apply
  intro x
  obtain ⟨x, rfl⟩ := C.cutAt_surjective hp s x
  simp [cut_map]

end Hom

@[simp] theorem cut_id (C : Cell R ι) (hp : FaceConvex p) :
    C.id.cut p (@hp) = (C.cut p (@hp)).id := by
  apply Hom.ext_app
  intros; rw [Hom.cut_app]; rfl

end

/-! Rows fixing an outside face σ and varying within a set a. -/

open Finset

variable [DecidableEq ι]

theorem mono_union (σ : Finset ι) : Monotone (σ ∪ ·) :=
  fun _ _ h ↦ union_subset_union_right h

omit [DecidableEq ι] in
theorem anti_within (a : Set ι) : Antitone (fun s : Finset ι ↦ (s : Set ι) ⊆ a) :=
  fun _ _ h ht ↦ Set.Subset.trans (coe_subset.mpr h) ht

omit [DecidableEq ι] in
theorem convex_within (a : Set ι) : FaceConvex (fun s : Finset ι ↦ (s : Set ι) ⊆ a) :=
  convex_of_anti (anti_within a)

@[instance_reducible] def row (C : Cell R ι) (σ : Finset ι) (a : Set ι) : Cell R ι :=
  (C.pull _ (mono_union σ)).cut _ (convex_within a)

@[simp] theorem row_live (C : Cell R ι) (σ a s) :
    (C.row σ a).live s ↔ C.live (σ ∪ s) ∧ (s : Set ι) ⊆ a := .rfl

theorem row_X (C : Cell R ι) (σ a s) (h : (C.row σ a).live s) :
    (C.row σ a).X s h = C.X (σ ∪ s) h.1 := rfl

variable {s t σ τ ρ : Finset ι}

theorem row_res (C : Cell R ι) (σ a) (b : s ⊆ t) (h k) :
    (C.row σ a).res b h k = C.res (union_subset_union_right b) h.1 k.1 := rfl

/-- Move cochains to a row at one face. -/
def rowAt (C : Cell R ι) (σ : Finset ι) (a : Set ι) (s) :
    C.full (σ ∪ s) ⟶d (C.row σ a).full s :=
  (C.pull _ (mono_union σ)).cutAt (convex_within a) s

theorem rowAt_f (C : Cell R ι) (σ a s x h) :
    (C.rowAt σ a s).f x ⟨h⟩ = x ⟨h.1⟩ := rfl

theorem rowAt_surjective (C : Cell R ι) (σ a s) : Surjective (C.rowAt σ a s).f :=
  (C.pull _ (mono_union σ)).cutAt_surjective (convex_within a) s

theorem rowAt_bijective (C : Cell R ι) (σ a) (hs : (s : Set ι) ⊆ a) :
    Bijective (C.rowAt σ a s).f :=
  (C.pull _ (mono_union σ)).cutAt_bijective (convex_within a) hs

theorem rowAt_arr (C : Cell R ι) (σ a) (b : s ⊆ t) (x) :
    ((C.row σ a).arr b).f ((C.rowAt σ a s).f x) =
      (C.rowAt σ a t).f ((C.arr (union_subset_union_right b)).f x) := by
  by_cases hs : (s : Set ι) ⊆ a
  · exact (C.pull _ (mono_union σ)).cutAt_arr (convex_within a) hs b x
  · exact funext fun h ↦ (hs (anti_within a b h.down.2)).elim

def Hom.row (f : C ⟶c D) (σ : Finset ι) (a : Set ι) :
    C.row σ a ⟶c D.row σ a :=
  (f.pull _ (mono_union σ)).cut _ (convex_within a)

theorem Hom.row_map (f : C ⟶c D) (σ a s x) :
    ((f.row σ a).map s).f ((C.rowAt σ a s).f x) = (D.rowAt σ a s).f ((f.map (σ ∪ s)).f x) :=
  (f.pull _ (mono_union σ)).cut_map (convex_within a) s x

theorem Hom.row_app (f : C ⟶c D) (σ a s h k) :
    (f.row σ a).app s h k = f.app (σ ∪ s) h.1 k.1 :=
  (f.pull _ (mono_union σ)).cut_app (convex_within a) s h k

@[simp] theorem Hom.row_comp (g : D ⟶c E) (f : C ⟶c D) (σ a) :
    (g.comp f).row σ a = (g.row σ a).comp (f.row σ a) :=
  (g.pull _ (mono_union σ)).cut_comp (f.pull _ (mono_union σ)) (convex_within a)

@[simp] theorem row_id (C : Cell R ι) (σ a) : C.id.row σ a = (C.row σ a).id :=
  (C.pull _ (mono_union σ)).cut_id (convex_within a)

/-- Transition in outside face. -/
def rowArr (C : Cell R ι) (b : σ ⊆ τ) (a : Set ι) :
    C.row σ a ⟶c C.row τ a :=
  (C.pullArr (mono_union σ) (mono_union τ) (fun _ ↦ union_subset_union_left b)).cut _
    (convex_within a)

theorem rowArr_map (C : Cell R ι) (b : σ ⊆ τ) (a s x) :
    ((C.rowArr b a).map s).f ((C.rowAt σ a s).f x) =
      (C.rowAt τ a s).f ((C.arr (union_subset_union_left b)).f x) :=
  (C.pullArr (mono_union σ) (mono_union τ) (fun _ ↦ union_subset_union_left b)).cut_map
    (convex_within a) s x

theorem rowArr_app (C : Cell R ι) (b : σ ⊆ τ) (a s h k) :
    (C.rowArr b a).app s h k = C.res (union_subset_union_left b) h.1 k.1 := by
  apply DC.Hom.ext_apply
  intro x
  have e := congrFun (C.rowArr_map b a s (fun _ ↦ x)) ⟨k⟩
  rw [Hom.map_f _ h, rowAt_f, rowAt_f, C.arr_f _ h.1] at e
  exact e

@[simp] theorem rowArr_self (C : Cell R ι) (σ : Finset ι) (a) :
    C.rowArr (le_rfl : σ ⊆ σ) a = (C.row σ a).id := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext_apply
  intro x
  obtain ⟨x, rfl⟩ := C.rowAt_surjective σ a s x
  rw [rowArr_map, arr_self]; rfl

theorem rowArr_comp (C : Cell R ι) (b : σ ⊆ τ) (b' : τ ⊆ ρ) (a) :
    (C.rowArr b' a).comp (C.rowArr b a) = C.rowArr (b.trans b') a := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext_apply
  intro x
  obtain ⟨x, rfl⟩ := C.rowAt_surjective σ a s x
  simp [rowArr_map, arr_arr]

theorem Hom.row_natural (f : C ⟶c D) (b : σ ⊆ τ) (a) :
    (D.rowArr b a).comp (f.row σ a) = (f.row τ a).comp (C.rowArr b a) := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext_apply
  intro x
  obtain ⟨x, rfl⟩ := C.rowAt_surjective σ a s x
  simp [row_map, rowArr_map, f.natural]

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
