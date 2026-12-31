module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Pure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Axis

/-! # Bottom projection of a cube total -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function
open scoped Cell

variable {R : Type} [Ring R]

variable (C : Cell R ℕ)

/-- The component on the empty-set corner. -/
def pit (l : C.live ∅) : C.total ⟶d C.X ∅ l where
  f := ⟨⟨fun x => x ∅ ⟨l⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  d_f x := by
    change _ = C.total.d x ∅ ⟨l⟩
    rw [Cell.total_d_empty]
    rfl
  p_f i x := by
    change _ = C.total.p i x ∅ ⟨l⟩
    rw [Cell.total_p, Finset.card_empty, Nat.cast_zero, sub_zero]
    rfl

lemma pit_apply (l x) : (pit C l).f x = x ∅ ⟨l⟩ := rfl

variable {C}

lemma pit_natural {D : Cell R ℕ} (f : C ⟶c D) (l k i x) :
    (pit D k).H i (f.total.H i x) = (f.app ∅ l k).H i ((pit C l).H i x) :=
  H_square f.total (pit D k) (pit C l) (f.app ∅ l k) (fun _ => rfl) _ _

variable {n : ℤ}

lemma pit_kills (x : C.total.H n) (l : C.live ∅) (i : ℕ) (k : C.live {i}) :
    (C.res (Finset.empty_subset _) l k).H n ((pit C l).H n x) = 0 := by
  obtain ⟨y,-,d,rfl⟩ := C.total.exists_cls x
  rw [Hom.H_cls _ _ d, Hom.H_cls _ _ ((pit C l).cycle d), pit_apply]
  have e := congrFun d {i}
  rw [Cell.total_d_singleton, Pi.zero_apply, sub_eq_zero] at e
  have e' := congrFun e ⟨k⟩
  rw [Cell.arr_f _ _ l k] at e'
  rw [e']
  exact DC.cls_d _ _ _

/-- Cochain supported at one corner. -/
def only (C : Cell R ℕ) (s : Finset ℕ) (h : C.live s) (x : C.X s h) : C.total :=
  Pi.single s (show C.full s from fun _ => x)

lemma only_self {s : Finset ℕ} {h} (x : C.X s h) :
    only C s h x s ⟨h⟩ = x := by simp [only]

lemma only_of_ne {s t : Finset ℕ} {h} (x : C.X s h) (a : t ≠ s) :
    only C s h x t = 0 := by simp [only,a]

lemma pit_surj (l : C.live ∅) : Surjective (pit C l).f :=
  fun y => ⟨only C ∅ l y, only_self y⟩

lemma pit_inj (l : C.live ∅) (h : ∀ s, C.live s → s = ∅) : Injective (pit C l).f := by
  intro x y e
  funext s ⟨k⟩
  have := h s k; subst s; exact e

lemma pit_layer_inj (n m) (l : C.live ∅) :
    Injective ((pit (layer C n m) l).H m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,py,dy,rfl⟩ := (layer C n m).total.exists_cls x
  rw [Hom.H_cls _ _ dy, pit_apply] at hx
  change singleEquiv m _ (y ∅ ⟨l⟩) = 0 at hx
  rw [LinearEquiv.map_eq_zero_iff] at hx
  have : y = 0 := by
    funext s
    by_cases h : s = ∅
    · subst s; funext; exact hx
    · rw [← py, layer_p, ite_eq_right (by simpa)]
      rfl
  rw [this, cls_zero]

lemma pit_layer_range (m) {l} (x : (C.X ∅ l).H n)
    (h : ∀ i (k : C.live {i}), (C.res (Finset.empty_subset _) l k).H n x = 0) :
    ∃ y, (pit (layer C n m) l).H m y = singleEquiv m _ x := by
  classical
  have d : (layer C n m).total.d (only (layer C n m) ∅ l x) = 0 := by
    funext s ⟨k⟩
    by_cases e : ∃ i, s = {i}
    · obtain ⟨i,rfl⟩ := e
      rw [Cell.total_d_singleton, Pi.sub_apply, Cell.arr_f (layer C n m) _ l k, only_self]
      change (C.res _ l k).H n x - 0 = 0
      rw [h, sub_zero]
    rw [layer_d]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hs : s.erase i ≠ ∅ := fun a =>
      e ⟨i, by simpa [a] using (Finset.insert_erase hi).symm⟩
    split
    · rename_i t
      rw [only_of_ne _ hs]
      change _ • (C.res _ t k).H n 0 = 0
      rw [map_zero, smul_zero]
    · rfl
  refine ⟨DC.cls _ _ (only (layer C n m) ∅ l x), ?_⟩
  rw [Hom.H_cls _ _ d, pit_apply, only_self]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma pit_compare (l : C.live ∅) (x : (shaded C n).total.H n) :
    (pit (layer C n n) l).H n ((depart C n).total.H n x) =
      singleEquiv n _ ((pit C l).H n ((come C n).total.H n x)) := by
  rw [pit_natural (depart C n) l, pit_natural (come C n) l,
    depart, Cell.Hom.mkCompat_app, come, Cell.Hom.mkCompat_app]
  exact truncOut_H_apply ..

lemma Clear.pit_injective (p : Clear C n) (l) : Injective ((pit C l).H n) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (p.come_quasi n).2 x
  obtain ⟨y,rfl⟩ := (p.come_quasi n).2 y
  have : x = y := by
    apply (p.depart_quasi n).1
    apply pit_layer_inj n n l
    rw [pit_compare, pit_compare, h]
  rw [this]

lemma Clear.pit_range (p : Clear C n) {l} (x : (C.X ∅ l).H n) :
    (∃ y, (pit C l).H n y = x) ↔
      ∀ i (k : C.live {i}), (C.res (Finset.empty_subset _) l k).H n x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; exact pit_kills y l
  intro h
  obtain ⟨z, hz⟩ := pit_layer_range n x h
  obtain ⟨w,rfl⟩ := (p.depart_quasi n).2 z
  rw [pit_compare] at hz
  exact ⟨_, (singleEquiv _ _).injective hz⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
