module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCatVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray

/-!
# Vectors of sections

We package a vector with its twist. This lets us calculate with
vectors without managing changes (even definitional changes) of
the twist. The order relation encodes compatibility along increasing
twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits

variable {I : Type*} [Finite I]
variable {T : Type*}
variable {C : Type*} [Category* C] [Abelian C] [HasVectors C]

structure Pt [Preorder T] (X : Sh I T C) where
  deg : T
  val : Vec ((Γ X).obj deg)

namespace Pt

section

variable [Preorder T] {X Y Z : Sh I T C} {x y z : Pt X} {d : T}

/-- y is the image of x at an increased twist. -/
instance : Preorder (Pt X) where
  le x y := ∃ h : x.deg ≤ y.deg, x.val.ap ((Γ X).map (homOfLE h)) = y.val
  le_refl x := ⟨le_rfl, by simp⟩
  le_trans x y z := by
    rintro ⟨h,eq⟩ ⟨k,eq'⟩
    exact ⟨h.trans k, by rw [← eq', ← eq, ← Vec.ap_comp, ← Functor.map_comp]; rfl⟩

theorem deg_mono : Monotone (deg (X := X)) := by
  rintro _ _ ⟨h,-⟩
  exact h

theorem val_ap_of_le (h : x ≤ y) : x.val.ap ((Γ X).map (homOfLE (deg_mono h))) = y.val := by
  obtain ⟨_,e⟩ := h
  exact e

theorem eq_of_le (h : x ≤ y) (e : x.deg = y.deg) : x = y := by
  cases x; cases y; cases e; congr
  simpa using val_ap_of_le h

@[simp] theorem mk_le_mk {v w : Vec ((Γ X).obj d)} :
    (mk d v : Pt X) ≤ mk d w ↔ v = w :=
  ⟨fun h => by simpa using val_ap_of_le h, by rintro rfl; exact le_rfl⟩

@[simp] theorem mk_eq_mk {v w : Vec ((Γ X).obj d)} :
    ((mk d v : Pt X) = mk d w) ↔ v = w := by simp

theorem le_of_common (h : x ≤ y) (k : x ≤ z) (e : y.deg ≤ z.deg) : y ≤ z := by
  refine ⟨e, ?_⟩
  rw [← val_ap_of_le k, ← val_ap_of_le h, ← Vec.ap_comp, ← Functor.map_comp]
  rfl

theorem eq_of_common (h : x ≤ y) (k : x ≤ z) (e : y.deg = z.deg) : y = z :=
  eq_of_le (le_of_common h k e.le) e


def raise (x : Pt X) (h : x.deg ≤ d) : Pt X :=
  ⟨d, x.val.ap ((Γ X).map (homOfLE h))⟩

@[simp] lemma deg_raise (x : Pt X) (h : x.deg ≤ d) : (x.raise h).deg = d := rfl
lemma le_raise (x : Pt X) (h : x.deg ≤ d) : x ≤ x.raise h := ⟨h,rfl⟩

@[simp] lemma raise_le (h : x.deg ≤ d) : x.raise h ≤ y ↔ x ≤ y ∧ d ≤ y.deg :=
  ⟨fun k => ⟨(le_raise x h).trans k, deg_mono k⟩,
   fun ⟨k,e⟩ => le_of_common (le_raise x h) k e⟩

lemma raise_eq (h : x.deg ≤ d) : x.raise h = y ↔ x ≤ y ∧ d = y.deg :=
  ⟨by rintro rfl; exact ⟨le_raise x h, rfl⟩, fun ⟨k,e⟩ => eq_of_common (le_raise x h) k e⟩

@[simp] lemma raise_refl (x : Pt X) : x.raise le_rfl = x :=
  (raise_eq _).mpr ⟨le_rfl,rfl⟩

def ap (f : X ⟶ Y) (x : Pt X) : Pt Y :=
  ⟨x.deg, x.val.ap ((Γmap f).app x.deg)⟩

@[simp] lemma deg_ap (f : X ⟶ Y) (x : Pt X) : (x.ap f).deg = x.deg := rfl
lemma val_ap (f : X ⟶ Y) (x : Pt X) :
    (x.ap f).val = x.val.ap ((Γmap f).app x.deg) := rfl

theorem ap_mono (f : X ⟶ Y) : Monotone (ap f) := by
  intro x y h
  have k := deg_mono h
  refine ⟨k, ?_⟩
  change (x.val.ap _).ap ((Γ Y).map (homOfLE (deg_mono h))) = y.val.ap _
  rw [← val_ap_of_le h, ← Vec.ap_comp, ← Vec.ap_comp, (Γmap f).naturality]

@[simp] theorem ap_id (x : Pt X) : x.ap (𝟙 X) = x := by
  have h : Γmap (𝟙 X) = 𝟙 (Γ X) := (sectionsFunctor I T C).map_id _
  simp [ap,h]

@[simp] theorem ap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Pt X) :
    x.ap (f ≫ g) = (x.ap f).ap g := by
  have h : Γmap (f ≫ g) = Γmap f ≫ Γmap g := (sectionsFunctor I T C).map_comp _ _
  simp [ap,h]

end

instance [PartialOrder T] {X : Sh I T C} : PartialOrder (Pt X) where
  le_antisymm _ _ h k := eq_of_le h ((deg_mono h).antisymm (deg_mono k))

end Pt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
