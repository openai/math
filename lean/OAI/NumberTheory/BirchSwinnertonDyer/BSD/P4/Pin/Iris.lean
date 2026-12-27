module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.QDetect

/-!
# Corner detection by a beam

A slot for a mark x+y (coprime in the sheaf sense) splits
into two corners. Suppose an arrow into this slot has agreed with
another on the x-corner, and extends naturally over a beam (slot
twist increase by x). Then the difference factors through the
source beam.

Indeed the y-corner coordinate can be read back from the target
of the beam, because x acts invertibly there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open _root_.CategoryTheory CategoryTheory Limits
variable {T C : Type*} [Category* C] [Abelian C]

section
variable {Y X Z : C}

def Corners (x : Z ⟶ X) (y : Z ⟶ Y) : Prop :=
  ∃ s t, x ≫ s + y ≫ t = 𝟙 Z

lemma corners_biprod (x : Z ⟶ X) (y : Z ⟶ Y)
    (h : IsIso (biprod.lift y x)) : Corners x y := by
  refine ⟨biprod.inr ≫ inv (biprod.lift y x), biprod.inl ≫ inv (biprod.lift y x),?_⟩
  rw [← cancel_mono (biprod.lift y x)]
  apply biprod.hom_ext <;> simp [Preadditive.add_comp]

lemma Corners.factor {x : Z ⟶ X} {y : Z ⟶ Y} (h : Corners x y)
    {Z' Y' A B : C} (y' : Z' ⟶ Y') (q : Y ⟶ Y') {b : Z ⟶ Z'}
    (i : IsIso q) (e : b ≫ y' = y ≫ q)
    {f g : A ⟶ Z} {u : A ⟶ B} {f' g' : B ⟶ Z'}
    (ef : u ≫ f' = f ≫ b) (eg : u ≫ g' = g ≫ b)
    (z : f ≫ x = g ≫ x) : ∃ d, f - g = u ≫ d := by
  obtain ⟨s,t,h⟩ := h
  refine ⟨(f' - g') ≫ y' ≫ inv q ≫ t, ?_⟩
  have xz : (f - g) ≫ x = 0 := by simp [z]
  have e' : u ≫ (f' - g') = (f - g) ≫ b := by simp [ef,eg]
  rw [← Category.assoc u,e',Category.assoc,reassoc_of% e,IsIso.hom_inv_id_assoc]
  calc f - g
    _ = (f - g) ≫ (x ≫ s + y ≫ t) := by rw [h,Category.comp_id]
    _ = _ := by rw [Preadditive.comp_add, ← Category.assoc, xz, Limits.zero_comp, zero_add]

end

open SharedCat QSlot
open scoped Cut
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : T ⥤ C} {x y z : Cut T} {ps : List (Cut T)}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Corners.app {X Y Z : T ⥤ C} {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : Corners p q) (d : T) : Corners (p.app d) (q.app d) :=
  let ⟨s,t,e⟩ := h
  ⟨s.app d,t.app d,NatTrans.congr_app e d⟩

lemma corners_slot (h : x+y=z)
    (hy : ∀ d, IsIso (inc (QSlot F (y::ps)) x d))
    (px : Restr F (z::ps) (x::ps)) (py : Restr F (z::ps) (y::ps)) :
    Corners (res F _ _ px) (res F _ _ py) := by
  rw [add_comm] at h
  subst z
  rw [res_head px le_add_self,res_head py le_self_add]
  apply corners_biprod
  exact isIso_shrink (QSlot F ps)
    ((NatTrans.isIso_iff_isIso_app _).mpr hy)

lemma factor_slot (h : x+y=z)
    (hy : ∀ d, IsIso (inc (QSlot F (y::ps)) x d))
    (px : Restr F (z::ps) (x::ps)) (py : Restr F (z::ps) (y::ps))
    {d d' : T} (w : d ⟶ d') (r : d + x.val = d')
    {A B : C} {u : A ⟶ B}
    {f g : A ⟶ (QSlot F (z::ps)).obj d} {f' g' : B ⟶ (QSlot F (z::ps)).obj d'}
    (ef : u ≫ f' = f ≫ (QSlot F (z::ps)).map w)
    (eg : u ≫ g' = g ≫ (QSlot F (z::ps)).map w)
    (e : f ≫ (res F _ _ px).app d = g ≫ (res F _ _ px).app d) :
    ∃ a, f - g = u ≫ a := by
  apply ((corners_slot h hy px py).app d).factor _ _ ?_
    ((res F _ _ py).naturality w) ef eg e
  obtain rfl := (sub_eq_iff_eq_add.mpr r.symm).symm
  rw [show w = homOfLE (leOfHom w) from Subsingleton.elim ..]
  exact hy d'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
