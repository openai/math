module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# The alias trick

Our finite tests are designed to be preserved by exact functors, and
reflected by suitable testing families (`SharedCat.Tests`). It will follow
formally that they are also invariant under isomorphism of quiver views:
put the isomorphism together into one view in the alias category
(functors on a walking isomorphism), test on one projection and preserve
along the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open SharedCat

universe v u

namespace Alias

abbrev Index := Codiscrete Bool

variable {C : Type u} [Category.{v} C] {X Y : C}

abbrev Cat (C : Type u) [Category.{v} C] := Index ⥤ C

abbrev proj (C : Type u) [Category.{v} C] (b : Bool) : Cat C ⥤ C :=
  (evaluation Index C).obj ⟨b⟩

theorem proj_faithful (C : Type u) [Category.{v} C] (b : Bool) :
    (proj C b).Faithful where
  map_injective {F G α β} h := by
    change α.app ⟨b⟩ = β.app ⟨b⟩ at h
    apply NatTrans.ext; funext i
    let e := Codiscrete.iso (A := Bool) ⟨b⟩ i
    rw [← cancel_epi (F.map e.hom), α.naturality, β.naturality, h]


theorem tests (C : Type u) [Category.{v} C] [Abelian C] (b : Bool) :
    Tests (fun _ => True) (fun _ : Unit => proj C b) where
  zero := trivial
  biprod _ _ := trivial
  iso _ _ := trivial
  map_zero_reflect f _ _ h := by
    have := proj_faithful C b
    apply (proj C b).map_injective
    exact (h ()).trans (Functor.map_zero _ _ _).symm
  lift_reflect S _ _ _ h := by
    refine ⟨?_, trivial⟩
    have := proj_faithful C b
    exact (S.exact_map_iff_of_faithful (proj C b)).mp (h ())
  kernel_epi _ _ _ := trivial
  cokernel_mono _ _ _ := trivial

/-- A pair of isomorphic objects as a diagram. -/
def pair (e : X ≅ Y) : Cat C where
  obj | ⟨false⟩ => X | ⟨true⟩ => Y
  map := by
    rintro (⟨_|_⟩) (⟨_|_⟩) _
    · exact 𝟙 _
    · exact e.hom
    · exact e.inv
    · exact 𝟙 _
  map_id := by rintro ⟨_|_⟩ <;> rfl
  map_comp := by rintro ⟨_|_⟩ ⟨_|_⟩ ⟨_|_⟩ <;> simp


variable {Q : Type} [Quiver.{0} Q] {X Y : View Q C}

/-- Regard an isomorphism of views as a view in the alias category. -/
def pack (e : X ≅ Y) : View Q (Cat C) where
  obj i := pair ((View.eval i).mapIso e)
  map f := {
    app
      | ⟨false⟩ => X.map f
      | ⟨true⟩ => Y.map f
    naturality := by
      rintro ⟨_|_⟩ ⟨_|_⟩ _
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · exact (e.hom.naturality f).symm
      · exact (e.inv.naturality f).symm
      · exact (Category.id_comp _).trans (Category.comp_id _).symm }

@[simp] theorem pack_post_false (e : X ≅ Y) :
    (pack e).post (proj C false) = X := rfl

@[simp] theorem pack_post_true (e : X ≅ Y) :
    (pack e).post (proj C true) = Y := rfl

end Alias
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
