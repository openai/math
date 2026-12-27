module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Further properties of induced maps on subobjects and quotients
-/

public section

noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject
open Category Limits Preadditive BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} {f f' : X ⟶ Y} {S : Subobject X} {T : Subobject Y}

lemma mapsTo_iff_mem : MapsTo f S T ↔ ∀ {x}, x ∈ S → ap f x ∈ T := by
  rw [mapsTo_iff_le_pull, BSD.SharedCat.FM.le_iff]; simp

namespace MapsTo
variable (h : MapsTo f S T) (k : MapsTo f' S T)

include h in
lemma mem {x : El X} (hx : x ∈ S) : ap f x ∈ T :=
  mapsTo_iff_mem.mp h hx

@[simp]
lemma ap_restrict (x : El (S : C)) :
    ap T.arrow (ap h.restrict x) = ap f (ap S.arrow x) := by
  rw [← ap_comp, restrict_arrow, ap_comp]

@[simp]
lemma ap_quot (x : El X) :
    ap h.quot (ap S.proj x) = ap T.proj (ap f x) := by
  rw [← ap_comp, proj_quot, ap_comp]

lemma restrict_congr (e : f = f') : h.restrict = k.restrict := by cases e; rfl
lemma quot_congr (e : f = f') : h.quot = k.quot := by cases e; rfl

@[simp]
lemma restrict_zero : (zero S T).restrict = 0 := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_zero, zero_comp]

@[simp]
lemma quot_zero : (zero S T).quot = 0 := by
  rw [← cancel_epi S.proj, proj_quot, zero_comp, comp_zero]

lemma restrict_add :
    (h.add k).restrict = h.restrict + k.restrict := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_add, add_comp, restrict_arrow, restrict_arrow]

lemma quot_add :
    (h.add k).quot = h.quot + k.quot := by
  rw [← cancel_epi S.proj, proj_quot, add_comp, comp_add, proj_quot, proj_quot]

lemma restrict_sub :
    (h.sub k).restrict = h.restrict - k.restrict := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_sub, sub_comp, restrict_arrow, restrict_arrow]

lemma quot_sub :
    (h.sub k).quot = h.quot - k.quot := by
  rw [← cancel_epi S.proj, proj_quot, sub_comp, comp_sub, proj_quot, proj_quot]

lemma restrict_neg :
    h.neg.restrict = -h.restrict := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_neg, neg_comp, restrict_arrow]

lemma quot_neg :
    h.neg.quot = -h.quot := by
  rw [← cancel_epi S.proj, proj_quot, neg_comp, comp_neg, proj_quot]

lemma restrict_nsmul (n : ℕ) :
    (h.nsmul n).restrict = n • h.restrict := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_nsmul, nsmul_comp, restrict_arrow]

lemma quot_nsmul (n : ℕ) :
    (h.nsmul n).quot = n • h.quot := by
  rw [← cancel_epi S.proj, proj_quot, nsmul_comp, comp_nsmul, proj_quot]

lemma restrict_zsmul (n : ℤ) :
    (h.zsmul n).restrict = n • h.restrict := by
  rw [← cancel_mono T.arrow, restrict_arrow, comp_zsmul, zsmul_comp, restrict_arrow]

lemma quot_zsmul (n : ℤ) :
    (h.zsmul n).quot = n • h.quot := by
  rw [← cancel_epi S.proj, proj_quot, zsmul_comp, comp_zsmul, proj_quot]

end MapsTo
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
