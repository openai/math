import OAI.CategoryTheory.DG.DerivedLocalization
import OAI.CategoryTheory.DG.SplitDiagram

/-!
A family of denominators is compatible with localization when it respects nullary objects, active
arrows and binary splitting. The target of a pointwise localization then satisfies the Segal
condition.
-/

/-! `SplitDiagram` localization criterion. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

namespace SplitDiagram

variable [Relative DG.DGCat] {J : Type} [SmallCategory J] [HasProjections J]

structure AdmitsLoc (X : SplitDiagram J DG.DGCat) (S : ∀ x, Denominators (X.obj x)) : Prop where
  blank {x} (hx : IsEmpty (Slot x)) : ∀ s ∈ S x, s.Invertible
  active {x y} {f : x ⟶ y} (hf : Active f) :
    ∃ (Z : DG.DGCat) (g : X.obj y ⟶ Z),
      Localizes (S y) (ho g) ∧
      InvertsClasses (S x) (X.map hf ≫ g)
  split {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    ∃ (Y Z : DG.DGCat) (g : X.obj a ⟶ Y) (h : X.obj b ⟶ Z),
      Localizes (S a) (ho g) ∧
      Localizes (S b) (ho h) ∧
      Localizes (S x) (ho (X.split c ≫ (g ⊗ₘ h)))

end SplitDiagram

end

end OAI.CategoryTheory.DG

/-! The split and active hypotheses work for arbitrary choices of localizations. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

namespace SplitDiagram.AdmitsLoc

variable {J : Type} [SmallCategory J] [HasProjections J]
    [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
    [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]
    {X Y : SplitDiagram J DG.DGCat} {S : ∀ x, Denominators (X.obj x)}
    (h : X.AdmitsLoc S) {x y a b : J} {A B : DG.DGCat}

include h

theorem activeD {f : x ⟶ y} (hf : Active f)
    {d : DerivedHom (X.obj y) A} (hd : InvertsDerived (S y) d) :
    InvertsDerived (S x) (ho (X.map hf) ≫ d) := by
  obtain ⟨_, g, t, i⟩ := h.active hf
  obtain ⟨_, rfl⟩ := t.lifts hd
  rw [← ho_comp_assoc]
  exact i.postD _

variable [RelativeTensor DG.DGCat]

theorem splitD {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {d : DerivedHom (X.obj a) A} {e : DerivedHom (X.obj b) B}
    (hd : Localizes (S a) d) (he : Localizes (S b) e) :
    Localizes (S x) (ho (X.split c) ≫ DerivedHom.tensor d e) := by

  obtain ⟨_, _, g, k, t, u, l⟩ := h.split c
  obtain ⟨i, rfl⟩ := t.lifts hd.inverts
  obtain ⟨j, rfl⟩ := u.lifts he.inverts
  have := t.isIso_of_fac hd rfl
  have := u.isIso_of_fac he rfl
  have := DerivedHom.tensor_isIso i j
  rw [DerivedHom.tensor_comp, DerivedHom.tensor_ho, ← ho_comp_assoc]
  exact l.post _

theorem factors_split (f : X ⟶ Y)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (ha : Localizes (S a) (ho (f.app a)))
    (hb : Localizes (S b) (ho (f.app b))) :
    Localizes (S x) (ho (f.app x ≫ Y.split c)) := by
  rw [f.split c, ho_comp, ← DerivedHom.tensor_ho]
  exact h.splitD c ha hb

theorem weakEq_split (f : X ⟶ Y)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (hx : Localizes (S x) (ho (f.app x)))
    (ha : Localizes (S a) (ho (f.app a)))
    (hb : Localizes (S b) (ho (f.app b))) :
    WeakEq (Y.split c) :=
  CofCategory.sat _ (hx.isIso_of_fac (h.factors_split f c ha hb) (ho_comp ..).symm)

theorem segal {f : X ⟶ Y}
    (loc : ∀ x, Localizes (S x) (ho (f.app x))) : Y.Segal := by
  intro _ _ _ _ _ c
  exact h.weakEq_split f c (loc _) (loc _) (loc _)

end SplitDiagram.AdmitsLoc

end

end OAI.CategoryTheory.DG
