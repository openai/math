module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull

/-! # Universal property of pullback of abelian sheaves -/

public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.AbSh.Arrow

variable {S : Site} {T : Site} {R : Site}
  {A : AbSh S} {B : AbSh T} {C : AbSh R}

theorem exists_over (i : A.Arrow B) (hi : ∀ t, Bijective (i.app t))
    (f : Geom R T) (v : A.Arrow C) (h : v.base = i.base.comp f) :
    ∃ w : B.Arrow C, w.base = f ∧ w.comp i = v := by
  change i.IsPull at hi
  exact ⟨_,hi.factor_base v f h,hi.factor_comp v f h⟩

lemma eq_app_cast {v w : A.Arrow C} (e : v = w)
    (r : R.pt) (h : v.base r = w.base r) (x) :
    v.app r x = w.app r (h ▸ x) := by
  subst w
  rfl

theorem ext_over (i : A.Arrow B) (hi : ∀ t, Surjective (i.app t))
    {v w : B.Arrow C} (h : v.base = w.base)
    (e : v.comp i = w.comp i) : v = w := by
  exact cancel_surjective hi h e

variable {D : AbSh T}

lemma exists_over_hom (i : A.Arrow B) (hi : ∀ t, Bijective (i.app t))
    (v : A.Arrow D) (h : v.base = i.base) :
    ∃ w : B.Hom D, w.arrow.comp i = v := by
  change i.IsPull at hi
  exact ⟨_,hi.verticalFactor_comp v h⟩

lemma ext_over_hom (i : A.Arrow B) (hi : ∀ t, Surjective (i.app t))
    {v w : B.Hom D}
    (e : v.arrow.comp i = w.arrow.comp i) : v = w := by
  have : v.arrow = w.arrow := ext_over i hi rfl e
  ext t x
  exact eq_app_cast this t rfl x

end OAI.NumberTheory.Transcendence.AbSh.Arrow
