module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down

/-! Descent of coefficient systems from decorated rings. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open CategoryTheory Sites

variable {k : Type} [Field k] {D : Display k} {G : Type} [Group G]
  (d : Family D) (S : Deck D G)

/-- Decorations compatible with the deck action. -/
def Descends : Prop :=
  ∀ g, d.Mapping d (S.move g)

variable {d S}

namespace Descends

variable (h : d.Descends S)

include h in
lemma hom {X Y : D.Test} (f : S.Arr X Y) :
    (d.dec Y).Hom (d.dec X) (S.proj f).unop := by
  obtain ⟨g,a,rfl⟩ := S.factor_arr f
  rw [S.proj_comp, S.proj_shift, S.proj_unit]
  exact (d.hom a).comp (h g X)

/-- Decoration downstairs. -/
def family : Family S.quot where
  dec X := d.dec (S.up X)
  hom f := h.hom f

universe u
variable {R : Type*} [CommRing R]
  (P : (display k).Testᵒᵖ ⥤ ModuleCat.{u} R)

/-- Descent of coefficients. -/
def down : S.Down (d.displayMap.functor.op ⋙ P) where
  res f := resm P (h.hom f).arrow
  res_comp f g x := by
    have e : (h.hom (S.comp f g)).arrow = (h.hom f).arrow ≫ (h.hom g).arrow :=
      arrow_ext (S.proj_comp f g)
    rw [e]
    exact resm_comp_apply ..
  res_unit f x := by
    have e : (h.hom (S.unit f)).arrow = (d.hom f).arrow := arrow_ext (S.proj_unit f)
    rw [e]
    rfl

lemma move (g X) :
    (h.down P).move g X = resm P (h g X).arrow := by
  have e : (h.hom (S.shift' g X)).arrow = (h g X).arrow := arrow_ext (S.proj_shift g X)
  exact congrArg (resm P) e

end Descends
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
