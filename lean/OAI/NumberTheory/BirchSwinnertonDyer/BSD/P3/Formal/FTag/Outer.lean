module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


/-!
# Putting flags under an outer Pro
-/

namespace BSD.P3.Formal.FTag
open SharedCat

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian D]
    {E : C ⥤ D}

section
variable {x y : C} {t : FTag (E.obj x)} {u : FTag (E.obj y)}
   {f : x ⟶ y} {d : ∀ c, t.child c ⟶ u.child c}

abbrev outer (t : FTag (E.obj x)) :
    FTag ((Pro.map E).obj (Pro.const.obj x)) :=
  (t.push Pro.const).onward (Pro.mapConstIso E x).inv

lemma Relates.outer (r : t.Relates u (E.map f) d) :
    t.outer.Relates u.outer ((Pro.map E).map (Pro.const.map f))
      (fun c => Pro.const.map (d c)) :=
  (r.push Pro.const).onward (Pro.mapConstIso_inv_naturality E f).symm

lemma Maps.outer (h : t.Maps u (E.map f)) :
    t.outer.Maps u.outer ((Pro.map E).map (Pro.const.map f)) :=
  h.relates.outer.maps

lemma Maps.outer_child (h : t.Maps u (E.map f)) (c) :
    h.outer.child c = Pro.const.map (h.child c) :=
  h.relates.outer.child c

lemma outer_ka (t : FTag (E.obj x)) :
    t.outer.ka = Pro.const.map t.ka ≫ (Pro.mapConstIso E x).inv := by
  rw [← push_ka]
  exact (Category.assoc _ _ _).symm

end

variable {I : Type*} [Category* I] {X : I ⥤ C}

/-- Same on tagged functors. -/
abbrev outerTags (t : Tags E X) :
    Tags (Pro.map E) (X ⋙ Pro.const) where
  child c := t.child c ⋙ Pro.const
  kb := Functor.whiskerRight t.kb _
  bf := Functor.whiskerRight t.bf _
  ba := {
    app := fun i => (t.app i).outer.ba
    naturality := fun _ _ f => (Relates.outer (f := X.map f) (t.relates_map f)).ba
  }
  mono := (NatTrans.mono_iff_mono_app _).mpr fun i => (t.app i).outer.mono
  ses := .of_app (fun i => (t.app i).outer.ses)

lemma outerTags_app (t : Tags E X) (i) :
    t.outerTags.app i = (t.app i).outer := rfl

end BSD.P3.Formal.FTag

end OAI.NumberTheory.BirchSwinnertonDyer
