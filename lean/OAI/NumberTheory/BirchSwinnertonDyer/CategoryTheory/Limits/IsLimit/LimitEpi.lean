module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Epic projections from cofiltered limits

Under AB5*, if all transitions in a cofiltered diagram are epi,
so is each projection of its limit.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits
open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe v u v' u'

variable {J : Type u} [Category.{v} J]
  {C : Type u'} [Category.{v'} C] {F : J ⥤ C}

/-- A projection is epic if all transition maps into its vertex are,
under exactness for limits over the over-category (in particular, AB5*). -/
theorem IsLimit.epi_π_of_epi_map [IsCofilteredOrEmpty J] [Abelian C]
    {c : Cone F} (hc : IsLimit c)
    (j : J) [HasLimitsOfShape (Over j) C] [HasExactLimitsOfShape (Over j) C]
    (hF : ∀ {k : J} (f : k ⟶ j), Epi (F.map f)) :
    Epi (c.π.app j) := by
  let G := Over.forget j ⋙ F
  let d : Cone G := c.whisker (Over.forget j)
  let hd : IsLimit d := (Functor.Initial.isLimitWhiskerEquiv _ _).symm hc
  let y : Over j := Over.mk (𝟙 j)
  let H := (Functor.const (Over j)).obj (F.obj j)
  let f : G ⟶ H :=
    { app := fun x => F.map x.hom
      naturality := by
        intro k l g
        change F.map g.left ≫ F.map l.hom = F.map k.hom ≫ 𝟙 _
        rw [← F.map_comp, Over.w, Category.comp_id] }
  have hf (x) : Epi (f.app x) := hF x.hom
  have : Epi f := NatTrans.epi_of_epi_app _
  have : Epi (limMap f) := (inferInstance : Epi (lim.map f))
  have : Epi (limit.π H y) := by
    let a : Cone H := ⟨F.obj j, 𝟙 H⟩
    let s : H.obj y ⟶ limit H := limit.lift H a
    exact epi_of_epi_fac (show s ≫ limit.π H y = 𝟙 _ from limit.lift_π _ _)
  have h : Epi (limit.π G y ≫ f.app y) := by
    rw [← limMap_π]
    infer_instance
  have h' : Epi (limit.π G y) := by
    change Epi (limit.π G y ≫ show G.obj y ⟶ G.obj y from f.app y) at h
    have hfy : (show G.obj y ⟶ G.obj y from f.app y) = 𝟙 _ := F.map_id _
    rw [hfy, Category.comp_id] at h
    exact h
  change Epi (d.π.app y)
  let t : limit G ⟶ d.pt := hd.lift (limit.cone G)
  exact epi_of_epi_fac (show t ≫ _ = limit.π G y from hd.fac _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits
