module

public import OAI.NumberTheory.Langlands.DG.Cofiber
public import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.Component
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace arrow

open CategoryTheory

-- Reduces defeq cost for projections at this concrete shape
set_option backward.isDefEq.lazyProjDelta false

theorem compare_strict {C : DGCat} {D : DGCat} [Stable C] [Stable D]
    (F : Strict C D) :
    ∃ e : (cofiber C).h ⋙ F.h ≅ (F.post arrow).h ⋙ (cofiber D).h,
      ∀ x, F.h.map ((ι C).app x) ≫ e.hom.app x = (ι D).app ((F.post arrow).h.obj x) := by
  let α : (cod C).h ⋙ F.h ⟶ (F.post arrow).h ⋙ (cofiber D).h :=
    { app := fun x => (ι D).app ((F.post arrow).h.obj x)
      naturality := by
        intro x y f
        have k := (ι D).naturality ((F.post arrow).h.map f)
        erw [vert_h_map,atV_post] at k
        exact k }
  refine compare (E := D.triCat) F.exact
    (TriCat.Exact.comp (F.post arrow).exact (cofiber D).exact) α ?_
  intro x
  rw [show F.h.map x.arr = ((F.post arrow).h.obj x).arr from
    (F.post_arm x arrow_gen).symm]
  exact cofiber_tri _

theorem compare_enh {C : DGCat.{0}} {D : DGCat} [Stable C] [Stable D]
    (F : Enh C D) :
    ∃ e : (cofiber C).h ⋙ F.h ≅ (F.post arrow).h ⋙ (cofiber D).h,
      ∀ x, F.h.map ((ι C).app x) ≫ e.hom.app x = (ι D).app ((F.post arrow).h.obj x) := by
  let α : (cod C).h ⋙ F.h ⟶ (F.post arrow).h ⋙ (cofiber D).h :=
    { app := fun x => (ι D).app ((F.post arrow).h.obj x)
      naturality := by
        intro x y f
        have k := (ι D).naturality ((F.post arrow).h.map f)
        erw [vert_h_map,atV_post_enh] at k
        exact k }
  refine compare (E := D.triCat) F.exact
    (TriCat.Exact.comp (F.post arrow).exact (cofiber D).exact) α ?_
  intro x
  rw [show F.h.map x.arr = ((F.post arrow).h.obj x).arr from
    (F.comp_arm x arrow_gen).symm]
  exact cofiber_tri _

end arrow
end OAI.NumberTheory.Langlands.DG
