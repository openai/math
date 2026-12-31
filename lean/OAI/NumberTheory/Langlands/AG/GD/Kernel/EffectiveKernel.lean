module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Groupoid effective presentations via kernel pairs
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace GD.Kernel

open Langlands

open Space

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y}
variable {f : X ⟶ Y}

def transform {f' : X ⟶ Y} (a : Map G (discrete Y) f) (b : Map G (discrete Y) f')
    (e : f = f') : Transform a b :=
  .ofEq e (by
    subst f'; ext A x; exact (a.src x).trans (b.src x).symm)

lemma condition (a : Map G (discrete Y) f) : G.src ≫ f = G.tgt ≫ f := by
  ext A x; exact (a.src x).symm.trans (a.tgt x)

def map (e : G.src ≫ f = G.tgt ≫ f) : Map G (discrete Y) f where
  arr := G.src ≫ f
  src _ := rfl
  tgt x := congrArg (·.app x) e
  comp _ _ _ := by erw [comp_app, src_comp]; rfl

lemma bridge (a : Map G (discrete Y) f) (sq : IsPullback G.src G.tgt f f) :
    let D := discrete Y
    ∃ (b : Map G (D.restrict f) (𝟙 X)) (c : Map (D.restrict f) G (𝟙 X)),
      Nonempty (Transform (b.trans c) G.refl) := by
  intro D
  let R := D.restrict f
  obtain ⟨r,s,t⟩ := sq.exists_lift R.src R.tgt (condition (D.restrictMap f))
  have S {A} (x : R.arr A) : G.src.app (r.app x) = R.src.app x :=
    congrArg (·.app x) s
  have T {A} (x : R.arr A) : G.tgt.app (r.app x) = R.tgt.app x :=
    congrArg (·.app x) t
  let c : Map R G (𝟙 X) := {
    arr := r
    src := S
    tgt := T
    comp _ _ _ := sq.app_ext (by rw [S,src_comp,src_comp,S]) (by rw [T,tgt_comp,tgt_comp,T])
  }
  refine ⟨a.lift (𝟙 X) rfl,c,⟨.ofEq rfl ?_⟩⟩
  ext A x
  exact sq.app_ext (Map.src _ x) (Map.tgt _ x)

end GD.Kernel
end OAI.NumberTheory.Langlands.AG
