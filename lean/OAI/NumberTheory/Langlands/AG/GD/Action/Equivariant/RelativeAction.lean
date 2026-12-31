module

public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Relative action over an action groupoid -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X}
    {f : Y ⟶ X} {g : Z ⟶ X} {P : G.Action f} {Q : G.Action g} {r : Y ⟶ Z}
    (h : P.Equivariant Q (refl _) r) {A : _}

include h
lemma src_rel (a : Q.gd.arr A) (y : Y A) (e : Q.gd.src.app a = r.app y) :
    G.src.app a.val.1 = f.app y :=
  a.property.trans ((congrArg _ e).trans (h.over y))

def onRelative : Q.gd.Action r where
  act a y e := P.act a.val.1 y (h.src_rel a y e)
  app_act _ _ e := (h.act ..).trans (Q.act_congr rfl e.symm)
  act_map _ _ _ _ := P.act_map ..
  act_id _ _ _ := P.act_id ..
  act_comp _ _ _ _ _ := P.act_comp ..

end OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant
