module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Float.Tensor
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Including the original cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Float

open scoped Ac

open ArithmeticGeometry.Langlands.DenomCat DC Render

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {r : Admits C}
  (h : Float S r)

def emb : S.EmbOver (DC.embed r) h.wire where
  app p := ⟨p, S.map_aid _⟩
  app_top := rfl
  app_bot := rfl
  app_sup _ _ := rfl
  app_inf _ _ := rfl
  app_map f _ := Eq.symm <| Cell.ext (h.push (picture_embed r f) _)
  app_pre f _ := Eq.symm <| Cell.ext (h.pull (picture_embed r f) _)
  app_cyl Y {X} _ := Eq.symm <| Cell.ext
    ((h.push (picture_embed_mul r X Y) _).trans (S.map_aid _))
  rk_app _ := rfl

theorem onto (A : C) : Function.Surjective (h.emb.app (X := A)) :=
  fun p => ⟨Cell.val p,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Float
