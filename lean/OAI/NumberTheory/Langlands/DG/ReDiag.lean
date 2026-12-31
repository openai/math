module

public import OAI.NumberTheory.Langlands.DG.Shape.ConvMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Shape

universe u v
variable {K : Shape} {C : DGCat.{u}} {D : DGCat.{v}}
  (F : Strict C D) (h : ∀ X Y, Function.Injective (@F.map X Y)) {f g : K.Obj → C.Obj}

abbrev rid (K : Shape) : K.RawHom K := PreShape.Hom.id _

theorem both_d (x : K.Co C f g) :
    coBoth K.rid F ((K.Co C _ _).d x) = (K.Co D _ _).d (coBoth K.rid F x) :=
  ((bothMap K.rid F).d x).symm

def Equation (x : K.Co C f f) : Prop := (K.Co C _ _).d x + conv x x = 0

theorem MC.equation (x : MC K C) : Equation x.tau := x.eqn

include h

theorem both_injective : Function.Injective (coBoth K.rid F : K.Co C f g →ₗ[ℚ] _) := by
  intro x y e
  apply ext_co
  intro i j a
  apply h
  have t := congrArg (fun z => val z a) e
  dsimp only at t
  rw [val_both,val_both] at t
  exact t

theorem reflect_eqn (x : K.Co C f f) (y)
    (e : coBoth K.rid F x = y)
    (p : Equation y) : Equation x := by
  unfold Equation at *
  apply both_injective F h
  rw [map_add,both_d,both_conv,e,p,map_zero]

end Shape

namespace Diag
open Shape

variable {K : Shape} {D : DGCat} (f : Diag K D)

set_option backward.isDefEq.respectTransparency.types false in
def shrink : Diag K (D.reindex f.ob) where
  obj i := i
  tau := f.tau
  deg := f.deg
  eqn := reflect_eqn (D.reindexι f.ob) (fun _ _ _ _ h => h) _ f.tau
    (by
      apply ext_co
      intro i j a
      rw [val_both]
      rfl) f.equation
  point := f.point
  mark a h := by
    obtain ⟨x,e,k⟩ := f.mark a h
    refine ⟨x,e,?_⟩
    obtain ⟨⟨g,p,q⟩⟩ := k
    exact ⟨⟨g,p,q⟩⟩

theorem liftIso {i j} {a : K.edge i j} (h : K.Arrow a)
    (e : IsIso ((shrink f).arm h)) : IsIso (f.arm h) := by
  obtain ⟨⟨x,p,q⟩⟩ := e
  exact ⟨⟨x,p,q⟩⟩

end Diag
end OAI.NumberTheory.Langlands.DG
