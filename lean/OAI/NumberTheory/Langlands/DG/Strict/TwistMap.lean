module

public import OAI.NumberTheory.Langlands.DG.DGCat.Twist
public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D)

@[instance_reducible]
def twistObj (X : C.Twist) : D.Twist where
  obj := F.obj X.obj
  tau := F.map X.tau
  deg := F.map.deg X.deg
  eqn := by
    rw [F.map.d, ← F.map_comp, ← map_add, X.eqn, map_zero]

def twistMap (X Y : C.Twist) :
    Chain (DGCat.twistHom X Y) (DGCat.twistHom (F.twistObj X) (F.twistObj Y)) where
  val := F.map.val
  deg := F.map.deg
  d := by
    show ∀ (x : C.hom X.obj Y.obj),
      DGCat.twistD (F.twistObj X) (F.twistObj Y) (F.map x) = F.map (DGCat.twistD X Y x)
    intro x
    induction x using Gr.induction with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | pure n x hx =>
      rw [DGCat.twistD_apply _ _ (F.map.deg hx), DGCat.twistD_apply _ _ hx,
        map_sub,map_add,map_smul,F.map_comp,F.map_comp, ← F.map.d]
      rfl

@[instance_reducible]
def twist : Strict C.twist D.twist where
  obj := F.twistObj
  map := F.twistMap _ _
  map_id _ := F.map_id _
  map_comp g f := F.map_comp g f

end Strict
end OAI.NumberTheory.Langlands.DG
