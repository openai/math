module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Applying a monoidal functor to padding
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

variable {Λ : PadShape} {C D : Stage} [C.Tensor] [D.Tensor]

@[implicit_reducible]
def Padding.post (Y : Padding Λ C) (F : AddFun C D) [F.Monoidal] : Padding Λ D where
  layer l := (Y.layer l).post F
  split s := (F.mapIso (Y.split s)).trans (F.tensIso _ _)
  naturality s s' h ha hb hc := by
    change ((F.tensIso _ _).hom ∘ₒ F.map (Y.split s').hom) ∘ₒ F.map ((Y.layer _).map _ hc) =
      F.map ((Y.layer _).map _ ha) ⊗ₕ F.map ((Y.layer _).map _ hb) ∘ₒ
        (F.tensIso _ _).hom ∘ₒ F.map (Y.split s).hom
    rw [Obj.Hom.assoc, ← F.map_comp, Y.naturality s s' h ha hb hc, F.map_comp,
      ← Obj.Hom.assoc, F.tensIso_nat, Obj.Hom.assoc]

end OAI.NumberTheory.BSD.C05
