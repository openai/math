module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork.Wear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Run

/-!
Uniform guard test for the band transition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

universe v u

private lemma tested {P : Type u} [Category.{v} P] [Preadditive P] {s t : Square P}
    {f : s ⟶ t} (h : Boots ((reps P).mapSquare.map f)) :
    Test f where
  kill G _ := (h.map (Obj.eval (AdditiveFunctor.of G))).kill
  lift G _ := (h.map (Obj.eval (AdditiveFunctor.of G))).lift

theorem Fork.guard {C : Context} {W : WX C} [Nonempty W.α]
    (F : Fork W) (v : W.Plc) {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l)
    (pay : v.get F.g ≤ k-k') (eq : l-k = l'-k') :
    Test (F.retain v hk hl) :=
  tested (F.wears v hk hl pay eq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
