module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.DyeImpl

/-! # Étale archimedean formula -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Marking
open P3.Raw

variable {Y : Primary} (B : Marking Y) {C : Context}

@[reassoc]
theorem engrave_pigment (D : Sheet C) (a : Wheel C (.laur (.infinite ratInf)))
    (c p n) :
    D.engrave a B.E c p n (fun x => B.pinPigment p n (x a.val.root)) =
      (D.litAt _).hom ≫ B.inkFrost D a.val c p n := by
  exact B.engrave_ink D a c p n

end BSD.P4.Marking

end OAI.NumberTheory.BirchSwinnertonDyer
