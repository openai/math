module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped ObjLinear

namespace Tray.Solid

variable {C : Context} {W : WX C} {x : W.Tray} {p : Nat.Primes}

lemma traceF_scalar (h : x.Solid) {f : x.slotF p ⟶ x.slotF p} (z : ℤ_[p])
    (a : h.TraceF h f (fun _ n => z.appr n • 𝟙 _)) :
    f = (z : ℚ_[p]) • 𝟙 _ := by
  exact traceF_scalar_impl h z a

end Tray.Solid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
