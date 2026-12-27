module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.StationAccessor

/-!
# Layered property

`layered` shows that the chosen scan satisfies `Model.Layered`.
On each ordinary slice the comparison is an isomorphism of diagrams,
and its sensor test strips the coat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

lemma layered {x} (hx : W.Valid x) : C.model.Layered (W.scan hx) := by
  rw [scan_eq, (scanPack hx).property]
  exact moved_layer ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
