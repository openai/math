module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 Log Leg

variable {C : Context} (W : WX C) {x : W.α → Wrd W.I}

/-- Single-degree comparison back to a slice of an ordinary model. -/
theorem view_of_old (hx : W.Valid x) (a : W.T) :
    ∃ y b, W.Valid y ∧
      Nonempty ((W.XG (.clear _) x).obj a ≅ (C.model.X W.b W.B y).obj b) ∧
      (Concentrated (W.XG (.clear _) x) a ↔ Concentrated (C.model.X W.b W.B y) b) := by
    let := Fintype.ofFinite W.I
    let c := Coat.ofLegs a.leg
    let f := (layered hx).sheet (Cover.basic c x) (c.valid hx)
    exact ⟨_, a.twist, c.valid hx, ⟨(f.iso.app _).symm⟩, (f.conc_iff _).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
