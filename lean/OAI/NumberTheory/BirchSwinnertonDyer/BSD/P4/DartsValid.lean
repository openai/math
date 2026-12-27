module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts.Leaf

/-!
Validity of interval-star wires and layouts.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {C : Context}

namespace WX.Darts

variable {W : WX C} {p q : W.Pose} {D : W.α → Dart} (h : W.Darts p q D)

/-- The layout is valid: tested concentration high, vanishing low,
and soundness (regularity and concentration) at all root bands. -/
theorem wireBox_valid : h.wireBox.Valid := by
  exact h.valid_impl

theorem stable : h.wireBox.Stable := by
  intro V s
  rw [← h.wireBox_step]
  exact (h.step s).wireBox_valid

end WX.Darts

theorem Dart.Valid.data {d : Dart} (h : d.Valid C) : (d.data C).Valid C := by
  apply TreeWireData.valid h.Y.block
  intro W i c
  obtain ⟨p,q,l⟩ := c.darts h
  exact ⟨l.wireBox,l.shows,l.wireBox_valid⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
