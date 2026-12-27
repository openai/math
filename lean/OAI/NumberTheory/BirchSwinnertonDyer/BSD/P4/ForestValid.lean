module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DartsValid

/-!
# Validity of ribbon layouts

Application of the forest concentration estimates.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {C : Context}

namespace WX.Pose.Lays

variable {W : WX C} {p : W.Pose} {X : W.α → Ribbon} (h : p.Lays X)

theorem valid_layout : h.wireBox.Valid := by
  rw [← Darts.wireBox_one]
  exact (Darts.one h).wireBox_valid

theorem stable : h.wireBox.Stable := by
  intro V s
  rw [← h.wireBox_step]
  exact (h.step s).valid_layout

end WX.Pose.Lays

theorem Ribbon.Valid.wireData {X : Ribbon} (hx : X.Valid C) :
    (X.wireData C).Valid C := by
  apply TreeWireData.valid hx.block
  intro W i c
  obtain ⟨p,h⟩ := c.lays hx
  exact ⟨h.wireBox,h.shows,h.valid_layout⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
