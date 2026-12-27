module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives

/-!
Accessors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {D E : Backdrop C} {Y Z : Primary} {p q : Packet}

lemma fly_def (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q) :
    fly b Y h = (soaring b Y h).choose := by
  rfl

lemma send_def (D : Backdrop C) (g : Y ⟶ Z) (p : Packet) :
    D.send g p = (sending D g p).choose := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
