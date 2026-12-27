module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor

/-!
# Arithmetic packet flights
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Rect
open Packet
namespace Backdrop

variable {C : Context}
variable (D : Backdrop C) (Y : Primary)

/-- Steer the value, on base increase and contact. -/
noncomputable def fly {D E : Backdrop C} (b : D ≤ E)
    (Y : Primary) {p q : Packet} (h : Contact Y.height p q) :
    D.K Y p ⟶ E.K Y q := by
  exact (Air.soaring b Y h).choose

/-- Steer just by a contact. -/
abbrev go {p q} (h : Contact Y.height p q) : D.K Y p ⟶ D.K Y q :=
  fly le_rfl Y h

/-- Steer on base increase (includes change of scale). -/
abbrev rise {D E : Backdrop C} (b : D ≤ E) (Y : Primary) (p : Packet) :
    D.K Y p ⟶ E.K Y p :=
  fly b Y (.refl p)

/-- Change coefficient. -/
noncomputable def send (D : Backdrop C) {Y Z : Primary} (j : Y ⟶ Z) (p : Packet) :
    D.K Y p ⟶ D.K Z p := by
  exact (Air.sending D j p).choose

abbrev act {A B} (h : A ≤ B) : D.cell Y A ⟶ D.cell Y B :=
  D.go Y (.act h)

abbrev turn {s t I J} (h : Pass s t I J) : D.step Y s I ⟶ D.step Y t J :=
  D.go Y (.turn h)


abbrev showCell {s B} (h : Thick Y.height s B) :
    D.step Y s (B.slab s.root) ⟶ D.cell Y B :=
  D.go Y (.showCell h)

abbrev skim {s B} (h : Gen s B) :
    D.cell Y B ⟶ D.step Y s (B.slab s.root) :=
  D.go Y (.skim h)

end Backdrop
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
