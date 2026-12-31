module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Ink count and readout vocabulary
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

namespace Ink

/-- Counting with a bound on the number of letters. -/
def countZ (A : Type) {R : Type} [Reps A R] [Tabular A] (cap : ℕ) :
    MeasureZ (Ink A) :=
  (tabZ {m : Ink A // m.card ≤ cap}).map {m | m.card ≤ cap}
    Subtype.val fun m _ => m.property

@[simp]
theorem mem_countZ {A R : Type} [Reps A R] [Tabular A] {m : Ink A} {cap : ℕ} :
    m ∈ (countZ A cap).set ↔ m.card ≤ cap := .rfl

end Ink

namespace Book
variable (b : Book)

open Classical in
/-- The short code of a clear word. -/
def narrator (m : Ink b.Wave) : b.Code :=
  if h : b.Clear m then h.choose else 0

/-- Index of the coarse return tone. -/
def cue (m : Ink b.Wave) : Beat :=
  (b.narrator m).dot (Sum.elim (fun _ => 0) b.tone)

theorem clearVia_narrator {m : Ink b.Wave} (hm : b.Clear m) :
    b.ClearVia m (b.narrator m) := by
  rw [narrator, dite_eq_left hm]
  exact hm.choose_spec

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
