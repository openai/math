module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# The two axis degrees

Upper semicontinuous relaxation of the raw charges on their common
finite locus. Taking this envelope directly on cuts (before Lovász
extension) is a variant of S7 of Paper 9.

-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- Common finite locus in the actual generic lattice. -/
@[expose] def Good (x) := F.Actual x ∧ ∀ i, F.free.charge i x ≠ ⊥

namespace Model

variable {F} (M : F.Model)

/-- Adherent upper limit of an axis charge. -/
@[expose] def axisLimit (i : Bool) (x : F.Generic) : EReal :=
  limsup (M.charge i) (𝓝[{z | F.Good z}] x)

open Classical in
/-- Relaxed axis degree (default 0). -/
def axis (i : Bool) : Degree F.Generic :=
  if h : ∃ d : Degree F.Generic, ∀ x, d x = M.axisLimit i x then h.choose else 0

theorem axis_of (i) (h : ∃ d : Degree F.Generic, ∀ x, d x = M.axisLimit i x) (x) :
    M.axis i x = M.axisLimit i x := by
  rw [axis, dite_eq_left h]
  exact h.choose_spec x

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
