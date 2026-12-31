module

public import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-!
# The punctured disk as a subtype of classical points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open Filter Topology

abbrev Pt (p : ℕ) [Fact p.Prime] := {z : K p // Good z}

variable {p : ℕ} [Fact p.Prime]

lemma good_open : IsOpen {z : K p | Good z} :=
  (isOpen_lt continuous_norm continuous_const).inter isOpen_compl_singleton

namespace Pt

instance : Inhabited (Pt p) := ⟨⟨_, good_base p 0⟩⟩

open Classical in
def «at» (z : K p) : Pt p :=
  if h : Good z then ⟨z,h⟩ else default

@[simp] lemma at_val (z : Pt p) : Pt.at z.val = z := dite_eq_left z.prop

lemma val_at {z : K p} (h : Good z) : (Pt.at z).val = z := by simp [Pt.at, h]

lemma continuousAt_at {z : K p} (h : Good z) : ContinuousAt Pt.at z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_id.congr ((good_open.eventually_mem h).mono fun _ h => (val_at h).symm)

/-- Weak PSH of the totalized function on the punctured disk. -/
def wpsh (f : Pt p → ℝ) := BLine.WPSHOn (punct p) (f ∘ Pt.at)

end Pt
end OAI.NumberTheory.Langlands.Cyc
