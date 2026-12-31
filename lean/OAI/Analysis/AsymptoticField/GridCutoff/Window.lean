module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Offset

/-!
# Transverse cutoff

Coordinate windows with fixed safety margin `0.01`, and their product
in the first two slots.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.GridCutoff

variable [Scale] {d : ℕ} {p : AsymptoticVector d} {r s : 𝓡}

def window (r : 𝓡) (i : Fin d) (p : AsymptoticVector d) :=
  cgate (-r) r 0.01 (p i)

private theorem gap : (0 : 𝓡) < 0.01 := by norm_num

theorem regular_window (r) (i : Fin d) : Regular (window r i) :=
  (cgate.reg _ _ _).after (RegularOn.id.apply i)

theorem jetNorm_window (r) (i : Fin d) (p) : JetBound {v | ‖v‖ ≤ 1} (window r i) p 1 := by
  have h : CJetOffset {v | ‖v‖ ≤ 1} (· i) p 1 :=
    (CJetOffset.id_box p zero_le_one).offset.apply i
  exact h.feed (cgate.jetNorm (by norm_num))

theorem window_support {i} (h : window r i p ≠ 0) : |p i| < r :=
  cgate.abs_lt gap h

theorem window_one {i} (h : |p i| ≤ r - 0.01) : window r i p = 1 :=
  cgate.one_of_abs_le gap h

variable [NeZero d]

/-- Rectangular cutoff, margin `0.01`. -/
def pane (r s : 𝓡) (p : AsymptoticVector d) := window r 0 p * window s 1 p

theorem regular_pane (r s) : Regular (pane (d := d) r s) :=
  (regular_window _ _).mul (regular_window _ _)

theorem jetNorm_pane (r s) (p : AsymptoticVector d) : JetBound {v | ‖v‖ ≤ 1} (pane r s) p 1 :=
  (jetNorm_window ..).mul_one_left (jetNorm_window ..)

theorem pane_lt (h : pane r s p ≠ 0) : |p 0| < r ∧ |p 1| < s :=
  let ⟨a, b⟩ := mul_ne_zero_iff.mp h
  ⟨window_support a, window_support b⟩

theorem pane_support (h : pane r s p ≠ 0) : |p 0| ≤ r ∧ |p 1| ≤ s :=
  ⟨(pane_lt h).1.le, (pane_lt h).2.le⟩

theorem pane_one (x : |p 0| ≤ r - 0.01) (y : |p 1| ≤ s - 0.01) : pane r s p = 1 := by
  rw [pane, window_one x, window_one y, one_mul]

end AsymptoticField.GridCutoff

end

end OAI.Analysis
