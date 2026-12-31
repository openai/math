module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Winds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Badge

/-!
# Linking the cycles

Choose layouts and wages (packet amplitude factors) with successful
echo-kernel tests through each segment. Here widths for device duties
can still be arbitrarily small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cyl Stab.Port
open scoped ContDiff

structure Link where
  nodes : Cards Node
  wage : Cards ℝ
  tol : ℕ → ℝ
  knobCap : ℕ → ℝ
  C : ℕ → ℝ

structure Link.OK (l : Link) (k : ℕ) (a : Road) (m : Manifest) (w : Winds) : Prop where
  match_node : l.nodes.Match a.schedule Node.shift
  match_wage : l.wage.Match a.schedule (fun _ => id)
  tol_pos (n) : 0 < l.tol n
  knobCap_pos (n) : 0 < l.knobCap n
  mark (n t) {i : UnitID} : i.Active n → rad (sp (l.nodes n t i).event) < w.δ n / 2
  clear (n t) : Flight.Clear n (a.raw n t) (l.nodes n t)
  circuit (n : ℕ) (t : unitInterval) (s : Site) :
    Plain k a m n t (l.nodes n t) (l.wage n t) (l.tol n) s →
    IsCd ∞ s.g → IsCd ∞ s.T →
    (∀ i, s.has i → 10 ≤ s.wait i ∧ 0 < s.width i ∧ s.width i ≤ l.knobCap n) →
      Circuit.Badge n t (w.j n) (w.D n t) (l.C n) s

class Link.API : Prop where
  make (k : ℕ) (a : Road) (m : Manifest) (w : Winds) :
    5 ≤ k → a.Good k → w.OK k a m → Layout.Stencil a → ∃ l : Link, l.OK k a m w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib
