module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Availability of the exterior and zoom equations

Final coordination layer for a WKB site. In particular we can install
wet reef inlets (through-packet equations) at all active foci of an
online site; their equation data copy strictly, not just up to
negligible error, when moving to a mixed site.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

open Control Control.Bank Cyl Ultra

/-- Raw reserve and domain. -/
theorem Theater.Online.safe [SafeAPI] {w : Theater} (hw : w.Online) :
    Safe w.site.mint w.site.ticks :=
  hw.cert.toRawOK.safe

namespace Control.Bank

/-- All live slots equipped. Echo copies included. -/
structure Equipped (s : Site) : Prop where
  effective {i} (hi : s.has i) : s.way.Effective s.T i
  wet {i} (hi : s.has i) : s.way.Wet i (s.way.zoomParam s.T i)
  param_echo {i} (hi : s.has i) (n : ℤ) :
    s.way.zoomParam s.T (i.shift (n * s.ticks)) = s.way.zoomParam s.T i
  link_echo {i} (hi : s.has i) (n : ℤ) :
    s.way.link (i.shift (n * s.ticks)) = s.way.link i
  here_echo {i} (hi : s.has i) (n : ℤ) (z) :
    s.way.here (i.shift (n * s.ticks)) z = dy (n * s.ticks) (s.way.here i z)

/-- At an inherited packet. -/
structure Reused (s t : Site) : Prop where
  param {i} (hi : t.has i) : s.way.zoomParam s.T i = t.way.zoomParam t.T i
  link {i} (hi : t.has i) {z} (hz : ‖z‖ ≤ 1) : s.way.link i z = t.way.link i z
  here {i} (hi : t.has i) : s.way.here i = t.way.here i

local notation "L₁" => Budget.level 1

/-- Costs. Equation parameters enjoy absolute bounds; the other prices
are only level-one. -/
structure Seat (W : Hy Way) (d : Hy VField) (i : Hy UnitID) : Prop where
  param {z : Hy X} (hz : Ev (‖z‖ < 1)) :
    SmoothJetAt Budget.base 1 (W.zoomParam d i) z
  link {z : Hy X} (hz : Ev (‖z‖ < 1)) :
    SmoothJetAt L₁ 1 (W.link i) z
  linkInv {z : Hy X} (hz : Ev (‖z‖ < 1)) :
    SmoothJetAt L₁ 1 (fun z => (W.link i z)⁻¹) z
  H : ‖W.H i‖ ≲[L₁] 1
  Hinv : ‖(W.H i)⁻¹‖ ≲[L₁] 1
  span : W.span i ≐[L₁] 1
  /-- Eikonal conversion on a chamber phase (absolute metric in zoom,
  Bank increment in the chamber). -/
  eik {z : Hy X} (hz : Ev (‖z‖ < 1))
      {φ : Hy (X → ℝ)} (hφ : Ev (ContDiffAt ℝ ∞ φ (W.blow i z)))
      {u : Hy G} (hu : ‖u‖ ≺[L₁] 1) :
    Ev (Way.zoomEik (W.zoomBase i z + W.link i z *ᵥ u, grad (φ ∘ W.blow i) z) =
      W.span i ^ 2 * symb
        (Reduced.psym (encode ((W.bank d).frame i.origin (W.blow i z)) u))
        (grad φ (W.blow i z)))

class SpotAPI : Prop where
  equipped {w : Theater} (hw : w.Online) : Ev (Equipped w.site)
  reused {w v : Theater} {b} (h : w.Inherits v b) (hw : w.Online) (hv : v.Online) :
    Ev (Reused w.site v.site)
  seat {w : Theater} (hw : w.Online) {i : Hy UnitID} (hi : Ev (w.site.has i)) :
    Seat w.site.way w.site.T i

end Control.Bank

namespace Theater.Online
export Control.Bank.SpotAPI (equipped seat)
end Theater.Online
namespace Theater.Inherits
export Control.Bank.SpotAPI (reused)
end Theater.Inherits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
