module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Checkpoint coat

We accumulate programs ("ink") for some of the ordinary cells.
In evaluating the effective fields at a checkpoint we have to include
these. Even away from a checkpoint we encounter similar operands
when e.g. extending a region of high accuracy. Compare breact in ADS.

Three wires are relevant here: the real getter (for positive year),
the incoming coat, and the outgoing one. For concreteness we have
fixed a shape for the programs; the format of actual storage (needed
for renewing regularity and special structure) can be quite different.
The bus here is the state, not a token.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Stage

/-- One program per cell. Only read on active cells. -/
abbrev Coat [Request] [Design] (R C : Type) := Year.Cell → Pen.Ink R C

/-- Checkpoint accessor. -/
class CoatStore [Request] [Design] [Forecast] [Block] where
  coat : Input → Bus → Coat ℝ ℂ

section
variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- Incoming coat, from startup or via checkpoint. -/
class TrayCoat where
  f [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Coat K KC

/-- Outgoing coat (for cells of the next year). -/
class OutCoat where
  f [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Coat K KC

end

/-! ## Validity for use at one ordinary cell

These are common minimal criteria for invoicing the effective
equations. We use them even during the approach to making corrections;
when the programs are going to be used in the actual passes there
will be additional criteria.

We allow programs in families (the spectator `v`); for instance
themselves lasting through an auxiliary run of programming before
specializing at a point. We have typically suppressed other clocks
by the time we see these programs.
-/

namespace Coat
variable [Request] [Design] [Forecast]

/-- Minimum valuation. -/
abbrev fee (y : Year) : ℝ := y.f * y.menu.v 222

/-- Width allowance in non-offset variables. -/
abbrev width (y : Year) : ℝ := y.x * c 99.9999

variable [Zoom]

local notation "X" => Fin 4 → K
local notation "D" => K × K × (X)

/-- Joint clearance. Tested within the pattern of active lanes. -/
structure Ready (s : Pen.Staff) (y : Year) (tiled : Bool) (f : K → Pen.Ink K KC) : Prop where
  lifts (l : s.Lane) (e σ : Bool) : Lifts (fun z : D => f z.2.1 l e σ (z.1, z.2.2))
  hol (l : s.Lane) (e σ : Bool) (p : D) :
    Hol (fun z : D => f z.2.1 l e σ (z.1, z.2.2))
      (disc y.uThin p.1 ×ˢ disc (width y) p.2)
  price (v) (l : s.Lane) (e σ p) : Price (fee y) (f v l e σ p)
  conj (v) (l : s.Lane) (e σ p) : star (f v l e σ p) = f v l e (!σ) p
  periodic (v) (l : s.Lane) (e σ z z' x) (hz : IntK (z' - z)) :
    f v l e σ (z', x) = f v l e σ (z, x)
  flat (h : tiled = false) (v) (l : s.Lane) (e σ z z' x) :
    f v l e σ (z', x) = f v l e σ (z, x)

/-- A period or symmetry link. -/
def Moves (s : Pen.Staff) (f g : Pen.Ink K KC) (mv : (X) → (X)) : Prop :=
  ∀ (l : s.Lane) e σ z x, g l e σ (z, mv x) = f l e σ (z, x)

/-- Presentation from real programs. -/
structure Link (s : Pen.Staff) (f : Pen.Ink K KC) (g : Ultra.Hy (Pen.Ink ℝ ℂ)) : Prop where
  ink (l : s.Lane) (e σ) : ModelsOn (f l e σ) (g l e σ) Set.univ

variable (s : Pen.Staff)

theorem Ready.zero (y : Year) (tiled : Bool) : Ready s y tiled (fun _ => 0) where
  lifts _ _ _ := LiftsOn.const 0
  hol _ _ _ _ := Hol.const 0
  price _ _ _ _ _ := Price.zero
  conj _ _ _ _ _ := star_zero _
  periodic := by intros; rfl
  flat := by intros; rfl

omit [Request] [Design] [Forecast] in
theorem Moves.zero (mv : (X) → (X)) : Moves s 0 0 mv := fun _ _ _ _ _ => rfl

omit [Request] [Design] [Forecast] in
theorem Link.zero : Link s 0 0 where
  ink _ _ _ := ModelsOn.const Reads.zero

end Coat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
