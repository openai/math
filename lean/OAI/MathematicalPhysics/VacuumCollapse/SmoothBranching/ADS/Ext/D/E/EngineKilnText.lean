module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material

/-!
# Kiln calculations

The aperture transactions and their effects in pre-existing chambers
(ADS `dann`, F D7–10). Low vocabulary for the skeletal calculation on
a metric, before installing it in a particular shear stage of a particular
era.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

section
namespace Engine.Kiln
open ZoomCalc Raw

variable [Request] [Design] [Forecast] [E.Size] [Zoom]

/-- Waveform; common currency for seeds, metrics (including oscillator mean)
and equation stresses. Same passive coordinates. -/
abbrev Packet (m : Menu) := Air → MP (Fin (G.dim m))

variable {m : Menu}

namespace Packet

def FSymm (u : Packet m) : Prop :=
  ∀ a z, (u a z).IsSymm

/-- Admissible for the metric, up to a price check on size. -/
structure Met (h : Hearth (Fin (G.dim m))) (u : Packet m) : Prop where
  has : h.Has u
  symm : u.FSymm
  sliced (a) : (h.plan a).Sliced (Clock.osc (u a))

def split (u : Packet m) : Fuel (Fin (G.dim m)) :=
  (fun a => Clock.mean (u a), fun a => Clock.osc (u a))

def spill (venue : Air → MF) (u : Packet m) : Fuel (Fin (G.dim m)) :=
  (venue + u.split.1, u.split.2)

end Packet

/-- Liftable family of packets; all variables jointly. -/
abbrev LiftsPacket {σ R : Type} [Reps σ R] (f : σ → Packet m) : Prop :=
  Lifts (fun z : σ × Site (Fin (G.dim m)) => f z.1 z.2.1 z.2.2)

end Engine.Kiln
end

namespace Place.Book

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] (b : Book)

abbrev bill (j : ℕ) : ℝ := b.f * Rung.fee b.page j
abbrev pay (j : ℕ) (x : ℝ) : ℝ := x * b.bill j
abbrev leaf (j : ℕ) : ℝ := b.pay j (1 + 0.26 / Rung.order)
abbrev flameLeaf (j : ℕ) : ℝ := if j = 0 then b.f * b.page.v 233.6 else b.leaf j
abbrev cutLeaf : ℝ := b.flameLeaf 0
abbrev tine : ℝ := b.f * b.page.v 233.28
end Place.Book

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
