module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Soil: checklist for geometry of ordinary pens

Part of using geometry to run ordinary packets (ADS, esp. `breact`).
See `B.Stave.Law` (geometry and required coefficients), `K.DSL.Rule`
(palettes for moving along rulers), `Counter.Toll` (budget orientation).

For one cell's geometry there are three checks here.

1. **Firm**: unconditionally good geometry for the pen, given
   a particular stockpile of coefficients `A`. This is geometry at all
   scenarios, with accompanying mast witnesses.
2. **Against**: can interact with the given earlier palette (e.g.,
   we may meet a ruler in the pen while riding a ruler from that palette).
   Check this for *each* palette from an earlier (faster) packet.
3. **Aura**: technical conditions on the geometry at a finer toll,
   for terminal width control under repeated moves.

These don't yet include the optical probe conditions.

Recall that notation is arranged to allow any collection of scenarios
and a finite set indexing spectator variables.

The *installed* palettes are charged their own bandwidth (`wide`),
not specifying what bandwidth to use later for the moves.
This keeps the geometry checklist context independent: there are
no assignments based on particular sets of pens in a solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave ZoomCalc

variable [Zoom] {β ρ : Type}

/-- Replacement witness for a palette *as far as moves are concerned*.
It must have good chart conditioning (`η`); we don't require exceptionally
cheap warps for it.
-/
def Toll.Token (t : Toll) (f : β → (ρ → K) → Ruling) : Prop :=
  ∃ g : β → (ρ → K) → Ruling, Palette.Replace ⟨0, f⟩ ⟨0, g⟩ ∧
    Palette.Quality t.charge t.η t.charge ⟨0, g⟩

namespace Counter

/-- For palettes not necessarily derived from pens. -/
structure Anchor [Request] [Design] (t : Toll) (A : Ground β ρ → Prop)
    (f : β → (ρ → K) → Ruling) : Prop where
  quality : Palette.Quality t.charge t.charge t.fee ⟨0, f⟩
  installed : Palette.Installed t.wide ⟨0, f⟩ A

structure Soil (β ρ : Type) where
  stave : β × (ρ → K) → Stave K
  base : β × (ρ → K) → (Fin 4 → K) → Matrix (Fin 4) (Fin 4) K
  mast : β × (ρ → K) → Mast
  port : K
  tiled : Bool

namespace Soil

variable (s : Soil β ρ) (t : Toll)

abbrev staves := Function.curry s.stave
abbrev bases := Function.curry s.base
abbrev masts := Function.curry s.mast

/-- Palette from a chosen wing, charging moves at a given bandwidth. -/
def palette (h : ℝ) (e : Bool) : Palette β ρ where
  band := h
  rule b v := ⟨((s.staves b v).wing e).chart, ((s.staves b v).wing e).warp⟩

def Aura : Prop := ∀ e, t.Token (s.palette 0 e).rule

end Soil

namespace Soil

variable [Request] [Design] [Forecast] (s : Soil β ρ) (t : Toll)
  (z : Year) (p : Leaflet K) (a : Year.Cell)
  (A : Ground β ρ → Prop)

abbrev gear := t.gear z p a s.port s.tiled

structure Firm : Prop where
  valid : (s.gear t z p a).Valid
  stave (b) : Stave.Quality (s.gear t z p a) (s.bases b) (s.staves b)
  mast (b) : Mast.Quality (s.gear t z p a) (s.staves b) (s.masts b)
  stocked : Stocked A (s.gear t z p a) s.bases s.staves s.masts
  installed (e) : (s.palette 0 e).Installed t.wide A

/-- Note this doesn't inspect the earlier palette's band. -/
abbrev Against (c : Palette β ρ) : Prop :=
  Stave.Against A (s.gear t z p a) s.bases s.staves s.masts t.wide c.chart c.velocity

end Soil
end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
