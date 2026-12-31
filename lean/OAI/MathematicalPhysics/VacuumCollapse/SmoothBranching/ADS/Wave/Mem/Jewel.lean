module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Release
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI

/-!
# Packet facts behind a cell

Reflecting proof. Links back to the cell construction (`EmberPrimary`
and `EmberTone`). In particular these give packet representations and
geometry at sharp widths by `CoverTheory.frame`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Palette WGeo

variable [Through]

section
variable [Book] [Prime]

class EmberPrimary : Prop where
  get : ∃ s : Seat, ∃ z, s.Hot true (1-a₀) (1-a₀) z ∧ s.ember true z = Prime.stem

end

variable [Palette]

class EmberTone : Prop where
  get {p : Port} {t σ} :
    p.Admits → p.ts = 0 → t ∈ road → σ ∈ pond → ∀ α,
      ∃ r, ∃ s : Seat, ∃ z,
        ExactPrice r p.ell ∧ s.Hot false r r z ∧ s.ember false z = (go p t σ α).stem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
