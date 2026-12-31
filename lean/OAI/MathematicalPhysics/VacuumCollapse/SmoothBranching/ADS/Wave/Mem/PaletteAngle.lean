module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Profile

/-!
# Ordinary-cell angular profiles

Reflecting proof, the angular synthesis inputs from cell mechanics.
Use the vertical branch with its enhanced symmetry in the veil
criterion. At a port with satellite there are two outputs: the
broad radiation at zero occupation, and a two-scale combination
upon activation. Frame coordinates are those of the dye's canopy.
Ground profiles are shared as long as width parameters are held
fixed (thus one ground profile can serve an entire channel of the
angular synthesis).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Density expressed in the cell frame. -/
def Stem.bodyRead (s : Stem) (ρ : KS2 → K) : KS2 → K :=
  ρ ∘ KS2.rotate s.can.frm

def Dye.colorRead (x : Dye) (σ : K) : KS2 → K :=
  σ⁻¹ • x.stem.bodyRead x.stem.ρ

variable [Through]

def Dye.doseRead (x : Dye) : KS2 → K :=
  x.stem.bodyRead (difZ Bud.ρ x.stem.toBud x.stem.dose.y)

open Angle Palette
variable [Palette]

class PaletteAngle where
  /-- Ground for main channels (width ℓ and satellite ratio t). -/
  broad (ℓ t : K) : KS2 → K
  /-- Ground for satellite channels. -/
  seed (ℓ t : K) : KS2 → K
  broad_good {p : Port} : p.Admits → Ground p.ell (broad p.ell p.ts)
  seed_good {p : Port} : p.Admits → p.ts ≠ 0 →
    Ground (p.ts*p.ell) (seed p.ell p.ts)
  color {p : Port} {σ} : p.Admits → σ ∈ pond →
    Clean false p.ell p.vert (broad p.ell p.ts)
      ((go p 1 σ 0).colorRead σ)
  dose {p : Port} {σ} : p.Admits → p.ts ≠ 0 → σ ∈ pond →
    ∃ N H,
      Clean true (p.ts*p.ell) p.vert (seed p.ell p.ts) N ∧
      Wide p.ell H ∧
      (go p 1 σ 0).doseRead = N + H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
