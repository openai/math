module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI

/-!
# Angular channels using frozen cells

Reflecting synthesis. At an ordinary channel, each radiation prototype comes
from an excursion endpoint with frozen mass. The same channels can do double
duty: nearly isotropic foundation for layout, and then angular corrections.
Later ordinary channels used in the foundation (beyond the first satellite
threshold) only need to do the former.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mem Lock Angle

variable [Request] [Design] [Block]

/-- Frame at pitch node. -/
def pitchFrame (k : K) : KS3 :=
  Mem.frame (K.sqrt (1 - pitch k ^ 2)) (pitch k)

variable [Loom] [Palette] [Ice]

def frozen (p : Port) (t α : K) : Dye :=
  Palette.go p t (Ice.mass p t) α

def lit (p : Port) (t α : K) : KS2 → K :=
  (frozen p t α).stem.toBud.ρ

def ordinaryChannel (m : K) : Channel where
  core k x :=
    let p := port false m k
    lit p 1 0 (KS2.rotate (pitchFrame k) x) / Ice.mass p 1
  rate k _ := Ice.mass (port false m k) 1
  aux _ := 0

class FrostLaw : Prop where
  frame {p : Port} {k σ : K} (α : K) :
    p.Admits → p.c = pitch k → σ ∈ pond →
    (Palette.go p 1 σ α).stem.can.frm = KS3.az α * pitchFrame k

  push_az {n : K} (k : K) (f : KS2 → K) (x : KS2) : IntK n →
    push k (azIndex n) (fun y => f (KS2.rotate (pitchFrame k) y)) x =
      f (KS2.rotate (KS3.az (turnStep*n))⁻¹ x)

  ordinary_joint : Channel.Joint ordinaryChannel (chanZ (a₁/8)).set
  ordinary_valid {m : K} : m ∈ (chanZ (a₁/8)).set →
    (ordinaryChannel m).Valid false (width m)
  ordinary_push {m k : K} (a : K) (x : KS2) :
    m ∈ (chanZ (a₁/8)).set → k ∈ pitchZ.set →
    let p := port false m k
    push k a ((ordinaryChannel m).core k) x = lit p 1 (spin a) x / Ice.mass p 1

  /-- Folding a channel with no auxiliary output. -/
  fold_pure (C : Channel) {y : K → K → K} (x : KS2) :
    LiftsOn (fun p => C.core p.1 p.2) (pitchZ.set ×ˢ Set.univ) →
    NodeLifts y → C.aux y = 0 →
    fold (C.send y) x =
      ∫ᶻ k, integralZ spinZ (y k) * fold (push k 0 (C.core k)) x ∂pitchZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif
