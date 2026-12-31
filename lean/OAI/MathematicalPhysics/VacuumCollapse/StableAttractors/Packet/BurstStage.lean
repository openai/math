module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstBirth

/-!
# The single-pulse formula

For EClip and EBirth. A pulse is played against a regular background
in a moving chart, with cusp-subtraction slots (see Source). Besides
the outgoing message we allow a direct response term in the played
pulse. The "flash" is its forecast contribution to the acceleration,
itself localized to the slot (or, with a direct term, decaying out
from the slot). Crucially, the beam is an approximate homogeneous
solution where needed, and in the flash we count *only* the ramp
commutator on the beam (plus acceleration of the direct term),
so as to achieve this localization.

Coordinates: `chart` maps aligned to Eulerian, at any time. For a
particular birth go from comoving to Eulerian by `chart` after
`com`. The depth in the shell formula is that of the birth
(when `c` is its center). Metric components here in Eulerian frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (rates cfg)
open Cyl (focus)
open ER

/-- Complex message in comoving variables, in primitive form. -/
abbrev CMsg := X 3 → Fin 2 → ℂ

abbrev CLight := X 4 → Ten ℂ

/-- Act separately on real and imaginary parts. -/
def duet {U W ι κ : Type} (S : (U → ι → ℝ) → W → κ → ℝ)
    (f : U → ι → ℂ) (x : W) (i : κ) : ℂ :=
  ⟨S (fun y j => (f y j).re) x i, S (fun y j => (f y j).im) x i⟩

variable [Epoch]

/-- Background data for one pulse. Metric in Eulerian coordinates.
The amplitude allows for variable scale. -/
structure Stage where
  fr : Frozen
  g : TenF
  slots : ℝ → Source.Slots cfg
  amp : ℝ → ℝ

namespace Stage

variable (s : Stage)

def chart := Source.chart (fun t => (s.slots t).pose)

def back := Source.unchart (fun t => (s.slots t).pose)

def axis (t : ℝ) : Ten ℝ := s.g (s.chart (X.cons t focus))

/-- In the moving chart. -/
def casing (c : ℝ) (m : Source.Profile) (y : X 4) : Ten ℝ :=
  let t := y 0
  let x := X.tail y
  (Source.cut x * s.amp t) • Source.shell (s.axis t) (s.slots t) rates m (t - c) x

/-- The uncut pulse (Eulerian); centered at time c, from real message m. -/
def cast (c : ℝ) (m : Source.Profile) : TenF := s.casing c m ∘ s.back

/-- On complex messages. -/
def beam (c : ℝ) (m : CMsg) : CLight := duet (s.cast c) m

/-- Local linearized operator. -/
def L (u : CLight) : CLight := duet (s.fr.linF s.g) u

variable [Cur]

/-- Burst with a direct term. -/
def fire (b : Birth) (m : CMsg) (extra : CLight) : CLight :=
  fun x => b.ramp (x 0) • s.beam b.center m x + extra x

/-- The associated flash. -/
def flash (b : Birth) (m : CMsg) (extra : CLight) : CLight :=
  fun x => s.L (s.fire b m extra) x - b.ramp (x 0) • s.L (s.beam b.center m) x

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
