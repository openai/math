module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor

/-!
# Waveforms at both ends

Use either end of the spacetime as the outward end. The convention here
for the Bondi news and for the signal derived from it is the one in the
reflecting experiment. We can take these directly on a cap: even if the
interior is singular the cap has an isometric *through-scri* backup all
the way to its vertex, and has the exact static end and calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set ADS
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff

/-- Full calibration with a few identities spelled out. -/
structure Calibrated (b : Box) : Prop extends Marked b where
  static_cut {y} : 10 * b.R ≤ rad y →
    b.cut (-Static.Raw.star 1 (Static.Raw.areal 1 (rad y))) (dir y) =
      tx (Static.B 1 b.R y) y
  velocity (u) {x} : x ≠ 0 →
    pd 0 (fun z : V 4 => b.cut (z 0) (sp z)) (tx u x) =
      (b.scale u x)⁻¹ • Coord.gradUp b.c.g b.c.Ω (b.cut u x)
  cd_transverse (u) {x} : x ≠ 0 →
    ContDiffAt ℝ ∞ (fun z : V 4 => b.transverse (z 0) (dir (sp z))) (tx u x)
  angular (u) {x} : x ≠ 0 →
    (b.shear (tx u x)).IsSymm ∧ (b.shear (tx u x)).trace = 0 ∧ b.shear (tx u x) *ᵥ x = 0

def CapWing.full (w : CapWing) (R : ℝ) : Box := ⟨w.area R, R, w.c, w.v, 0, 0⟩

namespace Car

variable {X : Type} (a : Car X)

def full (b : Bool) (x : X) := (a.cap b x).full a.R

def seed (x : X) : AFSeed := ⟨a.data x, a.R⟩

def signal (b : Bool) (x : X) := Tangent.radiation (a.full b x).news

/-- Smooth family. News on one side depends only on the label for
that side. Compact waveform tests are available at all regulars,
with even exact equality of the signal. Finally, the signal is
enough to determine the news (in this marking). -/
structure Radiates [TopologicalSpace X] (r : Raw X) : Prop where
  calibrated (b x) : Calibrated (a.full b x)
  tends (b x q) : cyl.TendsTensorAt ∞ (𝓝 x) (a.signal b) (a.signal b x) q
  N_tends (b x z) : sp z ≠ 0 →
    TendsCAt ∞ (𝓝 x) (fun y => (a.full b y).news) (a.full b x).news z
  same (b) {i j : Pair} : i b = j b → ∀ z : V 4, sp z ≠ 0 →
    (a.full b (r.label i)).news z = (a.full b (r.label j)).news z
  quiet (x) : x ∈ r.regular → ∃ B, (a.seed x).Quiet B
  cover (x) : x ∈ r.regular → ∀ (b : Bool) (K : Set cyl), IsCompact K →
    ∃ w ∈ (a.seed x).experiment.waves, w.pol = (if b then .future else .past) ∧
      K ⊆ w.dom ∧ w.signal = a.signal b x
  determines (b x y) : a.signal b x = a.signal b y → ∀ z : V 4, rad (sp z) = 1 →
    (a.full b x).news z = (a.full b y).news z

end Car

class WaveAPI : Prop where
  radiates {X : Type} [TopologicalSpace X] {r} {a : Car X} : a.Ready r → a.Radiates r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
