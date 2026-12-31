module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPigmentPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Passive window sends (IV, Hp1)

A `Packet` is a smooth acceleration modeling one infinitesimal mixed
sky sender (passive window). We work in shrinking orientation. Macroscopically,
the packet comes from a narrow sky density approximating the mixed
derivative functional at one node. Push each sky sample as the standard
Hi outgoing stress for fixed duration, stopping outside the horizon.
Sky here includes the event variable and all three spatial momentum
coordinates. Smearing over all these variables makes the resulting
acceleration smooth even with a sharp duration cutoff.

`Stroke` is the geometric prerequisite for smooth smearing, only
involving a compact arc of one ray and local regularity of the medium
there (we don't ask about the horizon).

Parameter conventions: base node, geometry and duration are standard;
coefficients and packets can be hyper. The density's smooth jets are
allowed to cost subpower, while it converges distributionally to the
indicated differential functional, even against varying tests with
bounded jets of every fixed order.

The basic construction is exposed via `API`. No equation solver in this
interface; for the formulas with kernel, see also
`Stab.Port.KWF.API`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab
open Set Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-- Flow in sky for a given duration. -/
def move (g : Met) (d : ℝ) (z : Sky) : Sky := z.atTime g (z.t + d)

def runs (g : Met) (d : ℝ) (z : Sky) : Prop :=
  Lives g z.t z.phase (z.t + d)

def track (g : Met) (z : Sky) (T : ℝ) : Set (V 4) :=
  (fun d => (move g d z).1) '' Icc 0 T

open Classical in
/-- Scalar density pushforward by sky flow, computed by tracing back. -/
def slide (g : Met) (ρ : Sky → ℝ) (d : ℝ) (z : Sky) : ℝ :=
  if runs g (-d) z then |(fderiv ℝ (move g (-d)) z).det| * ρ (move g (-d) z) else 0

/-- Sky pushforward integrated down to spacetime. -/
def smear (g : Met) (q : V 4 → G) (T : ℝ) (ρ : Sky → ℝ) (x : V 4) : G :=
  ∫ d in Icc 0 T, ∫ p, slide g ρ d (x, p) • stress g q d (x, p)

/-- Smear wrapped into a spatial periodic force on the chamber. -/
def send (g : Met) (q : V 4 → G) (T : ℝ) (ρ : Sky → ℝ) : Ground G :=
  fun t x => PDE.periodize4 (smear g q T ρ) (tx t x)

/-- Narrow smooth density approximating a multiple of a mixed test. -/
structure Ink (σ : Laser.Scale) (g : Met) (a : Node) (c : Hy ℝ)
    (ρ : Hy (Sky → ℝ)) : Prop where
  tame : Tame σ.sub ρ
  support (U : Set Sky) : U ∈ 𝓝 (a.spot g 0) → Ev (tsupport ρ ⊆ U)
  test (f : Hy (Sky → ℝ)) :
    (∀ z : Hy Sky, Near (𝓝 (a.spot g 0)) z → AllJetAt .base 1 f z) →
    (∫ z, ρ z * f z) - c * mixed (fun w => f (a.spot g (0, w))) ≺ 1

def RawPacket (σ : Laser.Scale) (g : Met) (q : V 4 → G)
    (a : Node) (T : ℝ) (c : Hy ℝ) (F : Hy (Ground G)) : Prop :=
  ∃ ρ : Hy (Sky → ℝ), Ink σ g a c ρ ∧ Ev (F = send g q T ρ)

variable {θ : Turf}

/-- A passive window send by narrow smooth density pushforward.
Only the `site.i` and `u` fields of s are used; repeat/retune defeq. -/
abbrev Packet (σ : Laser.Scale) (s : Show θ)
    (a : Node) (T : ℝ) (c : Hy ℝ) (F : Hy (Ground G)) : Prop :=
  RawPacket σ s.site.i s.u.uncurry a T c F

/-- Compact smooth outgoing segment (no crossing assertion). -/
structure Stroke (g : Met) (q : V 4 → G) (z : Sky) (T : ℝ) : Prop where
  pos : 0 < T
  lives : runs g T z
  path {x} : x ∈ track g z T → ∀ᶠ y in 𝓝 x,
    rad (sp y) < 0.12 ∧ Reduced.Good (q y) ∧ g y = Reduced.decode (q y) ∧
    ContDiffAt ℝ ∞ q y

/-- A smooth outgoing segment escaping through the sheet, avoiding the puncture. -/
structure Cruise (s : Show θ) (z : Sky) (T : ℝ) : Prop
    extends Stroke s.site.i s.u.uncurry z T where
  ne : z.2 ≠ 0
  punctured {x} : x ∈ track s.site.i z T → sp x ≠ (s.site.shell.red (x 0)).1
  outside : 0 < s.site.shell.sheet.gap (move s.site.i T z).1

/-- Packet cost and support bounds. -/
structure Fresh (σ : Laser.Scale) (K : Set (V 4)) (F : Hy (Ground G)) : Prop where
  profile : Ev (Ha.Profile ⊤ F)
  tame : Tame σ.sub F.uncurry
  support (U : Set (V 4)) : IsOpen U → K ⊆ U → Ev (Ha.footprint F ⊆ U)
  past (t : ℝ) : (∀ x ∈ K, t < x 0) → Ev (∀ s ≤ t, F s = 0)
  future (t : ℝ) : (∀ x ∈ K, x 0 < t) → Ev (∀ s ≥ t, F s = 0)

class API : Prop where
  packet {σ : Laser.Scale} {g : Met} {q} {a : Node} {T : ℝ} {c : Hy ℝ}
    (ha : a.Good g) (hc : c ≲ 1) : ∃ F : Hy (Ground G), RawPacket σ g q a T c F
  fresh {σ : Laser.Scale} {g q} {a : Node} {T c F}
    (h : Stroke g q (a.spot g 0) T)
    (p : RawPacket σ g q a T c F) : Fresh σ (track g (a.spot g 0) T) F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
