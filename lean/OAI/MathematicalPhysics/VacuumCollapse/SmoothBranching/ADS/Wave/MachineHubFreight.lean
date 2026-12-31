module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxMarks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic

/-!
# From the packet bank to wall data

For the station equations (ADS Q–I). Sets up the transformation that
injects packets via wall data, and, in the reverse direction, reads
gradients from drives.

These are positive-wave and Hamiltonian conventions:

* In space-time a positive wave is doubled with its conjugate.
* The adjoint property uses the real pairing `Bank.pair` with factor 2.
* At the station the driving result is divided by the **cube** of
  the amplitude.

Blending of charges, irregular multicell gaps, and extension of
the primary packet set can all be handled with the same operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Lab Echo

variable [Request] [Design] [Block] [Loom]

namespace Grid

/-- Inject packet data as wall data. -/
def send (g : Grid) (X : Bank) : WallTen :=
  fun θ => Grav.kWallReal (g.wave X θ)

/-- Unscaled wall extraction: adjoint of `send` on its working packets.
The coefficient has both signs available; `markAdj` takes the positive part.
We do not extract at word zero. -/
def extract (g : Grid) (Λ : WallTen) : Bank :=
  fun i w =>
    open Classical in
    if IntWord w ∧ w ≠ 0 then
      K.sqrt (g.u i) • Pack.markAdj (g.q i) (g.u i)
        (fun x => Phase.coeff
          (fun θ => (Λ θ x).map (fun z => (z : KC))) (Phase.single i w))
    else 0

/-- Build a cold plan. -/
def plan (g : Grid) (c : Tray) (ext : Bool) (p : ℝ) (s : Strip) : Plan where
  s := s
  g := g
  c := c
  p := p
  ext := ext
  heat := none

/-- Canonical strip that works for both versions of the primary cells. -/
def skim (g : Grid) : Strip :=
  Strip.narrow g (g.u 0 * mon 8) 0

end Grid

/-- Overall amplitude at the station, setting
`(2*qOpt) * amp² = M`. -/
def amp [OptNorm] : K :=
  K.sqrt (mon (s 600) / (2 * K.real qOpt))

/-- Actual speed given the detuning parameters at the station. -/
def Speed.actual (σ : Speed) : Speed :=
  (mon (s 600) / K.pi) • σ

/-- Speed scaling factor at amplitude a, including the 1/π for half-cycle conventions. -/
def speedFactor [OptNorm] (a : K) : K :=
  a ^ 2 * (2 * K.real qOpt) / K.pi

/-- Station factor converting extracted drives into the Hamiltonian normalization. -/
def reportFactor [OptNorm] [SecNorm] : K :=
  (-K.real qDrive) / (2 * K.real qOpt * amp ^ 3)

/-- Report drives to station mechanics. -/
def Grid.report [OptNorm] [SecNorm] (g : Grid) (Λ : WallTen) : Bank :=
  reportFactor • g.extract Λ

namespace Boat

def actual (v : Boat) : Speed := v.speed.actual

/-- Input wall data (before overall amplitude). -/
def mom (v : Boat) : WallTen :=
  v.grid.send v.x

/-- Input wall data at the station. -/
def target [OptNorm] (v : Boat) : WallTen :=
  amp • v.mom

/-- Basic conditions on the waves. The grid may be incomplete or shifted.
These are also usable far away from the station scales. -/
structure Light (v : Boat) (k : ℝ) (c : Tray) (ext : Bool) (p : ℝ) : Prop
    extends Bank.MatchGrid v.grid c ext p v.x where
  lower : 10 * Jj ≤ k
  reg : v.grid.Reg k
  x_price : Price (-k) v.x
  speed_price : Price (-k) v.speed

/-- Conditions for the regular station operator. -/
structure Port (v : Boat) (plate : Tray) (ext : Bool) (p : ℝ) : Prop
    extends Light v (c 112) plate ext p where
  primary : v.grid.u 0 ≠ 0
  start : v.grid.q 0 = 0

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
