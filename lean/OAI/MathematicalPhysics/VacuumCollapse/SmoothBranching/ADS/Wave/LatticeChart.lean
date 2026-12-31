module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WBaseSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud

/-!
# Station chart maps

Reflecting proof; see `ADS`, chapters on mechanics and synthesis.
Here are several maps used on the `Sh` variables, giving e.g. the split
packet terms and gas-based layout and detuning.

* The cell scale `u` is a common (state-dependent) factor times a
  site-dependent constant; absorb further changes of scale into
  the waves.
* Use gas forcing **before** solving for positions. This allows a
  simple scaling on the ordinary time equations.
* Occupation conventions as in `Bud`; e.g. a satellite profile
  is available already at zero occupation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

abbrev axisZ [Zoom] : Fin 3 → K := Pi.single 2 1

variable [Request] [Design] [Block]

/-- Level coefficient. Used with the adjusted gas potential in
cell level matching. The cell scale is Δ times
`mon Vv * β`. This coefficient absorbs the self-log compensation
and the constant from the distant scalar kernel. -/
def gasH (β : K) : K := K.log (2 / (mon Vv * β)) - const0

variable [Loom]

namespace Vapor

def mass (σ : Site → K) : K := integralZ siteZ σ

def spacing (σ : Site → K) : K := K.pi / mass σ

def adjust (σ : Site → K) : K := (∫ᶻ i, (σ i)^2 ∂siteZ) / (2 * mass σ)

end Vapor

namespace Sh
variable (x : Sh)

/-- At zero gas force. -/
def calm : Sh := { x with f := 0 }

def ρ (i : Site) : KS2 → K := budρ (x.lam i) (x.X i)

def σ (i : Site) : K := budMass (x.lam i) (x.X i)

def Δ : K := Vapor.spacing x.σ

/-- Scalar detuning. -/
def d0 : K := x.D + const0 * Vapor.mass x.σ - Vapor.adjust x.σ

/-- Rotational speed along axis (`Speed.Ω` before scaling is
`rate • axisZ`). -/
def rate : K := (x.Δ * mon Vv)⁻¹

section Loft
variable [Loft]

def u (i : Site) : K := x.Δ * mon Vv * Loft.beta i

def H (i : Site) : K := gasH (Loft.beta i)

def freqs (i : Site) : Word := (x.u i)⁻¹ • x.nu i

open Classical in
def phases : Phase := if h : Lifts x.freqs then ⟨_, h⟩ else 0

theorem phases_of_lifts (h : Lifts x.freqs) : x.phases.val = x.freqs := by
  rw [phases, dite_eq_left h]

def speed : Speed where
  d0 := x.d0
  Ω := x.rate • axisZ
  ν := x.phases

/-- Columns in the packet equation. -/
def cols (i : Site) : Sheaf :=
  x.t i • Loft.timeCol i +
  x.k i • Loft.tiltCol i +
  ∑ j, x.ph i j • Loft.phCol i j

end Loft

def scale : K := mon Ar / (Loom.N * x.Δ)

def g [Turn] : KS2 → K := x.scale • Turn.cmd

def h [Turn] : KS2 → K := x.scale • Turn.imp

variable [Vapor]

def q : Site → K := Vapor.q x.σ x.f

def gap : Site → K := Vapor.gap x.σ x.f

def pot : Site → K := Vapor.pot x.σ x.f

def moment : MomentVec := MomentVec.sample x.q x.ρ

section Through
variable [Through]

def field (t : K) (n : KS2) : K :=
  ∫ᶻ i, Through.val (t - x.q i) (x.ρ i) n ∂siteZ

def fieldTime (t : K) (n : KS2) : K :=
  ∫ᶻ i, Through.time (t - x.q i) (x.ρ i) n ∂siteZ

/-- Angular mismatch for a given command. -/
def U (g : KS2 → K) (t : K) : KS2 → K :=
  x.W + K.sin (2*t) • g - x.field t

def U' (g : KS2 → K) (t : K) : KS2 → K :=
  (2 * K.cos (2*t)) • g - x.fieldTime t

/-- Impact potential at the primary from ordinary sites. -/
def fieldImpact (n : KS2) : K :=
  ∫ᶻ i, (if i = 0 then 0 else Through.impact (-x.q i) (x.ρ i) n) ∂siteZ

end Through

variable [Loft]

def grid : Grid where
  q := x.q
  u := x.u

/-- Local scalar level, after gas potential and scale log terms. -/
def b (i : Site) : K := x.D - x.pot i - x.σ i * H i

/-- Local bud at relative rotation speed w. -/
def bud (w : K) (i : Site) : Bud where
  lam := x.lam i
  X := x.X i
  nu := x.nu i
  W := x.W
  w := w • axisZ
  b := x.b i

/-- Bud in the leading system (calm: zero gas force). -/
def bulb (i : Site) : Bud := x.calm.bud (Loft.beta i) i

variable [Through]

/-- Compensation in the packet equation. -/
def addCol (g : KS2 → K) (i : Site) : Sheaf :=
  fun w =>
    Pack.mADens (fun n => x.U g (x.q i) n) (x.X i w) +
    x.u i • Pack.mATime (fun n => x.U' g (x.q i) n) (x.X i w)

/-- Packet residual in the leading system. -/
def packet (i : Site) : Sheaf := (x.bulb i).G + x.cols i

end Sh

/-- Regular station state. -/
class Cleared where
  x : Sh

/-- Screened station state (before rounding). -/
class Lit where
  x : Sh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
