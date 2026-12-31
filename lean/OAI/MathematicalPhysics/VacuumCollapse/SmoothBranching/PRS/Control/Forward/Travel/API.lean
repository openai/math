module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlForwardRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.RadarGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Travel through a packet

PRS III.G.4. We solve approximately for one forcing pulse (wavelet times slow field)
using a slow modulation transported down the ray; for a focal packet we continue the
wave through the focus by diffraction. The key estimates concern interaction with
another wave issuing from the same packet: the modulation has an angular gain, and the
residual interaction near the focus has angular cancellation.

Here is the interface. Rays are supplied by the theater geometry; the waveform is
canonical. The packet-specific hypotheses are `Boat` (two cancellations) and `Wind`
(leading carrier cost); `Q` is the reference wave, `H` the oscillating operator to
be tested on the answer's jet, `coeff` the linear form in the forcing. The source test
field `w` has low energy in two senses (zeroth order and wave) after smoothing. See
`Input` and `Output` and `Diffraction`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open EAlg

abbrev Bundle := Ten ℝ × Ten ℝ

/-- Quarter-shift pair after rephasing by θ. -/
def turn (v : Bundle) (θ : ℝ) : Bundle :=
  (wavelet v θ, wavelet v (θ + Real.pi/2))

/-- The actual field. -/
def field (v : X → Bundle) (x : X) := (v x).1

abbrev Flux := Fin 3 → Fin 3 → X → Ten ℝ

def spin (d : Flux) (y : X) := ∑ i, ∑ j, rot i j (d i j) y

/-- Data of the traveling field problem. One scaled theater on one side,
one packet, a profile pattern including its mean, and the coordinate
geometry near foci. The interaction operator, forcing coefficient and
slow field need not be canonical; see `Ticket` and `Goods`. -/
structure Mission where
  th : Theater
  b : Bool
  i : Hy UnitID
  P : Hy Pattern
  map : Hy (UnitID → Radar)
  s : Hy ℝ
  rim : Hy ℝ
  t0 : Hy ℝ
  H : Hy (X → LC SymIx ℝ)
  coeff : Hy (X → Ten ℝ)
  w : Hy (X → Ten ℝ)

namespace Mission

variable (m : Mission)

abbrev l := m.th.toLoc
abbrev site : Hy Site := m.l.site
abbrev way : Hy Way := m.site.way
abbrev k := m.l.scale
abbrev R : Hy (X → ℝ) := m.site.radius m.b
abbrev radar : Hy Radar := m.map m.i
abbrev χ : Hy (X → X) := m.radar.χ m.way m.i
abbrev κ : Hy (X → X) := m.radar.κ m.way m.i
abbrev rr : Hy (X → ℝ) := Focus.rr m.k.K
def seam : Hy ℝ := m.k.a^2 / m.s

section
variable [UIdx]

/-- Age bound for active part of packet. -/
def cut : ℝ := 2 * m.site.H m.i

def Along (size age : ℝ) (x : X) : Prop :=
  ∃ p, m.way.On m.b m.i p x ∧ m.way.size m.i p < size ∧ m.i.age (x 0) < m.cut + age

abbrev Lane := m.Along 9 1

/-- Exterior piece (overlaps with box). -/
def OpenWater (x : X) : Prop := m.Lane x ∧ ¬ThinBox m.site m.b x

/-- Focal box, condition in radar coordinates. -/
def Box (y : X) : Prop := m.b = m.i.origin ∧ ‖y‖ ≤ Way.L / 12

def Rim (x : X) : Prop := rad (sp x) ≤ m.rim

/-- Allowed output support: rim and time; narrower lane or tiny box. -/
def Nook (x : X) : Prop :=
  m.Rim x ∧ m.t0 - 0.1 ≤ x 0 ∧
    (m.Along 5 0.1 x ∨ ∃ y, m.Box y ∧ ‖y‖ ≤ Way.L / 500 ∧ x = m.χ y)

open scoped Classical in
/-- Forcing pulse picked up along this packet's rays only. The cutoff
at the lane boundary may look abrupt; under our hypotheses nonzero forcing
lands in a much narrower lane. -/
def forcing (x : X) : Ten ℝ :=
  if m.Lane x then
    (m.k.a * m.k.K * (m.coeff x ⬝ᵥ m.w x)) • pulse m.k m.P.Φ m.P.A x
  else 0

end

/-- L² estimates for measure R⁻³ dx. -/
abbrev Ring (P : Hy X → Hy ℝ → Prop) : Prop :=
  Major volume (fun (x : Hy X) (M : Hy ℝ) => P x (M * m.R x * √(m.R x)))

abbrev Q : Hy (X → LC SymIx ℝ) := reference m.site m.b m.P

structure Sea (x : Hy X) : Prop where
  boat : Ev (rad (sp x) ≤ 0.137) → Boat m.k 1 m.Q m.H m.P.Φ m.P.A x
  wind : Ev (rad (sp x) ≤ 0.137) → Wind m.k 1 m.P.Φ m.P.A x
  cost : ‖m.H x‖ ≲[m.k.sub] 1
  coeff : SmoothJetAt m.k.sub 1 m.coeff x

structure Glow (y : Hy X) : Prop where
  boat : Boat m.k (m.rr y) m.Q m.H m.P.Φ m.P.A (m.χ y)
  wind : Wind m.k (m.rr y) m.P.Φ m.P.A (m.χ y)
  coeff : Magnify m.k.sub 1 (m.rr y) y 1 (m.coeff ∘ m.χ)

structure Current (y : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ 1 (m.H ∘ m.χ) y)
  turn (i j : Fin 3) : ‖rot i j (m.H ∘ m.χ) y‖ ≲[m.k.sub] 1 / (m.s^2 * m.rr y)

structure Bay (y : Hy X) : Prop where
  cost : ‖m.H (m.χ y)‖ ≲[m.k.sub] 1 / m.rr y
  current : Ev (radius y ≤ m.seam) → m.Current y
  glow : Ev (Real.log m.k.K ^ 4 ≤ m.k.K * radius y ∧ m.Lane (m.χ y)) → m.Glow y

structure Ticket : Prop where
  online : m.th.Online
  canon : Pattern.Canon m.l m.b m.P
  all : Radar.All m.l m.b m.P m.map
  has : Ev (m.site.has m.i)
  time : Cyl.shift m.i.slot ≲[m.k.sub] 1
  price : Fine m.k m.s
  rim : Ev (m.rim ∈ Set.Icc 0.12 0.13)
  sea (x : Hy X) : Ev (m.OpenWater x) → m.Sea x
  bay (y : Hy X) : Ev (m.Box y) → m.Bay y

structure Goods : Prop where
  smooth : Ev (ContDiff ℝ ∞ m.w)
  compact : Ev (HasCompactSupport m.w)
  supp : Ev (∀ x ∈ tsupport m.w, m.Rim x ∧ m.t0 ≤ x 0 ∧ h m.k * m.s ≤ m.R x)
  level : m.Ring fun x => Level m.k m.s (m.R x) (m.P.g x) x m.w
  crude : ∃ A : Hy ℝ, A ≲[m.k.poly] 1 ∧ ∀ x : Hy X, Magnify m.k.sub (h m.k) (h m.k) x A m.w

structure Input : Prop extends m.Ticket, m.Goods

variable (v : Hy (X → Bundle))

/-- Crude bounds after demodulation by either the traveling phase or
radar time. This suffices for applications of frequency gap arguments. -/
structure Lift (A : Hy ℝ) : Prop where
  poly : A ≲[m.k.poly] 1
  sea (x : Hy X) : Ev (m.OpenWater x) →
    Magnify m.k.sub (h m.k) (h m.k) x A
      (fun y => turn (v y) (-(m.k.K * m.P.Φ y)))
  bay (y : Hy X) : Ev (m.Box y) →
    Magnify m.k.sub (h m.k) (m.k.K^2)⁻¹ y A
      (fun z => turn (v (m.χ z)) (-(m.k.K * z 0)))

/-- Interaction bound near a focus, modulo angular divergence. -/
structure Torque (d : Hy Flux) (y : Hy X) (M : Hy ℝ) : Prop where
  flux (i j : Fin 3) : ‖d i j y‖ ≲[m.k.sub] M*m.s
  spin :
    ‖(m.k.K*m.rr y) • interaction m.k (m.rr y) m.H (field v) (m.χ y) - spin d y‖
      ≲[m.k.sub] M*m.s

def Sheltered [UIdx] (x : X) : Prop :=
  ∃ y, m.Box y ∧ radius y < m.seam / 4 ∧ x = m.χ y

/-- Deliverables with source F (ultimately, `forcing`). -/
structure Targets (F : Hy (X → Ten ℝ)) (d : Hy Flux) (x : Hy X) (M : Hy ℝ) : Prop where
  gain : Gain m.k m.s (m.R x) m.Q (F x) (field v) x M
  outer : Ev (¬m.Sheltered x) →
    ‖interaction m.k (m.R x) m.H (field v) x‖ ≲[m.k.sub] M*(m.k.a^2*m.s)
  torque (y : Hy X) : Ev (m.Box y ∧ radius y ≤ m.seam / 2 ∧ x = m.χ y) →
    m.Torque v d y M

structure Result (F : Hy (X → Ten ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ v)
  compact : Ev (HasCompactSupport v)
  supp : Ev (∀ x ∈ tsupport v, m.Nook x)
  lift : ∃ A : Hy ℝ, m.Lift v A
  targets : ∃ d : Hy Flux, (∀ i j : Fin 3, ∀ y : Hy X,
    Ev (m.Box y ∧ radius y ≤ m.seam / 2) → Ev (ContDiffAt ℝ 1 (d i j) y)) ∧
      m.Ring (m.Targets v F d)

abbrev Output : Prop := m.Result v m.forcing

end Mission

/-- Correct a low field for the forcing due to this packet.
The error estimates cover diffraction through the focal axis too;
we do not claim to solve the exact wave equation. -/
class Diffraction : Prop where
  solve (m : Mission) : m.Input → ∃ v : Hy (X → Bundle), m.Output v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel
