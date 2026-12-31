module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Squeeze

/-!
# The transverse system for one chamber: basic vocabulary

Reflecting proof, ADS §hmem. Oscillators are in each species' **own** units.
In these units a crossing couples the oscillators through equal quadrature angles,
even though the scale of the quadrature measurements is different.
The logarithmic potential for this interaction is from `Mem.Menu`.

* `pinLead`: leading symbols of four observables dual to geometrical motions.
* `LinkedPair`: engagement of a pair of opposite rulings,
  including assertions needed in the stability test.
* `Hart.Species`: species within one membrane (some may be absent).
* `Hart.Kit`, `Hart.Selection`: the choices concerning distant membranes.
* `Hart.Pairing`: data (at the leading problem) for **one chamber**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

abbrev Orbital := Y → KC

/-- Position operator. -/
def yOp (i : Fin 2) (u : Orbital) : Orbital :=
  fun y => y i • u y

/-- Momentum operator. -/
def pOp (i : Fin 2) (u : Orbital) : Orbital :=
  fun y => -KC.I * difZ u y (Pi.single i 1)

/-- Leading pin symbols in natural oscillator units.
`R` is absolute radius, `σ` ruling sign, `d=√(R*f)`, `ψ` longitude.
Tilt pins (`2,3`) correspond to rotations about body axes 0 and 1. -/
def pinLead (R σ d ψ : K) (j : Fin 4) (u : Orbital) : Orbital :=
  d⁻¹ • arr4
    (-R • yOp 0 u)
    (-pOp 0 u)
    (K.sin ψ • yOp 1 u + (σ * K.cos ψ) • pOp 1 u)
    (-K.cos ψ • yOp 1 u + (σ * K.sin ψ) • pOp 1 u) j

/-- Quadratic-limit oscillator ground state in the narrow species. -/
def squeezed : Orbital := fun y =>
  (K.sqrt (K.real squeeze / K.pi) *
   K.exp (-(K.real squeeze) * pairZ y y / 2)) • (1 : KC)

/-- Width-ratio-shrinkage scale to a small positive power. -/
def slipRoot : K := K.exp (K.log slip / 8)

/-! ## Binding pair -/

/-- Trap in the potential of a longitude-independent species. -/
def avgTrap (s t : K) (w v u : Orbital) : Orbital :=
  fun y => ∫ᶻ x, (1-K.cos x) • logTrap s t (x/2) w v u y ∂circleZ

namespace LinkedPair
def L (s t k : K) (a b c d : Orbital) : KC :=
  ∫ᶻ x, (1 - K.cos x) • (KC.phase (k*x) * kip2 c (logTrap s t (x/2) b d a)) ∂circleZ

def cost (s t : K) (u v : Orbital) : K := (L s t 0 u v u v).re

/-- Pair cost Hessian at one longitude frequency:
quadratic coefficient in unit-sphere coordinates, with both opposite waves.
(The two waves are counted separately even at zero.)
Here `u` is narrow and `v` broad, perturbations `a e^{ikψ} + a'e^{-ikψ}`
and similarly on the broad side. -/
def excitation (r : K) (u v : Orbital) (k : K) (a a' b b' : Orbital) : K :=
  cost r 1 a v + cost r 1 a' v + cost r 1 u b + cost r 1 u b' -
    cost r 1 u v * (knorm2 a ^ 2 + knorm2 a' ^ 2 + knorm2 b ^ 2 + knorm2 b' ^ 2) +
    2 * (L r 1 k a v u b + L r 1 k a b' u v + L r 1 k u v a' b + L r 1 k u b' a' v).re

def curvature (s t : K) (u v : Orbital) : K :=
  let P := fun f => -f * cost (s / K.sqrt f) t u v
  difZ (fun f => difZ P f 1) 1 1

def Tgt (u a : Orbital) : Prop := PhaseBand 0 0 a ∧ kip2 u a = 0

def moment (h a a' : Orbital) : KC := kip2 h a + kip2 a' h
def Centered (u : Orbital) (k : K) (a a' : Orbital) : Prop :=
  ∀ j : Fin 2,
    let y := moment (yOp j u) a a'
    let p := moment (pOp j u) a a'
    (k = 0 → y = 0 ∧ p = 0) ∧ (|k| = 1 → y - k • (KC.I * p) = 0)

structure Half (s t : K) (u v : Orbital) : Prop where
  smooth : SchwartzCap Ultra.Budget.base 1 u
  radial {x y} : pairZ x x = pairZ y y → u x = u y
  real (x) : (u x).im = 0
  norm : kip2 u u = 1
  station : avgTrap s t v v u = cost s t u v • u
  pos : 0 < curvature s t u v
  bend : curvature s t u v ≐ₖ[haze] 1

end LinkedPair

open LinkedPair in
/-- Properties of the binding pair (`u` narrow, ruling `+`; `v` broad). -/
structure LinkedPair (r : K) (u v : Orbital) : Prop where
  narrow : Half r 1 u v
  broad : Half 1 r v u
  approx : SchwartzCap Ultra.Budget.base slipRoot (u - squeezed)
  gap {k a a' b b'} :
    IntK k → Tgt u a → Tgt u a' → Tgt v b → Tgt v b' → Centered u k a a' →
      0 ≤ excitation r u v k a a' b b' ∧
      knorm2 a ^ 2 + knorm2 a' ^ 2 + knorm2 b ^ 2 + knorm2 b' ^ 2
        ≲ₖ[haze] excitation r u v k a a' b b'

namespace Hart

/-! ## Species and choices -/

/-- The four auxiliary outer species in a distant membrane.
First flag `true` on broad ruling (negative radius sign).
Second `true` for the Cartesian state. -/
abbrev Outer := Bool × Bool

/-- Species in one chamber. `sat` denotes the satellite. -/
inductive Species where
  | narrow
  | broad
  | outer (o : Outer)
  | sat
deriving DecidableEq, Fintype, Inhabited

namespace Species

def side : Species → Bool
  | narrow => false
  | broad => true
  | outer o => o.1
  | sat => false

def cart : Species → Bool
  | outer o => o.2
  | _ => false

def main (b : Bool) : Species := if b then broad else narrow

/-- Ruling sign -/
def σ (i : Species) : K := if i.side then -1 else 1

/-- Vertical parity -/
def parity (i : Species) : K := if i.cart then -1 else 1

end Species

def mu : K := (K.sqrt halo)⁻¹

/-- Width and weight choices (for distant membranes). -/
structure Kit where
  α : Outer → K
  b : Outer → K

def tunedOuter : Outer := (false, false)

namespace Kit

variable (k : Kit)

def weight (z : K) (o : Outer) : K :=
  k.b o + if o = tunedOuter then z else 0

def mainFrac (z : K) (side : Bool) : K :=
  1 - mu * (k.weight z (side, false) + k.weight z (side, true))

/-- Fraction on a ruling. Each side sums to one.
`z` is a small tuning coordinate. Passive satellite doesn't count. -/
def frac (z : K) : Species → K
  | .narrow => k.mainFrac z false
  | .broad => k.mainFrac z true
  | .outer o => mu * k.weight z o
  | .sat => 0

def aim (ts : K) : Species → K
  | .narrow => slip
  | .broad => 1
  | .outer o => halo * k.α o
  | .sat => ts

/-- Target frequencies for positive widths. -/
def freq (ts : K) (i : Species) : K :=
  ((k.aim ts i) ^ 2)⁻¹

structure Plain : Prop where
  scale_pos (o) : 0 < k.α o
  scale (o) : k.α o ≐ₖ 1
  weight_pos (o) : 0 < k.b o
  weight (o) : k.b o ≐ₖ 1

end Kit

/-! ## Chamber data -/

/-- Species in the potential -/
def active (primary : Bool) : Finset Species :=
  if primary then {.narrow, .broad} else Finset.univ.erase .sat

/-- Species for which we can solve a stationary equation.
Thus in the distant case we have a passive satellite in this problem
regardless of whether one will finally use it. -/
def present (primary : Bool) : Finset Species :=
  if primary then active primary else Finset.univ

/-- Data for normalized states. `R` is absolute ruling radius; `m` is the
contribution to longitudinal mass, as a fraction of the total mass on its ruling.
Thus each helicity contributes `m/2`. Only active species contribute. -/
structure Pairing where
  R : K
  m : Species → K → K
  f : Species → K → K

def Pairing.doublet (R F G : K) : Pairing where
  R := R
  m i _ := if i ∈ active true then 1 else 0
  f i _ := if i = .narrow then F else if i = .broad then G else 0

/-- Unmodulated problem in the distant membranes. -/
def Kit.uniform (k : Kit) (f : Species → K) (z : K) : Pairing where
  R := 1
  m i _ := k.frac z i
  f i _ := f i

abbrev States := Species → Pattern KC

namespace Pairing

variable (p : Pairing)

def D (i : Species) (ψ : K) : K := K.sqrt (p.R * p.f i ψ)

def width (i : Species) (ψ : K) : K := p.R / p.D i ψ

/-- Leading pins at the narrow species. -/
def pin (ψ : K) : Fin 4 → Orbital → Orbital :=
  pinLead p.R 1 (p.D .narrow ψ) ψ

/-- Trap with one source species; target width `s` and longitude `ψ`. -/
def fromOne (j : Species) (w v : Pattern KC) (s ψ : K) (a : Orbital) : Orbital :=
  fun y => ∫ᶻ t, ((1-K.cos t) * p.m j (ψ-t)) •
    logTrap s (p.width j (ψ-t)) (-j.σ * t/2) (w (ψ-t)) (v (ψ-t)) a y ∂circleZ

/-- Polarized trap received on ruling `b`. Ket `w`, bra `v`. -/
def potential (primary : Bool) (w v : States) (b : Bool) (s ψ : K) (a : Orbital) : Orbital :=
  ∑ j ∈ (active primary).filter (·.side ≠ b), p.fromOne j (w j) (v j) s ψ a

/-- Trap at a carrier. -/
def op (primary : Bool) (u : States) (i : Species) (ψ : K) : Orbital → Orbital :=
  p.potential primary u u i.side (p.width i ψ) ψ

def cost (primary : Bool) (u : States) (i : Species) (ψ : K) : K :=
  (kip2 (u i ψ) (p.op primary u i ψ (u i ψ))).re

/-- Energy-relative transverse stationarity. -/
def Stationary (primary : Bool) (u : States) : Prop :=
  ∀ i ∈ present primary, ∀ ψ,
    kip2 (u i ψ) (u i ψ) = 1 ∧ p.op primary u i ψ (u i ψ) = p.cost primary u i ψ • u i ψ

end Pairing

end Hart

end

section
namespace Hart
open ZoomCalc

variable [Request] [Design] [Block]

/-- Widths, base weights, and tuning interval chosen for distant membranes.
The scales are separated. More importantly, the choices will give detuning for
the higher harmonics (this also limits label length). -/
class Selection where
  kit : Kit
  plain : kit.Plain
  sep {i j} : i ≠ j → kit.α i - kit.α j ≐ₖ 1
  margin : K
  room : slip ≤ margin
  small : margin ≺ₖ 1
  cap : K
  large (x : ℝ) : K.real x < cap

namespace Selection

variable [Selection]

abbrev α : Outer → K := kit.α
abbrev b : Outer → K := kit.b
abbrev freq : K → Species → K := kit.freq
abbrev frac : K → Species → K := kit.frac

abbrev limit : Limit := ⟨cap, large⟩

end Selection

end Hart
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Selection.limit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
