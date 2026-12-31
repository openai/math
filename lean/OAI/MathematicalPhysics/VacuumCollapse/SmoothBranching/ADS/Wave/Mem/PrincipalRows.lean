module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPriceRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

/-!
# Leading equations in a membrane

Reflecting proof, ADS §hcell. The system `Seat.j` is the principal model
for `Seat.eqn`. We also define its linearization `Seat.jac`.

We retain interactions with carrier slots in `netRate`, with the
oscillators in normalized variables. This is useful for the frequency
variation in particular. The frequency row examines
`mass/frequency × (detuning/frequency + width correction)` modulo constants,
while the mass row examines the rate itself including detuning. The
width correction involves just a pin term and a logarithmic derivative
of the trap interaction with respect to the width of the target.

* Only carriers enter as sources at principal order.
* On the pure harmonic packets we keep linear response to this carrier
  background.
* We keep the satellite parameter to also model activation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped Matrix

/-! ## Rates -/

section
variable [Zoom]

/-- Leading matrix element with the through term. Same slots as `flatEntry`. -/
def netEntry (ℓ : K) (a b : Bowl) (u w z v : Pattern KC) : KC :=
  ∫ᶻ ψ, kip2 (z ψ) (netRate ℓ a b w v ψ (u ψ)) ∂circleZ

/-- Trap with width derivatives. -/
def bowlTrap (d : List TrapD) (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Orbital) :
    Orbital :=
  fun y => ∫ᶻ t,
    (1 - K.cos t) • logTrapβ d (a.width ψ) (b.width (ψ-t)) (a.sign * t/2)
      (w (ψ-t)) (v (ψ-t)) u y
    ∂circleZ

theorem bowlTrap_nil : bowlTrap [] = trap := rfl

open Classical in
/-- Logarithmic frequency derivative on the target side of `netRate`. -/
def dNetRate (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Orbital) :
    Orbital :=
  if a.Opp b then (2 : K)⁻¹ • bowlTrap [.s] a b w v ψ u else 0

end

/-! ## Principal expressions -/

section
variable [Request] [Design] [Block] [Loom]

/-- Carrier amplitude, before tint. -/
def Vars.bright (x : Vars) (i : Clr) (j : Fin 2) : Pattern KC :=
  fun ψ => K.sqrt (x.m i j ψ) • x.u i j ψ

/-- Occupation weight. In the active-only problem we use `lam = 0`. -/
def carWeight (lam : K) (i : Clr) : K := if i = 0 then lam else 1

def Vars.brightMass (lam : K) (x : Vars) : K :=
  ∑ i, carWeight lam i * x.energy i

namespace Menu
open Classical

variable (s : Menu)

def rimLight (ψ : K) : K := s.W (KS2.longitude ψ 0)

/-- Interaction includes the through term. -/
def gift (lam : K) (x : Vars) (a : Bowl) (ψ : K) (u : Orbital) : Orbital :=
  ∑ i ∈ Finset.univ.filter s.Active, ∑ j, carWeight lam i •
    netRate s.ell a (s.bowl x i j) (x.bright i j) (x.bright i j) ψ u

def giftD (lam : K) (x : Vars) (a : Bowl) (ψ : K) (u : Orbital) : Orbital :=
  ∑ i ∈ Finset.univ.filter s.Active, ∑ j, carWeight lam i •
    dNetRate a (s.bowl x i j) (x.bright i j) (x.bright i j) ψ u

def pinMark (x : Vars) (i : Clr) (j : Fin 2) (ψ : K) : Fin 4 → Orbital → Orbital :=
  let a := s.bowl x i j
  pinLead |a.β| a.sign (a.D ψ) ψ

def pinForce (x : Vars) (i : Clr) (j : Fin 2) (ψ : K) (u : Orbital) : Orbital :=
  ∑ k, x.geo i k • s.pinMark x i j ψ k u

variable (lam : K) (x : Vars)

/-- Bare rate, without level, rotation, pins or detuning. -/
def offer (i : Clr) (j : Fin 2) (ψ : K) : K :=
  let u := x.u i j ψ
  s.rimLight ψ + (kip2 u (s.gift lam x (s.bowl x i j) ψ u)).re

def toll (i : Clr) (j : Fin 2) (ψ : K) : K :=
  let u := x.u i j ψ
  s.offer lam x i j ψ - x.b - s.w 2 * s.β i + (kip2 u (s.pinForce x i j ψ u)).re

/-- Width correction. Pin contribution comes with a factor `−1/2`
because the pin symbols are inversely proportional to the square root of frequency. -/
def tollD (i : Clr) (j : Fin 2) (ψ : K) : K :=
  let u := x.u i j ψ
  (kip2 u (s.giftD lam x (s.bowl x i j) ψ u)).re -
    (kip2 u (s.pinForce x i j ψ u)).re / 2

def cadence (i : Clr) (j : Fin 2) (ψ : K) : K :=
  x.m i j ψ / x.f i j ψ * (x.nu i / x.f i j ψ + s.tollD lam x i j ψ)

def readLevel : K :=
  let M := x.brightMass lam
  M / 2 +
    (∑ i ∈ Finset.univ.filter s.Active, carWeight lam i * ∑ j,
      ∫ᶻ ψ, x.m i j ψ * s.offer lam x i j ψ ∂circleZ) / M

def pinnedMoment (i : Clr) (k : Fin 4) : K :=
  ∑ j, ∫ᶻ ψ,
    let u := x.u i j ψ
    x.m i j ψ * (kip2 u (s.pinMark x i j ψ k u)).re ∂circleZ

def transverseForce (i : Clr) (j : Fin 2) (ψ : K) : Orbital :=
  let u := x.u i j ψ
  across u (s.gift lam x (s.bowl x i j) ψ u + s.pinForce x i j ψ u)

def harmonicForce (w : Word) (j : Fin 2) (ψ : K) : Orbital :=
  let a := s.bowlH x w
  let u := x.harm w j ψ
  (s.rimLight ψ - x.b - s.w 2 * a.β - (w ⬝ᵥ x.nu) / a.f ψ) • u +
    s.gift lam x a ψ u

end Menu

/-! ## Equations -/

namespace Seat
open Classical
variable (s : Seat)

def jCore (lock : Bool) (lam : K) (x : Vars) : Vars where
  m i j ψ := if s.Active i then s.toll lam x i j ψ - x.nu i / x.f i j ψ else 0
  f i j ψ := if s.Active i then
    s.cadence lam x i j ψ - integralZ circleZ (s.cadence lam x i j) else 0
  u i j ψ := if s.Active i then
    across (s.base.u i j ψ) (s.transverseForce lam x i j ψ) else 0
  nu := x.energy - s.base.energy
  b := x.b - if lock then s.readLevel lam x else s.base.b
  geo i k := if s.Pin i then s.pinnedMoment x i k else 0
  harm w j := s.harmonicForce lam x w j

def j (lock : Bool) (lam : K) (z : Vars) : Vars :=
  s.jCore lock lam (s.atZ z) + s.excess z

/-- Activation column. (Unlocked system is affine in the occupation.) -/
def jdose : Vars := s.j false 1 0 - s.j false 0 0

def jac (lock : Bool) (z : Vars) : Vars :=
  difZ (s.j lock 0) 0 z

/-- Widths read from the seat itself, for specifying a solution to the linearization. -/
def wide : Venue :=
  s.venue (valZ s.ell).toReal
    (if s.Active 0 then -(valZ (s.board.f 0 0)).toReal / 2 else (valZ s.ell).toReal)
    auxTop

/-- Solution when available. Prefer a solution in the rest sector:
we can use that sector even if there are static obstructions on
longitude oscillations. -/
def resolvent (lock : Bool) (y : Vars) : Vars :=
  let Sol := fun z => s.wide.Fit z ∧ s.jac lock z = y
  epsilon fun z => Sol z ∧ ((∃ v, Sol v ∧ v.Rest) → z.Rest)

end Seat
end

/-! ## Calculus contract

We record some properties of the leading operators, including an identity
to test the frequency variation in physical coordinates. -/

open scoped ComplexConjugate

section
variable [Zoom]

/-- Longitude-indexed family of states. No longitudinal bandwidth
requirement. -/
structure Laced (p : ℝ) (w : Pattern KC) : Prop where
  periodic : PeriodicAngle w
  lifts : Lifts (Function.uncurry w)
  band (ψ : K) : PhaseBand p p (w ψ)

/-- Target or source assumptions for the rate calculus. -/
structure Bowl.Serving (a : Bowl) : Prop where
  beta : a.β ≠ 0
  pos (ψ) : 0 < a.f ψ
  lifts : Lifts a.f
  periodic : PeriodicAngle a.f

/-- A rate kernel. Arguments:
target and source geometry, source ket and bra, longitude, target ket. -/
abbrev Rate := Bowl → Bowl → Pattern KC → Pattern KC → K → Orbital → Orbital

structure RateLaw (L : Rate) : Prop where
  add_w (a b w w' v ψ u) :
    L a b (w+w') v ψ u = L a b w v ψ u + L a b w' v ψ u
  add_v (a b w v v' ψ u) :
    L a b w (v+v') ψ u = L a b w v ψ u + L a b w v' ψ u
  add_u (a b w v ψ u u') :
    L a b w v ψ (u+u') = L a b w v ψ u + L a b w v ψ u'
  smul_w (a b) (c : KC) (w v ψ u) :
    L a b (c • w) v ψ u = c • L a b w v ψ u
  smul_v (a b) (c : KC) (w v ψ u) :
    L a b w (c • v) ψ u = conj c • L a b w v ψ u
  smul_u (a b) (c : KC) (w v ψ u) :
    L a b w v ψ (c • u) = c • L a b w v ψ u
  tint (a b) (c : K → KC) (w v : Pattern KC) (ψ u) :
    (∀ x, conj (c x) * c x = 1) →
    L a b (fun x => c x • w x) (fun x => c x • v x) ψ u = L a b w v ψ u
  translate (a b : Bowl) (w v : Pattern KC) (s ψ : K) (u) :
    L { a with f := fun x => a.f (x+s) } { b with f := fun x => b.f (x+s) }
      (fun x => w (x+s)) (fun x => v (x+s)) ψ u =
      L a b w v (ψ+s) u
  adjoint {a b : Bowl} {p} {w v} {u z : Orbital} :
    a.Serving → b.Serving → Laced p w → Laced p v → SoftZ u → SoftZ z → ∀ ψ,
    kip2 z (L a b w v ψ u) = kip2 (L a b v w ψ z) u
  laced {a b : Bowl} {p q} {w v u} :
    a.Serving → b.Serving → 0 ≤ p → 0 ≤ q →
    Laced p w → Laced p v → Laced q u →
    (∀ ψ x, Price (p-q) (a.width ψ / b.width x)) →
    Laced q (fun ψ => L a b w v ψ (u ψ))
  price {a b : Bowl} {p q} {w v} {u : Orbital} :
    a.Serving → b.Serving → 0 ≤ p → 0 ≤ q →
    Laced p w → Laced p v → PhaseBand q q u →
    ∀ {α β γ}, Price α w → Price β v → Price γ u → ∀ ψ,
    (∀ x, Price (p-q) (a.width ψ / b.width x)) →
    Price (α + β + γ - 4*(p+q)) (L a b w v ψ u)

/-- Matrix element linearity and conjugation symmetry. -/
structure EntryLaw
    (E : Bowl → Bowl → Pattern KC → Pattern KC → Pattern KC → Pattern KC → KC) :
    Prop where
  add_u (a b u u' w z v) :
    E a b (u+u') w z v = E a b u w z v + E a b u' w z v
  add_w (a b u w w' z v) :
    E a b u (w+w') z v = E a b u w z v + E a b u w' z v
  add_z (a b u w z z' v) :
    E a b u w (z+z') v = E a b u w z v + E a b u w z' v
  add_v (a b u w z v v') :
    E a b u w z (v+v') = E a b u w z v + E a b u w z v'
  smul_u (a b) (c : KC) (u w z v) :
    E a b (c • u) w z v = c * E a b u w z v
  smul_w (a b) (c : KC) (u w z v) :
    E a b u (c • w) z v = c * E a b u w z v
  smul_z (a b) (c : KC) (u w z v) :
    E a b u w (c • z) v = conj c * E a b u w z v
  smul_v (a b) (c : KC) (u w z v) :
    E a b u w z (c • v) = conj c * E a b u w z v
  adjoint {a b : Bowl} {p} {u w z v} :
    a.Serving → b.Serving → Laced p u → Laced p w → Laced p z → Laced p v →
    E a b u w z v = conj (E a b z v u w)

end

class LeadingTheory : Prop where
  flatRateLaw [Zoom] (ℓ) : RateLaw (flatRate ℓ)
  netRateLaw [Zoom] (ℓ) : RateLaw (netRate ℓ)
  dNetRateLaw [Zoom] : RateLaw dNetRate
  flatEntryLaw [Zoom] (ℓ) : EntryLaw (flatEntry ℓ)
  netEntryLaw [Zoom] (ℓ) : EntryLaw (netEntry ℓ)
  netEntry_eq [Zoom] (ℓ a b u w z v) :
    netEntry ℓ a b u w z v =
      flatEntry ℓ a b u w z v -
      ∫ᶻ ψ, stdM u z ψ * thruDelay (stdM w v) ψ ∂circleZ

  /-- Frequency testing: vary the chirp frequency `g` on target only.
  Hold the physical amplitude fixed. Then the rate of change consists
  of the width term and a contribution from re-expressing this amplitude
  in normal form. -/
  test_netEntry [Request] [Design] [Block] {a b : Bowl} {p} {X w} :
    a.Serving → b.Serving → Laced p X → Laced p w →
    ∀ (ℓ) (D : K → K), Lifts D → PeriodicAngle D →
    let u := a.std X
    let df := fun ψ => D ψ / a.β
    HasDifZ (fun g : K → K =>
        let a' := { a with f := fun ψ => g ψ / a.β }
        (netEntry ℓ a' b (a'.std X) w (a'.std X) w).re)
      (fun ψ => a.β * a.f ψ) D
      ((∫ᶻ ψ, df ψ / a.f ψ * (kip2 (u ψ) (dNetRate a b w w ψ (u ψ))).re ∂circleZ) -
        2 * (netEntry ℓ a b u w
          (a.std (fun ψ => df ψ • freqTest (a.f ψ) (X ψ))) w).re)

export LeadingTheory (flatRateLaw netRateLaw dNetRateLaw flatEntryLaw netEntryLaw netEntry_eq
  test_netEntry)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
