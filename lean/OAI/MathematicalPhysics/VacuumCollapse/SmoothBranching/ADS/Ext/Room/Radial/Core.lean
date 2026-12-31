module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# Radial correction in a short chamber

This file exposes a local PDE tool for improving a small Einstein residual by a power in a
short chamber, using flux recovery from its divergence and a tensor-valued double primitive.
Nothing about the WKB expansion itself is required here.

Compare the radial integrations in ADS, e.g. Subsection “Entry accuracies and the quiet
annulus” and the radial sweep lemma in `rattach`. Here the calculation is done directly with
whole fields in the zoom, not termwise in an expansion. We use the slightly different normal
symbol inverse corresponding to a harmonic-type gauge. The method handles variable
transverse derivative rates, notably rates increasing like an integrably singular negative
power of a distance in the annular problem.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc EE.Spot
open scoped Matrix

section
variable [Zoom]

abbrev Point := Fin 4 → K
abbrev Mat := Matrix (Fin 4) (Fin 4) K

/--
Short-chamber geometry.
`n`: vector defining the integration direction `N`. `c`: conormal, normalised on `n`.
`len`: price of chamber thickness. `fee`: positive price unit, used also for mild losses.
`rate`: price loss for a tangential derivative. `base`: baseline rate for low derivatives.
`boxes`: domains for Hol tests (inside `zone`). `width`: uniform disc width in them.
-/
structure Strip where
  zone : Set Point
  inlet : Set Point
  n : Point → Point
  c : Point → Point
  len : ℝ
  fee : ℝ
  rate : Point → ℝ
  base : ℝ
  boxes : Set (Set Point)
  width : ℝ

namespace Strip

variable (s : Strip)

def Pays {A : Type} [Prices A] (p : ℝ) (f : Point → A) : Prop :=
  ∀ x ∈ s.zone, Price p (f x)

def AtInlet {A : Type} [Prices A] (p : ℝ) (f : Point → A) : Prop :=
  ∀ x ∈ s.inlet, Price p (f x)

/-- Short-chamber regularity. -/
structure Reg {A R : Type} [Prices A] [Arcs A] [Reps A R] (f : Point → A) : Prop where
  hol : ∀ U ∈ s.boxes, Hol f U
  lifts : LiftsOn f s.zone
  pays : ∃ p, s.Pays p f

def N {A : Type} [Sub A] [SMul K A] [Prices A] (f : Point → A) (x : Point) : A :=
  difZ f x (s.n x)

def tangent (x v : Point) := v - (s.c x ⬝ᵥ v) • s.n x

structure Short : Prop where
  fee : 0 < s.fee
  base : 0 ≤ s.base
  len : s.base + 100000 * s.fee ≤ s.len
  inlet : s.inlet ⊆ s.zone
  boxes : ∀ U ∈ s.boxes, U ⊆ s.zone
  stable : ∀ U ∈ s.boxes, ∀ x ∈ U, disc s.width x ⊆ U
  n : s.Reg s.n
  c : s.Reg s.c
  normed : ∀ x ∈ s.zone, s.c x ⬝ᵥ s.n x = 1
  pay_n : s.Pays (-s.fee) s.n
  pay_c : s.Pays (-s.fee) s.c
  pay_dn : s.Pays (-s.base) (dv s.n)
  pay_Nc : s.Pays (-s.base) (s.N s.c)
  /-- Test arcs in the tangential directions force derivative bounds at rate `s.rate`.
  This also implies the boxes cover. -/
  test : ∀ x ∈ s.zone, ∀ i : Fin 4,
    ∃ U ∈ s.boxes, ∃ (a : K → Point) (r : K),
      Low (s.rate x) r ∧ a 0 = x ∧ Arc a ∧ Set.MapsTo a delta U ∧
      HasDifZ a 0 1 (r • s.tangent x (Pi.single i 1))
  /-- Short paths along the integration direction. `l` is the signed speed relative to `n`.
  The last inequality lets us budget one transverse derivative against the integration
  element with a large gain. -/
  path : ∀ x ∈ s.zone, ∃ (a : K → Point) (l : K → K),
    LiftsOn a (Set.Icc 0 1) ∧ LiftsOn l (Set.Icc 0 1) ∧
    a 0 ∈ s.inlet ∧ a 1 = x ∧ Set.MapsTo a (Set.Icc 0 1) s.zone ∧
    (∀ t ∈ Set.Ioo 0 1, HasDifZ a t 1 (l t • s.n (a t))) ∧
    ∀ t ∈ Set.Icc 0 1,
      Price (max s.len (s.rate (a t) + 100000 * s.fee)) (l t)

/-- Squared length of a covector. -/
def sq (g : Mat) (c : Point) := c ⬝ᵥ (g⁻¹ *ᵥ c)

/-- Flux components (`F` symmetric). -/
def flux (F : Point → Mat) (x : Point) : Point := F x *ᵥ s.c x

def SymmOn (k : Point → Mat) : Prop :=
  ∀ x ∈ s.zone, (k x).IsSymm

/-- Hypotheses on the background metric. -/
structure Sound (g : Point → Mat) : Prop where
  nice : ∀ x ∈ s.zone, Cal.niceM g x
  symm : s.SymmOn g
  det : ∀ x ∈ s.zone, Low s.fee (g x).det
  normal : ∀ x ∈ s.zone, Low s.fee (sq (g x) (s.c x))
  pay : s.Pays (-s.fee) g
  pay_d : s.Pays (-s.base) (dm g)
  pay_dd : s.Pays (-(2 * s.base)) (ddm g)

/-- Desired second derivative `N (N k)` for a change `F` to the density
(with small flux) and change `b` to the normal derivative of the DeTurck covector. -/
def impulse (g F : Point → Mat) (b : Point → Point) (x : Point) : Mat :=
  (sq (g x) (s.c x))⁻¹ •
    ((-(vol g x)⁻¹) • EE.rev (g x) (g x)⁻¹ (EE.raise (g x) (F x)) +
     EE.sym (s.c x) (b x))

structure Target (p : ℝ) (F : Point → Mat) (b : Point → Point) : Prop where
  symm : s.SymmOn F
  pay : s.Pays p F
  pay_b : s.Pays p b
  /-- Follows from small divergence in the chamber and small inlet flux. -/
  flux : s.Pays (p + 10000 * s.fee) (s.flux F)

/--
The inlet hypotheses hold e.g. when `k` is zero on a neighborhood of the inlet.
We ask the enhanced Hessian bound only with one tangential slot, to allow nonzero
impulse right at the inlet in a Cauchy problem.
-/
structure Primitive (p : ℝ) (h k : Point → Mat) : Prop where
  symm : s.SymmOn k
  reg : s.Reg k
  residual : s.Pays (p + 10000 * s.fee) (s.N (s.N k) - h)
  inlet : s.AtInlet (p + 2 * s.len) k
  inlet_d : s.AtInlet (p + s.len) (dm k)
  inlet_mixed : ∀ i j,
    s.AtInlet (p + 10000 * s.fee) (fun x =>
      ∑ l, (s.tangent x (Pi.single i 1)) l • ddm k x l j)

structure Band (p : ℝ) (k : Point → Mat) : Prop where
  pay : s.Pays (p + 2 * s.len) k
  pay_d : s.Pays (p + s.len) (dm k)
  pay_dd : s.Pays p (ddm k)

structure Success (Λ : K) (p : ℝ) (g F k : Point → Mat) : Prop where
  band : s.Band (p - 1000 * s.fee) k
  sound : s.Sound (g + k)
  accuracy :
    s.Pays (p + s.fee)
      (density Λ (vol (g + k)) (g + k) - density Λ (vol g) g - F)

end Strip

end

/-- Flux and one-step radial correction. -/
class Theory : Prop where
  /-- Flux improves from the divergence identity. -/
  flux_improves [Zoom] {s : Strip} (hs : s.Short)
      {g F : Point → Mat} (hg : s.Sound g) (sy : s.SymmOn F) (hf : s.Reg F)
      {p : ℝ} (h : s.Pays p F)
      (hd : s.Pays (p - s.base) (divDen g F))
      (he : s.AtInlet (p + 10000 * s.fee) (s.flux F)) :
      s.Pays (p + 10000 * s.fee) (s.flux F)
  /-- Correcting the density to leading order.

  Take a regular double primitive of the impulse. Then adding it to the metric
  changes the bare Einstein density by the specified amount up to improved error. -/
  succeeds [Zoom] {s : Strip} (hs : s.Short) {Λ : K} (hΛ : Price (-s.fee) Λ)
      {g F k : Point → Mat} {b : Point → Point}
      {p : ℝ} (hp : 1000 * s.fee ≤ p)
      (hg : s.Sound g) (ht : s.Target p F b)
      (hk : s.Primitive p (s.impulse g F b) k) :
      s.Success Λ p g F k

export Theory (flux_improves succeeds)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial
