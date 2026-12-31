module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Band
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Fog
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spooling two-band pressures

Part of the **interface** to the pressure and calibration results.
A spool is a stage (rescaled units) for running pressure optimizations.
A patrol kicks at this stage by band-dependent gates.

* `Fine`: states under a width bound (including axis slope bounds)
* `fee`: stage height
* `fog`: window (aperture) pseudometric
* `ticket`: contact displacement charge at all matches of a belt
* `Shot`: pressure stationary enough to trigger transfer
* `Solid`: a shot staying a shot after passive padding
* `Rules`: spool fulfills required laws, including existence of solid solutions

We keep `Fine` and `Shot` predicates (and fees, fogs etc.) abstract for users here;
the implementation contains their detailed definitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {A : Lab finiteKit}

def signGate (g : Gate A A) : Bool → Gate A A
  | false => g
  | true => g.symm

/-- `(g h)⁻¹ (h g)` in left-action convention. -/
def commGate (g h : Gate A A) : Gate A A :=
  (g.trans h).trans (h.trans g).symm

structure Patrol (B : Surface G) (A : Lab finiteKit) where
  I : Type
  p : FinLaw I
  band : I → Band B
  gate (i : I) : (band i).Cell → Gate A A

def Patrol.pad (k : Patrol B A) (A' : Lab finiteKit) : Patrol B (A.prod A') where
  I := k.I
  p := k.p
  band := k.band
  gate i c := (k.gate i c).prod (.refl A')

structure Spool (B : Surface G) where
  Y : Geo finiteKit
  Fine {A : Lab finiteKit} : State Y A → ℝ → Prop
  fee {A : Lab finiteKit} : State Y A → ℝ
  fog : Bool → B.D → Cal.Fog Y
  ticket (s : Scale) {b a : Band B} (w : Belt b a) {A : Lab finiteKit} (x : State Y A)
    (h : Sky G → Gate A A) : ℝ
  Shot (s : Scale) {A : Lab finiteKit} (k : Patrol B A) (δ : ℝ) (z x : State Y A) : Prop

namespace Spool

variable (P : Spool B)

def window (b : Band B) (c : b.Cell) : Cal.Fog P.Y := P.fog b.i (b.d c)

def shake (b : Band B) (x : State P.Y A) (g : b.Cell → Gate A A) : ℝ :=
  √(b.p.expect fun c => (P.window b c).gap x (push (g c) x) ^ 2)

def link (k : Patrol B A) (x z : State P.Y A) : ℝ :=
  k.p.expect fun i => (k.band i).p.expect fun c => (P.window (k.band i) c).gap x z ^ 2

def toll (k : Patrol B A) (x y : State P.Y A) : ℝ :=
  k.p.expect fun i => (k.band i).p.expect fun c =>
    (P.window (k.band i) c).gap x (push (k.gate i c) y) ^ 2

def cost (s : Scale) (k : Patrol B A) (δ : ℝ) (z x : State P.Y A) : ℝ :=
  s 10 * P.fee x + δ/2 * P.link k x z + (1-δ)/4 * P.toll k x x

structure Solid (s : Scale) (k : Patrol B A) (δ : ℝ) (z x : State P.Y A) : Prop where
  shot : P.Shot s k δ z x
  pad {A'} {y : State P.Y A'} (hy : P.Fine y (s 1)) (ey : P.fee y ≤ s (-2000)) :
    P.Shot s (k.pad A') δ (z ⊗ₑ y) (x ⊗ₑ y)

def Symmetric (k : Patrol B A) (z x : State P.Y A) : Prop :=
  ∀ h : Gate A A, push h z = z →
    (∀ y y', P.toll k (push h y) (push h y') + P.toll k (push h y') (push h y)
      = P.toll k y y' + P.toll k y' y) →
    push h x = x

/-- Charge per pair of bands, commutator order `(g h)⁻¹ (h g)`. -/
def commTicket (s : Scale) {b a : Band B} (w : Belt b a) (x : State P.Y A)
    (g : b.Cell → Gate A A) (h : a.Cell → Gate A A) (sign : Bool) : ℝ :=
  P.ticket s w x fun k =>
    commGate (signGate (g (w.l k)) sign) (h (w.r k))

/-- First moment for a pair of bands, generic version. -/
def commWindow (b : Band B) (x : State P.Y A)
    (g : b.Cell → Gate A A) (h : Gate A A) (sign : Bool) : ℝ :=
  b.p.expect fun c =>
    (P.window b c).gap x (push (commGate (signGate (g c) sign) h) x)

/-- Ticket rules at a fixed belt and state. Fields are only charged on live matches. -/
structure Rates (s : Scale) {b a : Band B} (w : Belt b a) (x : State P.Y A) : Prop where
  nonneg (g) : 0 ≤ P.ticket s w x g
  symm (g) : P.ticket s w x (fun k => (g k).symm) = P.ticket s w x g
  trans (g h) :
    P.ticket s w x (fun k => (g k).trans (h k)) ≤ P.ticket s w x g + P.ticket s w x h
  live {g h} : (∀ k, w.Live k → g k = h k) → P.ticket s w x g = P.ticket s w x h
  generic {g M} : 0 ≤ M → (∀ k, w.Live k → dist x (push (g k) x) ≤ M) →
    P.ticket s w x g ≤ M + s (-100)
  left (g) : P.ticket s w x (g ∘ w.l) ≤ P.shake b x g + s (-100)
  right (g) : P.ticket s w x (g ∘ w.r) ≤ P.shake a x g + s (-100)
  third {o c C} (h : w.Third o c C) (g) :
    P.ticket s w x (g ∘ c) ≤ C * P.shake o x g + s (-100)
  reverse (h : w.Reverse s) (g) : P.shake b x g ≤ P.ticket s w x (g ∘ w.l) + s (-100)

structure Basics : Prop where
  zero (A : Lab finiteKit) : P.Fine (0 : State P.Y A) 0
  widen {A : Lab finiteKit} {x : State P.Y A} {u v} : P.Fine x u → u ≤ v → P.Fine x v
  norm {A : Lab finiteKit} {x : State P.Y A} {u} : P.Fine x u → dist x 0 ≤ u
  nonneg {A : Lab finiteKit} {x : State P.Y A} {u} : P.Fine x u → 0 ≤ P.fee x
  perm {A A' : Lab finiteKit} (h : Gate A A') {x u} : P.Fine x u → P.Fine (push h x) u
  tens {A A' : Lab finiteKit} {x : State P.Y A} {y : State P.Y A'} {u v} :
    P.Fine x u → P.Fine y v → P.Fine (x ⊗ₑ y) (u+v)
  fee_zero (A : Lab finiteKit) : P.fee (0 : State P.Y A) = 0
  fee_perm {A A' : Lab finiteKit} (h : Gate A A') (x) : P.fee (push h x) = P.fee x
  fee_tens {A A' : Lab finiteKit} {x : State P.Y A} {y : State P.Y A'} {u v} :
    P.Fine x u → P.Fine y v → P.fee (x ⊗ₑ y) = P.fee x + P.fee y

structure LawsAt (s : Scale) (k : Patrol B A) (δ : ℝ) (z x : State P.Y A) : Prop where
  fine : P.Fine x (2 * s 1)
  gap {y u} (hy : P.Fine y u) :
    δ / 4 * dist x y ^ 2 ≤ P.cost s k δ z y - P.cost s k δ z x + s (-100)
  generic (h) {M}
      (hc : ∀ σ, (k.p.expect fun i => P.commWindow (k.band i) x (k.gate i) h σ) ≤ M) :
    dist x (push h x) ≤ dist z (push h z) + M / δ + s (-1)
  crossed {a : Band B} (hot : a.Hot s true)
      (w : (i : k.I) → Belt (k.band i) a) (hw : ∀ i, (w i).Valid s) (hi : ∀ i, (w i).low = false)
      (h : a.Cell → Gate A A) {M}
      (hc : ∀ σ, (k.p.expect fun i => P.commTicket s (w i) x (k.gate i) h σ) ≤ M) :
    P.shake a x h ≤ P.shake a z h + M / δ + s (-1)

structure Rules : Prop extends P.Basics where
  rates {s b a} {w : Belt b a} (hw : w.Valid s)
      {A : Lab finiteKit} {x : State P.Y A} (hx : P.Fine x (2 * s 1)) :
    P.Rates s w x
  atShot {s} {A : Lab finiteKit} {k : Patrol B A} {δ z x} (h : P.Shot s k δ z x) : P.LawsAt s k δ z x
  solve (s : Scale) {A : Lab finiteKit} (k : Patrol B A) (hot : ∀ i, (k.band i).Hot s false)
      {δ u} (hδ : s (-1) ≤ δ) (hδ' : δ ≤ 1) (hu : 0 < u) (hu' : u ≤ s 1)
      {z} (hz : P.Fine z u) (ez : P.fee z ≤ s (-2000)) :
    ∃ x, P.Solid s k δ z x ∧ P.Fine x u ∧ P.Symmetric k z x

end Spool
end OAI.NumberTheory.Langlands.BlochKato.Pump
