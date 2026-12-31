module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Charge circuit contract

ADS §“The integer relations between stations” (`demit`). We install
the requested external ports and addition gates in a network with
three features:

* Its wires and gates have conditioned charges and ratios.
* Connector columns have a well-conditioned left inverse. (We
  don't need an orthogonal projection.)
* Rotations respecting the connections act on all external ports
  by one axial translation.

Here it suffices to test tabular rotations. Compatibility is exact
even though some hypotheses (e.g. on external ratios) are only
approximations.

To standardize the presentation, each station has exactly two
blocks: a wire thus also gets a spare block in addition to its
port block. Colors `false` (wires) and `true` (gates) indicate on
which side of the cut the station belongs. Every connector goes
from a wire to a gate. Color matters; e.g. the connector flux test
can use just a single cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Port: tap one block (`0` or `1`), or both (`2`). -/
abbrev Tap (α : Type) := α × Fin 3

variable [Zoom]

def tap {α : Type} {R : Type*} [Add R] (f : α × Fin 2 → R) (t : Tap α) : R :=
  if t.2 = 0 then f (t.1, 0) else if t.2 = 1 then f (t.1, 1) else f (t.1, 0) + f (t.1, 1)

/-- Data of the charge circuit. -/
structure Circuit (V Stop : Tablet) where
  Connector : Tablet
  color : Stop → Bool
  wire : V ⊕ Connector → Stop
  dst : Connector → Tap Stop
  qty : Stop × Fin 2 → K
  dual : Connector → Stop × Fin 2 → K
  base : Stop

namespace Circuit

variable {V Stop : Tablet} (C : Circuit V Stop)

def src (i : V ⊕ C.Connector) : Tap Stop := (C.wire i, 1)

def gap (θ : Stop × Fin 2 → K) (i : C.Connector) : K :=
  tap θ (C.src (.inr i)) - tap θ (C.dst i)

/-- Small-height approximant, with a possible remainder. The
remainder is small relative to the charges themselves. -/
def Approx (p : ℝ) (u v : K) : Prop :=
  ∃ a b : K, IntK a ∧ IntK b ∧ a ≠ 0 ∧ Price (-p) a ∧ Price (-p) b ∧ Price (-p) (a * u - b * v)

/-- Requested charges are uniformly comparable to a reference `G`. -/
def Near {α : Type} (q : α → K) (G : K) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ i, G ≤ K.real M * q i ∧ q i ≤ K.real M * G

open Classical in
structure Ok (G : K) (q : V → K) (H p : ℝ) : Prop where
  lift_color : Lifts C.color
  lift_wire : Lifts C.wire
  lift_dst : Lifts C.dst
  lift_qty : Lifts C.qty
  lift_dual : Lifts (Function.uncurry C.dual)
  bip (i) : C.color (C.wire i) = false
  bip' (i) : C.color (C.dst i).1 = true
  base : C.qty (C.base, 1) = G
  charges (i) : IntK (C.qty i)
  near : Near C.qty G
  axial (i : V) : C.qty (C.wire (.inl i), 1) = q i
  ratios (s) : K.real H * C.qty (s, 1) ≤ C.qty (s, 0)
  approx (s) : Approx p (C.qty (s, 0)) (C.qty (s, 1))
  locked (i) : C.gap C.qty i = 0
  left_inv (i j) : C.gap (C.dual i) j = if i = j then 1 else 0
  rotates (θ : Stop × Fin 2 → K) : Lifts θ → (∀ i, C.gap θ i = 0) →
    ∀ i, θ (C.wire (.inl i), 1) = θ (C.base, 1) / G * q i
  price_dual (i j) : Price (-p) (C.dual i j)
  stations : Price (-p) (tabCard Stop)
  connections : Price (-p) (tabCard C.Connector)

end Circuit

open Circuit

/- The exponent p controls the output costs; a fixed fraction
of p suffices for input costs. -/

class CircuitTheory : Prop where
  make [Zoom] {V : Tablet} {G : K} {p : ℝ} (hp : 0 < p) (hpG : Low (-p) G)
      (hpos : 0 < G) (hG : IntK G) {q : V → K}
      (hNear : Near q G) (hLift : Lifts q) (hInt : ∀ i, IntK (q i))
      (a b : V → K) (ha : Lifts a) (hb : Lifts b)
      (hApprox : ∀ i, IntK (a i) ∧ IntK (b i) ∧ a i ≠ 0 ∧ Price (-(p/1000)) (a i) ∧
        Price (-(p/1000)) (b i) ∧ Price (-(p/1000)) (a i * q i - b i * G))
      (hCard : Price (-(p/1000)) (tabCard V)) (H : ℝ) :
    ∃ Stop : Tablet, ∃ C : Circuit V Stop, C.Ok G q H p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
