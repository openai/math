module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Bat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel

/-!
# The exit peel for optics

After the chamber solves in the annular join (ADS `dann`),
we receive
* a homotopy from effective to axially compared optics,
* optionally still a **tax** at the end of the homotopy (elliptic multiplier),
* and extra information for controlling frequency content of the resulting
  canonical transformation, given an exact transport identity for that
  transformation.

Here are the conditions on the homotopy for the exit. In particular
it is at the **jet** level where we arrange
* axial symmetry over one part and
* matching with our spliced target over another.

These are very high price conditions (but needn't be exact). See
`Lens.compare_note` for converting to price on actual graph readings.

We also record the transport identity as a separate criterion (`Wax`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Plate Join Prize T.Glide E

variable [Zoom]

structure Candle where
  H : K → FullFn K
  G : K → FullFn K
  P : FullFn K

namespace Candle

variable [Request] [Design] [Forecast]
variable (i : G.Issue)

/-- Depth and aperture range for the peel comparison. -/
def court : Set K4 :=
  {X | X ∈ Bat.belt i (0.6e-14 * i.d.Ldiam) ∧ i.d.Admit i.ann 550 X}

open Classical in
def fee (z : Slip) (X : K4) : ℝ :=
  if Fuzzy (i.h.level X) (0.42 * i.d.Odiam) then 9.5 * z.year.P 1 else 9.5 * z.year.P 2

abbrev width := i.y.f * c 70

def Periods (L : FullFn K) : Prop :=
  ∀ a, Beat .merged i.y.time i.h.mz a → ∀ z ∈ fullBand,
    L (a.turn.pos z.1, a.turn.m.mulVec z.2) = L z

def jet (t : Candle) (u : K4) :=
  Ark.note i.y i.ann u (atPoint t.P (i.ann.pocketChart u))

variable {i}

/-- Here `k` is the metric (actual, after E, at sky and spectator zero),
and `L` the actual effective Hamiltonian for the peel to match. -/
structure Emitted (b : Bat i) (z : Slip) (k : BedFn K) (L : FullFn K) (t : Candle) : Prop where
  H_hol (x) : x ∈ strip4 → Hol (Function.uncurry t.H) (disc (width i) x)
  H_lifts : LiftsOn (Function.uncurry t.H) strip4
  H_dil (s) : Price 0 s → Dil 2 (t.H s)
  H_periods (s) : Price 0 s → Periods i (t.H s)
  H_price (s) : Price 0 s → ∀ x ∈ fullBand,
    Price (i.y.f * i.y.page.v 216) (t.H s x - quadForm (k x.1) x.2)
  G_hol (x) : x ∈ strip4 → Hol (Function.uncurry t.G) (disc (width i) x)
  G_lifts : LiftsOn (Function.uncurry t.G) strip4
  G_dil (s) : Price 0 s → Dil 1 (t.G s)
  G_periods (s) : Price 0 s → Periods i (t.G s)
  G_price (s) : Price 0 s → ∀ x ∈ fullBand, Price (i.y.f * i.y.page.v 231.5) (t.G s x)
  quiet (s) : Price 0 s → ∀ x ∈ fullBand,
    Fuzzy (1e-16 * i.d.Ldiam) (i.h.level x.1) →
    (¬ i.d.Admit i.ann 610 x.1 ∨ Fuzzy (10 * i.d.W) (i.h.level x.1)) →
    t.G s x = 0
  error (s) : Price 0 s → ∀ X ∈ court i, ∀ p, p ⬝ᵥ p = 1 →
    0.00001 ≤ |Hall.pPhi X p| → ∀ τ, High 0 (τ + N k (X,p)) →
    Price (10 * z.year.P 2) (error4 t.H t.G s (X, ktx τ p))
  start : Set.EqOn (t.H 0) L fullBand
  tax (x) : x ∈ fullBand → x.1 ∈ court i →
    ∃ a : K, Price 0 a ∧ Price (10 * z.year.P 2) (t.H 1 x - a * t.P x)
  P_hol (x) : x ∈ fullBand → Hol t.P (disc (width i) x)
  P_lifts : LiftsOn t.P fullBand
  P_dil : Dil 2 t.P
  P_price (x) : x ∈ fullBand →
    Price (i.y.f * i.y.page.v 216) (t.P x - quadForm (k x.1) x.2)
  tilt {u} : u ∈ i.ann.pocketBand → i.ann.pocketChart u ∈ court i →
    Ark.Tilt i.y i.ann u (atPoint t.P (i.ann.pocketChart u))
  match_jet {u} : u ∈ i.ann.pocketBand → i.ann.pocketChart u ∈ court i →
    (Fuzzy (2e-6 * i.d.W) (u 2) ∨ ¬ i.d.Admit i.ann 610 (i.ann.pocketChart u)) →
    Price (fee i z (i.ann.pocketChart u)) (t.jet i u - b.j 0 u)
  axis_jet {u} : u ∈ i.ann.pocketBand → i.ann.pocketChart u ∈ court i →
    Fuzzy (u 2) (3e-6 * i.d.W) → ∀ θ,
    Price (fee i z (i.ann.pocketChart u)) (t.jet i u - t.jet i (slide 0 θ u))

variable (i)

abbrev finish := i.y.f * c 73

def test : Set (Pt K) :=
  {z ∈ band | Fuzzy (0.7e-14 * i.d.Ldiam) (i.h.level z.1) ∧
    Fuzzy (i.h.level z.1) (3 * i.d.Ldiam)}

/-- Criterion isolating the transport used during the peel.
Only the information in a shallow test region is requested in
detail. `p` is the final plate. -/
structure Wax (k : BedFn K) (t : Candle) (p : Plate K) (S : Family K) : Prop where
  stream : Stream (finish i) (-(finish i)) S
  start {z} : z ∈ test i → S 1 z = 0
  price {z s} : z ∈ test i → Price 0 s → Price (i.y.f * i.y.page.v 231) (S s z)
  ode {z s} : z ∈ test i → Price 0 s →
    ds S s z = generator (fun _ => N k) t.H t.G s (dst (S s) z)
  stop : p.S = S 0

end Candle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
