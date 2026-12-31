module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Near the ridge, and in the polar opening

Some of the ingredients from the individual pencils to build the
dossier of `Coin`. In particular:

* for the high chamber: transversality and depth comparison,
  including away from query center,
* polar coverage test, behavior across the twin cut, polar cap
  retention.

See ADS `rgeo` for the separating geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Stage

open AxK Zinc

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]

section
variable [Zoom]

/-- High query on the old narrow score. -/
def long (k : ℤ) (x : Pin) : Query where
  high := true
  rank := k
  wide := false
  base := false
  x := x

variable (c : Coupon)

/-- Wet: active or possibly a high value. -/
def Wet (X : Token) (x : Pin) : Prop :=
  ∃ d, (Iron.get c X).flag d x ∨ -60 ≤ value c X d false x

/-- Traveling in a ruling pencil. -/
structure Sleet (X : Token) (w : Walk) : Prop where
  step : Step c X w
  swing : w.swing
  flag : ∀ t ∈ w.span, (Iron.get c X).flag w.day (w.trace t)

/-! ## Location and polar tests -/

def Inland (X : Token) : Prop :=
  ∀ x, Wet c X x → 0.67 < u x.2

def Below (X : Token) : Prop :=
  ∀ x, Wet c X x → c.y.hall.R x.2 < Zinc.peak x.2 - c.y.hall.d ^ s 262

def Snow (w : Walk) : Prop :=
  ∀ t ∈ w.span, u (w.run t) ≤ 0.65 → Anchor c (long 9 (w.trace t))

def Caplock (X : Token) : Prop :=
  ∀ w, Sleet c X w → (c.y.slip.age = 0 ∨ Snow c w) →
  ∀ a ∈ Set.Icc 0.6 0.636, ∀ t ∈ w.span,
    Zones.capped (u (w.run t)) a → Zones.capped (u (w.run 0)) a

/-- At the polar cut, clearance on the crossing pencil.
Used at a last downward crossing, which it rules out. -/
def Twinward (X : Token) : Prop :=
  ∀ w, Sleet c X w → ∀ t ∈ w.span,
    u (w.run t) ≤ 0.30 → |c.y.hall.R (w.run t) - (0.116 - 0.32 * ep)| ≤ 0.001 * ep →
    Due c (long 8 (w.trace t)) X →
    0 < difZ (fun s => c.y.hall.R (w.run s)) t 1

/-- A width used to buffer the renewal twin on a polar cap. -/
def Ice (X : Token) : Prop :=
  c.y.slip.age = 0 → ∀ x, Due c (long 8 x) X →
    ∀ y : Pin, y.1 = x.1 → High (s 289) (y.2 - x.2) →
    High (s 289) (c.y.hall.R y.2 - c.y.hall.R x.2) →
    High 0 (value c X false false y - value c X false false x)

def Narrow (X : Token) : Prop :=
  ∀ x, Wet c X x → u x.2 ≤ 0.67 ∧ |c.y.hall.R x.2 - 0.116| ≤ 0.604 * ep

def Salt : Prop :=
  ∀ x : Pin, u x.2 ∈ Set.Icc 0.33 0.67 → |c.y.hall.R x.2 - 0.116| ≤ 0.61 * ep →
    ∃ X : Token, X.Valid ∧ X.role = .wall ∧ 19 ≤ value c X false false x

def Promontory : Prop :=
  ∀ x, u x ∈ Set.Icc 0.599 0.67 → srad x ∈ Set.Icc 2.99 3.01 →
    0.116 + 0.61 * ep ≤ Zinc.peak x

/-! ## Near the high ridge -/

/-- Where we ask about the shelf at the high ridge. -/
structure Tall (X : Token) (x : Pin) : Prop where
  age : c.y.slip.age = 0
  due : Due c (long 9 x) X
  top : Top c.y.hall (long 9 x)
  lat : 0.599 ≤ u x.2

abbrev spanAt (x : Pin) := nudge c.y.hall (long 9 x)

abbrev dep (X : Token) (x : Pin) :=
  (reply c X (long 9 x)).D

abbrev ddep (X : Token) (x : Pin) (d : Bool) (y : Pin) (τ : KV 4) :=
  difZ (dep c X x d) y (0, τ)

/-- Depth transverse through the nudge; velocity control and
own-depth constraint through the ruling movement. -/
structure Torch (X : Token) : Prop where
  radial (x) : Tall c X x → ∀ y ∈ spanAt c x, ∀ d,
    let r := ddep c X x d y (c.y.hall.s • Zones.ray y.2)
    r < 0 ∧ ExactPrice 0 r
  motion (w) : Sleet c X w → c.y.slip.age = 0 → (∀ t ∈ w.span, 0.599 ≤ u (w.run t)) →
    (∀ t ∈ w.span, Price 0 (w.velocity t) ∧ Price 0 (difZ (fun s => c.y.hall.R (w.run s)) t 1)) ∧
    ∃ δ, ∀ x, Tall c X x → ∀ t ∈ w.span, w.trace t ∈ spanAt c x →
      High (s 266) (dep c X x w.day (w.trace t) - δ)

/-- Strict inward derivative on another sleeve. -/
def Glare (X Y : Token) : Prop :=
  ∀ x, Tall c X x → Tall c Y x →
    ∀ w, Sleet c X w → ∀ t ∈ w.span, w.trace t ∈ spanAt c x →
      let d := ddep c Y x w.day (w.trace t) (w.velocity t)
      0 < d ∧ Low 0 d

/-! ## Allocation -/

def EarlyHail (r : Role) : Prop :=
  ∀ X : Token, X.role = r → X.Valid → Inland c X ∧ Below c X

def PairHail (X : Token) : Prop :=
  ∀ Y : Token, Y.Valid → 6 ≤ Y.rank → Y.rank ≤ X.rank → X ≠ Y →
    Glare c X Y ∧ Glare c Y X

def MidHail (r : Role) : Prop :=
  ∀ X : Token, X.role = r → X.Valid → Inland c X ∧ Torch c X ∧ PairHail c X

def Hail : Role → Prop
  | .rim => EarlyHail c .rim
  | .fly => EarlyHail c .fly
  | .arc => EarlyHail c .arc
  | .bridge => MidHail c .bridge
  | .mate => MidHail c .mate
  | .wall => Salt c ∧ Promontory ∧ ∀ X : Token, X.role = .wall → X.Valid →
      Caplock c X ∧ Twinward c X ∧ Ice c X ∧ Torch c X ∧ PairHail c X
  | .pole => ∀ X : Token, X.role = .pole → X.Valid → Caplock c X ∧ Narrow c X

end

variable [Aperture] [Vista] [Bell] [Rider]

abbrev Acclaim (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble},
    p.OK → e.OK p → Hail e.coupon r

class RimHail : Prop where
  hail : Acclaim .rim

class FlyHail : Prop where
  hail : Acclaim .fly

class ArcHail : Prop where
  hail : Acclaim .arc

class BridgeHail : Prop where
  hail : Acclaim .bridge

class MateHail : Prop where
  hail : Acclaim .mate

class WallHail : Prop where
  hail : Acclaim .wall

class PoleHail : Prop where
  hail : Acclaim .pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
