module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarBase

/-!
# A common setting for local operators

The same operators in the cabin are to be used in many roles:

* propagating uniform spatial width (`w`);
* propagating a sharper azimuthal width (`p`), or a sharper temporal
  width at a point;
* acting on families, retaining analytic paths even if the time
  coordinate is sliding along the path;
* acting on packets (for linearizations), by exact temporal moments.

This file gives a predicate `Reel.F` so we don't have to redo the
width analysis. The input geometry `Reel` needs no actual slide maps:
to convey all needed temporal holomorphy we just specify **legs**,
paths of parameter-and-time. We may also restrict the **era**,
the allowed parameter-and-time domain.

To propagate equalities such as periodicity, we can similarly
specify pairs ("sync"). And for packets we may include requests to
propagate temporal moments ("probes").

Screen fields can be identified with radially constant fields, so we
always work on the bulk for this predicate.

See the width theory for closure rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Kin

variable [Zoom]

/-- Widths and time windows as well as the legs, matches, and
probes we want to propagate. -/
structure Reel (X : Type) where
  w : ℝ
  p : X → ℝ
  era : X → Set K
  legs : Set ((K → X) × (K → K))
  sync : X → K → X → K → Prop
  probe : X → K → (K → ℝ) → Prop
  hw : 0 ≤ w
  hp {x T} : T ∈ era x → 0 ≤ p x
  thick {x T} : T ∈ era x → disc w T ⊆ era x
  legs_era {x T} : (x,T) ∈ legs → ∀ z ∈ delta, T z ∈ era (x z)
  sync_era {x T x' T'} : sync x T x' T' → T ∈ era x ∧ T' ∈ era x'
  probe_ok {x P q} : probe x P q →
    0 < P ∧ (∀ T, q T ≤ w) ∧ (∀ T j, IntK j → sync x T x (T+P*j))

/-- A packet field has the same requirements as a base field
except if probes are used. In that case, where a base field must
have an extra temporal width, a packet field instead must be hollow
for the corresponding width. -/
inductive Weight where
  | base
  | packet

namespace Reel

variable {X : Type}

def set (R : Reel X) (x : X) : Set (KV 4) :=
  {y ∈ cabin | y 0 ∈ R.era x}

def dom (R : Reel X) : Set (X × KV 4) :=
  {p | p.2 ∈ R.set p.1}

def halo (R : Reel X) (x : X) : Set (KV 4) :=
  kThick R.w (R.set x)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def ScanTest (b : Weight) (P : K) (q : K → ℝ) (f : KV 4 → A) : Prop :=
  match b with
  | .base => ∀ T, ScanF T (q T) f
  | .packet => HollowF P q f

variable {X' A' : Type} [Reps X X'] [Reps A A']

/-- Priced field criterion. The requirements besides basic
regularity only refer to the closed domain `R.dom` (and follow as
well on its halo).

Legs and matches also ask for their tiny time translates; this
makes the criteria stable under temporal differentiation, even
for a sparse set of legs. -/
structure F (R : Reel X) (b : Weight) (v : ℝ) (f : X → KV 4 → A) : Prop where
  reg (x) : RegularZ R.w (f x) (R.set x)
  price (x y) (hy : y ∈ R.set x) : Price v (f x y)
  joint : LiftsOn (Function.uncurry f) R.dom
  yaw (x y) (hy : y ∈ R.set x) : Hol (fun φ => f x (rot φ y)) (disc (R.p x) 0)
  arc (x T) (h : (x,T) ∈ R.legs) (d) (hd : High R.w d) (y) (hy : ktx 0 y ∈ cabin) :
    Arc (fun z => f (x z) (ktx (T z + d) y))
  eq (x T x' T') (h : R.sync x T x' T') (d) (hd : High R.w d)
      (y) (hy : ktx 0 y ∈ cabin) :
    f x (ktx (T+d) y) = f x' (ktx (T'+d) y)
  probe (x P q) (h : R.probe x P q) : ScanTest b P q (f x)

end Reel

/-! ## Radially constant -/

def pointer (x : KV 4) : KS2 :=
  KSph.toSph (ksp x)

def display (a : Dials) (x : KV 4) : K × K × K :=
  readK a (x 0, pointer x)

namespace Reel

variable {X X' : Type} [Reps X X']

abbrev ScreenF (R : Reel X) (b : Weight) (v : ℝ) (a : X → Dials) : Prop :=
  R.F b v (fun x => display (a x))

/-- No symmetry condition here. -/
structure PairF (R : Reel X) (b : Weight) (v : ℝ) (c : X → Pair) : Prop where
  bulk : R.F b v (fun x => (c x).1)
  screen : R.ScreenF b v (fun x => (c x).2)

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk
