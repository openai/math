module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.BUP.UltraDef

/-!
# Static operations through a guide

Low syntax. Price flights use exactly their own released operations;
this layer displays only what is needed to book wages across a step.
A gift is plural even at one width, to accommodate all possible
calibrated tickets (and satellites). In particular we don't require
identifications between the choices.

An ordinary step has to match each old choice to one new choice.
For T they are matched via a third operation at an apex, a larger
workspace at the new end. The exact apex commutations (both zones,
not just targets) also carry composites and iterates as needed for
Lamp.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Cache Sweep CategoryTheory

/-- Gift at **one** task.
`T` is indexed by tester-coordinate y, and may be empty below
the working threshold. `S` similarly indexed by x. -/
structure Gift (M : Type) (X Y : Dial) where
  rate : ℝ
  T : ℚ → Set (Nick M X.C X.C)
  S : ℚ → Set (Nick M X.C Y.C)

/-- A single requested comparison: one static aperture. The mask
algebra here is a fixed type. -/
structure Task (Z : Type) where
  a : ℚ
  label : ℚ
  mask : Z

abbrev Parcel (M : Type) (X Y : Dial) := Task M → Gift M X Y

namespace Gift

variable {M : Type} {X Y X' Y' Z : Dial}

/-- One leg of the journey, including reversed isomorphisms. -/
structure Step (a : Gift M X Y) (b : Gift M X' Y')
    (fx : X.C ⟶ X'.C) (fy : Y.C ⟶ Y'.C) (e : X'.C ⟶ Z.C) : Prop where
  rate : a.rate = b.rate
  pos : 0 < a.rate
  showX : X.Shows X' fx 1
  showY : Y.Shows Y' fy 1
  showZ : X'.Shows Z e 1
  S {x c} : c ∈ a.S x → ∃ c' ∈ b.S x, c.Square c' fx fy
  T {y c} : c ∈ a.T y → ∃ c' ∈ b.T y, ∃ z,
    c.Square z (fx ≫ e) (fx ≫ e) ∧ c'.Square z e e

open Filter Topology DG

variable {I : Type} {U : UFrame I} {x y : I → Dial}

/-- All prices of the dial simultaneously. -/
structure ScanDial (X : Dial) (x : I → Dial)
    (K : BUP U (fun i => (x i).C)) (fx : X.C ⟶ K.cat) : Prop where
  fare (z) : K.MatchesNow (fun i => (x i).price z)
  shows (z) : fx.Shows (X.price z) (K.nowPrice (fun i => (x i).price z) (fare z).priced) 1

variable {C D : DGCat.{0}} {c d : I → DGCat.{0}} [∀ i, Stable (c i)] [∀ i, Stable (d i)]

/-- Ticket square at a scan, fully enhanced. -/
def Sample (K : BUP U c) (L : BUP U d) (f : C ⟶ K.cat) (g : D ⟶ L.cat)
    (r : Nick M C D) (s : ∀ i, Set (Nick M (c i) (d i))) : Prop :=
  ∃ a, ∃ p : Nick M K.pre L.pre, r.Square a f g ∧ p.Square a (.mk K.q) (.mk L.q) ∧
    ∀ᶠ i in U.f, ∃ b ∈ s i, p.Square b (K.eval i).arr (L.eval i).arr

/-- Passing to a fleet, including exact coupon squares.
The aggregate and ordinary coupons are related via
a synchronized family on the bulk categories. -/
structure Scan (a : Gift M X Y) (b : ∀ i, Gift M (x i) (y i))
    (K : BUP U (fun i => (x i).C)) (L : BUP U (fun i => (y i).C))
    (fx : X.C ⟶ K.cat) (fy : Y.C ⟶ L.cat) : Prop where
  rate : Tendsto (fun i => (b i).rate) U.f (𝓝 a.rate)
  pos : 0 < a.rate
  showX : ScanDial X x K fx
  showY : ScanDial Y y L fy
  S {u r} : r ∈ a.S u → Sample K L fx fy r (fun i => (b i).S u)
  T {u r} : r ∈ a.T u → Sample K K fx fx r (fun i => (b i).T u)

end Gift

open DG

variable {M I : Type} {U : UFrame I} {x y : I → Dial} {C : DGCat.{0}}

/-- A simultaneous itinerary for a family of tasks. Last stage goes
by scan; a step needs a growth/deposit square into C at its target.
The application to cargo uses an extension of X wages on C.
CI of `U` required separately. -/
inductive Returns (d : Set (Task M)) (v : ∀ i, Parcel M (x i) (y i))
    (K : BUP U (fun i => (x i).C)) (L : BUP U (fun i => (y i).C))
    (j : K.cat ⟶ C) :
    {X Y : Dial} → Parcel M X Y → (X.C ⟶ K.cat) → (Y.C ⟶ L.cat) → Prop where
  | scan {X Y} {u : Parcel M X Y} {f g} :
      (∀ t ∈ d, (u t).Scan (fun i => v i t) K L f g) →
      Returns d v K L j u f g
  | step {X Y X' Y' Z : Dial} {u : Parcel M X Y} {u' : Parcel M X' Y'} {f g}
      (fx : X.C ⟶ X'.C) (fy : Y.C ⟶ Y'.C) (e : X'.C ⟶ Z.C) (h : Z.C ⟶ C) :
      f ≫ j = e ≫ h →
      (∀ t ∈ d, (u t).Step (u' t) fx fy e) →
      Returns d v K L j u' f g →
      Returns d v K L j u (fx ≫ f) (fy ≫ g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
