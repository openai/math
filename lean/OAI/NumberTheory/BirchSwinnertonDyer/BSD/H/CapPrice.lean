module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Adelic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Supply

/-!
# Configurations: normalized label factors, fees and deficits

At each temperature, multiply the observation factors for each fixed
label, then sum over labels before evaluating the placed array. For a
local price, take the mean before passing to the temperature limit.

Throughout the construction we fix one adelic supply
(of tensor functionals), hence all our observations, including those relevant
to different angular sectors, use compatible pressure systems.

Temperature (positive integer) always independent of the observation sizes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

/-- Fix one supply for a given field. -/
def supply (F : Type) [Field F] [NumberField F] [Places F] : Supply F :=
  Classical.choice (exists_supply F)

@[expose] section
open Filter MeasureTheory
open scoped NNReal Topology

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A : Type}

namespace Pose

/-- Place a leg at a given relative displacement. -/
def atBase (p : Pose) (d : Base) : Point := Space.map (· + (p.size : ℝ) • d) p.center

def dilate (u : ℝ≥0) (p : Pose) : Pose := ⟨Space.dilate u p.center, u * p.size⟩

def shift (x : Base) (p : Pose) : Pose := ⟨Space.map (· + x) p.center, p.size⟩

/-- interpolate centers in a page and sizes affinely -/
def Interp (t : ℝ) (p q r : Pose) : Prop :=
  (∃ (P : Page) (x y : Plane), p.center = P.place x ∧ q.center = P.place y ∧
    r.center = P.place ((1-t) • x + t • y)) ∧
  (r.size : ℝ) = (1-t) * p.size + t * q.size

end Pose

namespace Obs

def pull (f : Λ' → Λ) : Obs F Λ → Obs F Λ' := Prod.map (Look.pull f) id

def dilate (u : ℝ≥0) (o : Obs F Λ) : Obs F Λ := (o.1, o.2.dilate u)

def shift (x : Base) (o : Obs F Λ) : Obs F Λ := (o.1, o.2.shift x)

def Interp (t : ℝ) (x y z : Obs F Λ) : Prop :=
  x.1 = z.1 ∧ y.1 = z.1 ∧ Pose.Interp t x.2 y.2 z.2

end Obs

def Config.dilate (u : ℝ≥0) (W : Config F Λ) : Config F Λ :=
  W.map (Obs.dilate u)

def Config.shift (x : Base) (W : Config F Λ) : Config F Λ :=
  W.map (Obs.shift x)

/-! ### Tensors -/

namespace Band

/-- Unit baseline, the price of the interval array against a constant symbol. -/
def base (b : Band) (t : Temp) : ℝ :=
  ∫ r, max (2 * r - (b.a + b.b)) 0 ∂nu t

def layout (b : Band) (e : Axis) (p : Pose) (t : Temp) : Layout Point (ℕ × ℕ) :=
  (Layout.leg (p.atBase e) (fun m : ℕ => -(p.size : ℝ) * b.a / t * m)).prod
    (Layout.leg (p.atBase (-e.val)) (fun n : ℕ => -(p.size : ℝ) * b.b / t * n))

variable {K : Type} [Field K]

open Polynomial in
def entry (z : K) (mn : ℕ × ℕ) : K :=
  ((X + C z) ^ mn.1).coeff mn.2

/-- Single interval observation with baseline subtracted.
For use on symbols already held at center. -/
def factor (b : Band) (e : Axis) (z : Λ → K) (p : Pose) (t : Temp) : Factor Point K Λ :=
  Factor.of (b.layout e p t) (fun l => entry (z l)) * Factor.cash (-((p.size : ℝ) * b.base t))

end Band

def Sensor.factor (s : Sensor F A) (f : Λ → A) (p : Pose) (t : Temp) : Factor Point F Λ :=
  .record p.center f * ∏ i, (s.band i).factor s.axis (s.z i ∘ f) p t

namespace Table.Device

variable (d : Table.Device F A)

def base (side : Base) : ℝ := d.partition ‖side‖ d.p

def layout (side : Base) (p : Pose) : Layout Point (d.Col × d.Row) :=
  (Layout.leg (p.atBase side) (fun i => (p.size : ℝ) * d.p i)).prod
    (Layout.leg p.center (fun j => (p.size : ℝ) * d.m j))

def factor (side : Base) (f : Λ → A) (p : Pose) : Factor Point F Λ :=
  Factor.of (d.layout side p) (fun l ij => d.value (f l) ij.1 ij.2) *
    Factor.cash (-((p.size : ℝ) * d.base side))

end Table.Device

def Scheme.factor (k : Scheme F A) (f : Λ → A) (p : Pose) (t : Temp) : Factor Point F Λ :=
  match k with
  | .ink s => s.factor f p t
  | .tab d => (d.data t).factor d.side f p

def Obs.factor (o : Obs F Λ) (t : Temp) := o.1.kind.factor o.1.sym o.2 t

def Config.factor (W : Config F Λ) (t : Temp) : Factor Point F Λ :=
  (W.map (fun o => o.factor t)).prod

def Config.loc (W : Config F Λ) (v : FPlace F) (t : Temp) : Factor Point (CPlus v.p) Λ :=
  Factor.mapCoeff (CPlus.embed v) (W.factor t)

/-! ### Pressure -/

/-- A normalized positive part of the mean at one finite place.
Uniform domination in temperature. -/
structure Submean (F : Type) [Field F] [NumberField F] [Places F] where
  place : FPlace F
  mean : ∀ t, Mean ((supply F).Ω place t)
  bound : ℝ
  pos : 0 < bound
  dom : ∀ t f, Dom f → 0 ≤ f → mean t f ≤ bound * (supply F).mean place t f

@[instance_reducible] def Submean.full (v : FPlace F) : Submean F where
  place := v
  mean := (supply F).mean v
  bound := 1
  pos := zero_lt_one
  dom _ _ _ _ := by simp

abbrev Channel (F : Type) [Field F] [NumberField F] [Places F] := Option (Submean F)

section
variable [Finite Λ]

def Config.global (W : Config F Λ) (t : Temp) :=
  (W.factor t).cost (supply F).geo

def Config.localCost (W : Config F Λ) (v : FPlace F) (t : Temp) (i : (supply F).Ω v t) :=
  (W.loc v t).cost ((supply F).loc v t i)

/-- Pressure at a temperature, either geometric (none) or mean local (some). -/
def prePrice (c : Channel F) (W : Config F Λ) (t : Temp) : ℝ :=
  match c with
  | none => W.global t
  | some u => u.mean t (W.localCost u.place t)

def price (c : Channel F) (W : Config F Λ) : ℝ :=
  limUnder uTemp (prePrice c W)

def deficit (u : Submean F) (W : Config F Λ) : ℝ :=
  price none W - price (some u) W

end

/-! ### Charges -/

open Classical in
/-- Sum over marked occurrences, with the rest supplied as a second argument. -/
def markSum {α β : Type*} [AddCommMonoid β] (s : Multiset α) (f : α → Multiset α → β) :=
  (s.map fun a => f a (s.erase a)).sum

def Obs.change (o : Obs F Λ) (k : Scheme F o.1.A) : Obs F Λ :=
  (⟨_,o.1.sym,k⟩, o.2)

section
variable [Finite Λ]

/-- Tariff of one observation in a background `W`. -/
def Obs.tariff (o : Obs F Λ) (W : Config F Λ) (k : Scheme F o.1.A) : ℝ :=
  (price none (o.change k ::ₘ W) - price none (o ::ₘ W)) / o.2.size

def Obs.charge (o : Obs F Λ) (W : Config F Λ) : ℝ :=
  if o.2.size = 0 then 0 else o.1.kind.charge (o.tariff W)

def Config.charge (W : Config F Λ) : ℝ :=
  markSum W Obs.charge

end

/-! ### Lipschitz constants -/

def Scheme.rate (k : Scheme F A) : ℝ :=
  match k with
  | .ink s => ∑ i, (s.band i).mass * (s.band i).b
  | .tab d => |d.bounded.choose|

def Look.moveFee (k : Look F Λ) (p q : Pose) : ℝ :=
  dist p.center q.center * Real.log (Nat.card (Set.range k.sym)) +
    |(p.size : ℝ) - (q.size : ℝ)| * k.kind.rate

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
