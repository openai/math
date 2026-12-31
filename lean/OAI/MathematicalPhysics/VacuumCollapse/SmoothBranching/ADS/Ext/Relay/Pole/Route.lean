module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Boiler

/-!
# Polar custody

The waist choice and erasure claims.

The trench arms are set up so that one wall copy has uncontested
authority there. When it is needed, the slope of our shot relative to
its boundary vanishes exactly at launch, steering either whisker
of that shot out of danger. In the middle of the trench we instead
make active use of the possibility to put a hinge anywhere (near launch):
we have to contend with both wall copies. We can afford tiny erosion here
because we only need one direction to work, and have room in our width
budget to switch sufficiently sharply.

We record the claims in a form adapted to both motion through lit
eras and a more general 'gold' region where even the nominal input
could be being restored from only *local* information.

We also record how to read the locator and normalized gradient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix

variable [Request] [Design] [Forecast]

namespace Kit
variable (k : Kit ℝ)

def jumpRaw (c : V4 ℝ) :=
  Geod.Raw.Z (k.year.leaflet.tau cell) k.fan.raw (k.fan.bay.param plain c)

def locRaw (X : V4 ℝ) :=
  rawDecode (fun c => k.fan.bay.cap plain (k.jumpRaw c)) (k.fan.bay.cap plain X)

def rayRaw (X : V4 ℝ) : V4 ℝ :=
  (plain.radius X)⁻¹ • ![0,X 1,X 2,X 3]

def probeRaw (X : V4 ℝ) :=
  Render.difZ (k.year.leaflet.tau cell) k.locRaw X (rayRaw X) 1

def normalRaw (X : V4 ℝ) : V4 ℝ :=
  fun i => Render.difZ (k.year.leaflet.tau cell) k.locRaw X (Pi.single i 1) 1 / k.probeRaw X

end Kit

variable [Block] [Grain] [Yard]

section
variable [Zoom]

/-- Rendering the locator in a kit. -/
structure Kit.Reports (k : Kit K) (r : Hy (Kit ℝ)) (s : Set (V4 K)) : Prop where
  jump : ModelsOn k.jump r.jumpRaw cabin
  loc : ModelsOn k.loc r.locRaw s
  probe : ModelsOn k.probe r.probeRaw s
  normal : ModelsOn k.normal r.normalRaw s

/-- Locator reporting in an era. -/
structure Bulletin (y : Brochure) (b : Bool) (w : ℝ) : Prop where
  foot (v l) : l ∈ field → (kit y b v).fan.Z (withLast l 0) = foot gloss l
  reports {v} {l : Hy (Ledger ℝ)} : (y.ledger v).Link l →
    (kit y b v).Reports (Yard.kitRaw y.print l b) {X | Site y.hall b X}
  lifts : LiftsOn (fun x : K × V4 K =>
    let k := kit y b x.1
    (k.loc x.2, k.probe x.2, k.normal x.2)) {x | Site y.hall b x.2}
  hol (v) {X} : Site y.hall b X →
    Hol (fun x => (kit y b x.1).loc x.2) (disc w (v,X))

/-! ## Erosion -/

variable [Intake]

/-- Choices for cueing a trip from chord coordinate `s` to `t`.
The second possibility in each branch is automatic in
the trench arms for traveling away from launch. -/
def heads (k : Kit K) (l : Launch K) (s t : K) : Prop :=
  let H := k.pulse (withLast l s)
  (s ≤ t ∧ (0 < H ∨ (0 ≤ s ∧ 0.47 ≤ |l 1|))) ∨
  (t ≤ s ∧ (H < 1 ∨ (s ≤ 0 ∧ 0.47 ≤ |l 1|)))

/-- Claims for walks.

These are comparisons to the wall aperture of the *first* day, using a
trip in either day. The erosion is as good as needed for that width.
-/
structure Erosion (k : Kit K) (i : Conduit K)
    (score : V4 K → K) : Prop where
  /-- How far one can go from a waist contact. -/
  trip {l : Launch K} {s t : K} : |l 1| ≤ 0.53 →
    Kit.reach (withLast l s) ≤ 0.67^2 → Kit.reach (withLast l t) ≤ 0.67^2 →
    heads k l s t →
      let x := k.fan.Z (withLast l s)
      let y := k.fan.Z (withLast l t)
      a x ∈ Icc 0.2 0.27 → a y ≤ 0.27 → score x ∈ Icc (-18) 18 →
      0.2 ≤ a y ∧ Room.Zones.capped (score x - score y) 0
  /-- The lane doesn't cross the wall aperture either. -/
  lane {l : Launch K} : |l 1| ∈ Icc 0.47 0.53 → ∀ m, l ∈ due m →
    ∀ z ∈ lane i m (foot gloss l), High 0 (score z - score (foot gloss l))

/-- Issuance for an ensemble. -/
def Erodes (e : Coupon) : Prop :=
  ∀ d b v, Erosion (kit (e.day d) b v) (supply (e.day d) b v) (wallScore e.y v b)

/-! ## Recovery -/

structure Kit.Match (k k' : Kit K) (c : V4 K) : Prop where
  table : k.fan.table (fireLabel c) = k'.fan.table (fireLabel c)
  jump : k.jump c = k'.jump c
  pulse : k.pulse c = k'.pulse c

/-- Recovery in an arm from the two runs of local agreement
(one along the chord and one in the lane). -/
def Arm (y z : Brochure) (b : Bool) (v w : K) : Prop :=
  ∀ c : V4 K, c ∈ berth → |c 1| ∈ Icc 0.47 0.53 →
    (∀ t ∈ Icc 0 1, y.nom v =ᶠ[nhdsZ ((kit y b v).jump (along c t))] z.nom w) →
    (∀ m, fireLabel c ∈ due m →
      ∀ x ∈ lane (supply y b v) m (foot gloss (fireLabel c)),
        y.nom v =ᶠ[nhdsZ ((cape y.hall b).cart gloss x)] z.nom w) →
      (kit y b v).Match (kit z b w) c

end

variable [Intake] [Aperture] [Vista] [Bell] [Rider]

class Route : Prop where
  bulletin [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ b, Bulletin a.b b (base a)
  erosion [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Erodes e.coupon
  arm [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a d : Stagebill} :
    p.OK → a.OK p → d.OK p → a.b.toTicket = d.b.toTicket →
      ∀ b v w, Local a.b d.b v w → Arm a.b d.b b v w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
