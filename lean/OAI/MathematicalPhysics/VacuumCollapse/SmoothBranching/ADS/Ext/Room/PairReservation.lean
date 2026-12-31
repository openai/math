module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetKeel

/-!
# Polar load appointment

The preliminary axisymmetric solve books a load in advance
(`vault`). Later, we activate new waves to approximately honor the
booking (`init`). We also offer steering of the zeroth and first
radial moments, by adjustment of their programs (`step`). Both
operations use accuracy *for the effective Einstein equation*.
For steering it matters that we can keep going even after beating
significant thresholds such as twice the price of the steering
waves; `step` doesn't even need an upper bound on the price.
See ADS `rell`, on polar waves and the preliminary solve.

* `Registry`, `Reservation`: the interface.
* `Warranty`: assurances about a polar marker, both for the
  steering itself (done on `ice`, the crisp configuration), and
  its reuse on the broader configuration and at the actual checkpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Marshal Radial

variable [Request] [Design] [Forecast] [Block]

namespace Pairs

/-- Booked load and family of admissible markers. -/
class Registry where
  vault : Layer
  can : Set Ink

export Registry (vault can)

/-- Starting price of the polar load. -/
abbrev fee : ℝ := 4 * Station.openingYear.cheap 9

variable [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [Relay.Keel] [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine] [Inset]
variable [Pen.Press] [Pen.Chief]

abbrev pier : Polaris.Pier := Relay.Keel.pier Silo.dawn

/-- Practical requirement for polar steering: the staves see
clean apertures where we ask for accuracy of the equation. -/
def Clear : Prop :=
  ∀ x ∈ pier.hall 17, ∀ f, ∀ a ∈ (morningPacket.docket .ice).cells f,
    ((morningPacket.docket .ice).snap 0 f a).Clean x

/-- The effective equation being steered. -/
abbrev answer (i : Ink) (g : Sheet) : Layer :=
  slice (((morningPacket.docket .ice).office i).eff g) 0

/-- Effective equation before insertion of P. -/
abbrev earlier (g : Sheet) : Layer :=
  slice (((morningPacket.docket .crisp).office 0).eff g) 0

/-- Meter, weather and recovery checks for the polar marker. -/
structure Permit (d : Docket) (i : Ink) : Prop where
  charged : d.Charged i
  thin : d.Thin i (s 420)
  worn : d.Worn i pier.lines.probes
  pale (v f) : ∀ a ∈ d.cells f, ∀ x ∉ tip pier,
    (d.snap v f a).Clean x →
    ∀ w drum, (d.snap v f a).Pale w (i v f a) drum x

structure Warranty (i : Ink) : Prop where
  ice : Permit (morningPacket.docket .ice) i
  pole : Permit (morningPacket.docket .pole) i
  rank {v f a} : i v f a ≠ 0 → f = .now ∧ a.rank = 9 ∧ a.color.val = 0
  shift (v v' f a l b n z x t) :
    i v' f a l b n (z, AxK.shiftT t x) = i v f a l b n (z, x)
  support {v f a l b n z x} : i v f a l b n (z, x) ≠ 0 → x ∈ band pier
  clasp : Silo.PreClasp Silo.dawn id (fun v => i v .now)
  drive : Silo.PreDrive Silo.dawn (fun v => i v .now)

end Pairs

variable [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [Relay.Keel] [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine] [Inset]
variable [Pen.Press] [Pen.Chief]

open Pairs

/-- The right to book and steer. -/
class Reservation [Registry] : Prop where
  reserve : Resonant pier dawnVenueK (s 274) fee vault
  axes : Ell.KSymM vault
  uniform : UniformZ Station.opening.first vault
  early : fee ≤ Station.openingYear.farPay
  late : Station.stop Station.openingYear 8 + 100 * Station.opening.gain ≤ fee

  warranty {i} : i ∈ can → Warranty i

  init {g} : Clear →
    ((morningPacket.docket .ice).office 0).Standing g →
    ∃ i ∈ can,
      let D := answer i g - earlier g
      (∀ x ∈ pier.hall 17, Price fee (D x)) ∧
      ∀ b z, z ∈ disk pier →
        (∀ t ∈ pier.band, pier.here b 0 z t ∈ pier.hall 17) →
        ∀ n ≤ 1, Price (fee + s 350) (pier.moment b (D - vault) n z)

  step {g} : Clear →
    ((morningPacket.docket .ice).office 0).Standing g →
    ∀ {i k}, i ∈ can → fee + s 330 ≤ k →
      ∀ o : Bool → Offer pier k (s 350),
        (∀ b, ∀ z ∈ Two.disk (o b).ρ, ∀ t ∈ pier.band, pier.here b 0 z t ∈ pier.hall 17) →
        ∃ i' ∈ can,
          let D := answer i' g - answer i g
          (∀ x ∈ pier.hall 17, Price (k - s 330 / 100) (D x)) ∧
          ∀ b, (o b).Met b (k - s 330 / 100) (k + s 350) D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
