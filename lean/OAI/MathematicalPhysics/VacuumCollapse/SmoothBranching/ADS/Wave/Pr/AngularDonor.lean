module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifScript

/-!
# Local supply for angular synthesis at fixed price

Reflecting proof, ADS (`iprice`: angular and scalar corrections).

Here we request the donors at the **endpoint of an excursion**, in an ordinary cell
of the palette. The cell mass σ is an input. We use the requests at the mass
coming from the *frozen*, not the actual, scalar lock. In particular this interface
needs no lattice motion through a family of equilibria. The requests are local shifts
solving a cell equation. Their critical feature in the no-satellite case is the
quality of the **derivative** of the angular radiation density.

There are three donors, for:

* main radiation (and mass or activation),
* adjusting scalar level,
* hitting torque.

These are like the local rank statement of the fixed-price problem (`LocalRank`),
but with extra estimates in the ordinary cells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Angle Mem

variable [Request] [Design] [Block] [Loom] [Palette]

structure Donors where
  /-- Probes for all three local donors. They are independent of σ. -/
  probe : Port → Key → Screen.Signal
  /-- Core donor, also on ports with satellites. -/
  main : Port → K → Shift
  /-- Scalar-level donor on ports without satellites. -/
  scalar : Port → K → Shift
  /-- Torque donor on a smaller belt. -/
  kick : Port → K → Shift

namespace Donors

/-- All requests at route endpoint, before azimuthal rotation. -/
def tip (p : Port) (σ : K) : Stem := (Palette.go p 1 σ 0).stem

def all : Set Port := {p | p.Admits}

def ordinary : Set Port := {p ∈ all | p.ts = 0}

def belt : Set Port := {p ∈ ordinary | p.ell = mon 1 ∧ p.c ∈ Set.Icc 0.59 0.65 ∧ p.vert = 1}

variable (d : Donors)

def atTip (p : Port) (σ : K) : Panel where
  bud := (tip p σ).toBud
  phCol := (tip p σ).phCol
  probe := d.probe p

/-- Change in radiation density, in the body frame of the unperturbed cell. -/
def emission (p : Port) (σ : K) (v : Shift) : KS2 → K :=
  fun n => (d.atTip p σ).ρ v (KS2.rotate (tip p σ).can.frm n)

variable [Tide] [Through]

/-- Affordable solution of the cell problem with specified mass, activation
and level. For all donors on ports without satellites we ask for cost control on
the resulting torque.

We ask for admissibility of packets at top tier. The more precise bandwidth
needed by the synthesis is then automatic by the local KT laws. -/
structure Earns (p : Port) (σ mass lam level : K) (v : Shift) : Prop where
  price : Price (-(c 57 : ℝ)) v
  fits : v.Fits (tip p σ).can false auxTop
  solves : (d.atTip p σ).cell v level = 0
  weight : (d.atTip p σ).σ v = mass
  activation : v.lam = lam
  axis : p.ts = 0 → Price 0 ((d.atTip p σ).axis v)

variable [Script] [Keys]

structure OK : Prop where
  broad {p} : p ∈ all → ∀ r : ℝ, Low r p.ell → ∀ k, BroadAt r (d.probe p k)
  lifts (k) : LiftsOn (fun z => d.probe z.1 k z.2) (all ×ˢ Set.univ)

  /-- Compatibility at lattice sites that are endpoints. -/
  probe_at {i} : i ≠ 0 → Script.t i = 1 → ∀ k t,
    Keys.probe i k t =
      Screen.Spectrum.observe (KS3.rotate (KS3.az (turnStep * i))).transpose
        (d.probe (Script.port i) k t)

  main_joint : Shift.Joint (fun z => d.main z.1 z.2) (all ×ˢ pond)
  mass {p σ} : p ∈ ordinary → σ ∈ pond → d.Earns p σ 1 0 0 (d.main p σ)
  clean {p} : p ∈ ordinary → ∃ B, Ground p.ell B ∧
    ∀ q ∈ ordinary, q.ell = p.ell → ∀ σ ∈ pond,
      Clean false p.ell q.vert B (d.emission q σ (d.main q σ))
  sat {p σ} : p ∈ all → p.ts ≠ 0 → σ ∈ pond → d.Earns p σ 0 1 0 (d.main p σ)

  scalar_joint : Shift.Joint (fun z => d.scalar z.1 z.2) (ordinary ×ˢ pond)
  level {p σ} : p ∈ ordinary → σ ∈ pond →
    d.Earns p σ 0 0 1 (d.scalar p σ) ∧ Lint p.ell (d.emission p σ (d.scalar p σ))

  kick_joint : Shift.Joint (fun z => d.kick z.1 z.2) (belt ×ˢ pond)
  torque {p σ} : p ∈ belt → σ ∈ pond →
    d.Earns p σ 0 0 0 (d.kick p σ) ∧ Lint p.ell (d.emission p σ (d.kick p σ)) ∧
    let v := (d.atTip p σ).axis (d.kick p σ)
    ExactPrice 0 (v 0 ^ 2 + v 1 ^ 2)

end Donors

class DonorLaw [Tide] [Through] [Script] [Keys] : Prop where
  donors : ∃ d, Donors.OK d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
