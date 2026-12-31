module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Perch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarge

/-!
# Till securities

For the MS detec:pinEq method.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter Topology MeasureTheory
open LatticeModifications Supply Emission Cache Replay
open Galley Mountain Clearance Stitch Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Enlargement to recover the full station. -/
abbrev pullout (o : Room K r) (x : Panel) :
    (o.dock x.F (cache r)).D ⟶ (o.dock x.F (big r)).D :=
  o.raw.enlarge o.U (o.plan (cache r)) (o.plan (big r)) .direct x.F o.recd

abbrev Table (W : Type) (o : Room K r) (x : Panel) := W → (o.dock x.F (big r)).D.Obj → ℝ

def cached (x : Panel) (f : Table W o x) (w : W) (v) :=
  f w ((pullout o x).obj v)

abbrev Counter (μ : Measure Z) (o : Room K r) :=
  Stitch.Desk (Jordan μ) o.raw o.U o.recd

def Thermostat (c : TariffCard) (u : Counter μ o) : Prop :=
  0 < c.g ∧ c.g < c.C ∧ c.bar ≤ u.slope

variable [MintLaw] [RoofLaw] [Probe.PricingAPI]

def LitTap (x y : Panel) (d : ℕ) (c : TariffCard) (u : Counter μ o)
    (τ : Mountain.Task (Jordan μ)) : Prop :=
  let t := x.thermo y d c
  let p := o.perch x.F y.F
  ∀ l, t.Satellite p τ l → ∀ q,
    Mizzle.Spotlit (fun ω : Jordan μ => ω ≤ τ.mask ∧ 0 < μ.real ω)
      (fun ω => (u.kite t p {τ with mask := ω} l).rack.SAt q)

abbrev Security (μ : Measure Z) (_e : Link a o) :=
  TariffCard → Mountain.Task (Jordan μ) →
    Grant (Jordan μ) a.raw a.U a.recd → Grant (Jordan μ) o.raw o.U o.recd → Prop

/-- An orientation's warrant. All along, one and the same card and desk;
a lit pricing/booking offer (including paycheck, bounds, extrapolations);
and additional securities held on visitable days, along relevant labels,
at sufficiently fine aperture and for *any* visitable erosion value.

`α` specifies joint authority. Also require positive rate and tapping
on those days. -/
def Warrant (e : Link a o) (x y : Panel) (d : ℕ) (G : Sweep.Grid)
    (s : Climate Z W) (μ : Measure Z) (k : Set W)
    (feeX : Table W o x) (feeY : Table W o y)
    (α : Security μ e) : Prop :=
  ∃ c, ∃ u : Counter μ o,
    Thermostat c u ∧
    (u.spot (x.thermo y d c) (o.perch x.F y.F)).Lit s k (cached x feeX) feeY ∧
    ∀ n, n < dawn G → ∀ Ω : Jordan μ, 0 < μ.real Ω →
    ∀ᶠ b in 𝓝[>] (0:ℚ), let τ : Mountain.Task (Jordan μ) := ⟨b, G.label n, Ω⟩
      ∀ ξ, u.day τ ξ →
        0 < (u.grant τ).rate ∧
        (∃ g, α c τ g (u.grant τ)) ∧
        LitTap x y d c u τ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
