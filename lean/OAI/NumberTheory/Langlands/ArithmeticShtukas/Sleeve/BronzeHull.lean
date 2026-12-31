module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed

/-!
# Bronze hull

Common authority across all widths, chosen before activating
a station at any specific width. Semantically the tasks are
*offered*, legitimate at all widths; there is no assertion of
capability to pick one with small aperture/erosion/drift here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission Cache Mountain
open Reservoir _root_.CategoryTheory

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} {M : Type}

open UpperHalfPlane Filter Topology

namespace Auric

variable (x : Auric K S A U)

abbrev Wage := ∀ w, (x.port w).C.Obj → ℝ

structure Rates (f : x.Wage) : Prop where
  charge (w) : IsCharge (C := (x.port w).C.triCat) (f w)
  bounded : ∃ C : ℝ, ∀ w v, |f w v| ≤ C * ((x.dial w).price UpperHalfPlane.I).mass v
  widens {d w : Width} : d ≤ w → ∀ v, f w ((x.tack d w).obj v) = d.val / w.val * f d v

def Fleeting (f : x.Wage) : Prop :=
  ∀ v : x.V, Tendsto (fun d => f d ((x.gen d).obj v)) (comap Subtype.val (𝓝 0)) (𝓝 0)

end Auric

namespace Bronze

variable (b c : Bronze K S A U M)

/-- The target station is also a starting station for the next step. -/
def Pairs : Prop :=
  (⟨b.Y, b.feeY⟩ : (x : Auric K S A U) × x.Wage) = ⟨c.baseX, c.baseFee⟩ ∧
    b.o.d = c.o.d ∧ b.r = c.r

variable [GeneralizedBooleanAlgebra M] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

structure Offers (τ : Mountain.Task M) : Prop where
  permit (w) : b.o.Permit b.p b.s (b.h w) (b.g w τ) τ
  released (w) : b.o.Released (b.h w) (b.g w τ) τ b.r.meter
  listed (w) : (b.h w).Listed b.p b.s (b.o.strait τ.a) (b.g w τ).recipe

structure Hull : Prop where
  rig : b.r.OK
  slots : ∃ ν, b.baseX.Slots b.cfg.A ν
  base : b.baseX.Rates b.baseFee
  side : b.Y.Rates b.feeY
  quiet : b.Y.Fleeting b.feeY
  offers : ∀ τ, b.attend τ → b.Offers τ

end Bronze
