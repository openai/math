module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! Clearance at a late width, uniformly along all width stations. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
open Supply PIT Filter

section
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

namespace Auric

variable (x : Auric K S A U)

abbrev corePrice (w : Width) := (x.dial w).price UpperHalfPlane.I

structure North (t : ℚ) : Prop where
  slim (w) (v : x.V) (e : v.1.val.width = x.b.width (-t)) :
    (x.corePrice w).Icc (-1/128) (1/128) ((x.gen w).obj v)
  bounded : ∃ k, ∀ w (a : Aglet ι) (g : x.shore.Grown (a.root _)),
    a.width = x.b.width (-t) →
    (x.corePrice w).mass ((x.gen w).obj (⟨_, g⟩, 0)) ≤ k

end Auric
end

def NorthLaw : Prop :=
  ∀ [WaterLaw] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
    {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
    {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι} [U.CI]
    {x : Auric K S A U},
      x.Bright → ∀ᶠ t in atBot, x.North t
