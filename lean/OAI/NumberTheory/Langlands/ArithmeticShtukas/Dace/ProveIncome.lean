module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Earning

/-!
# Earnings law
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open Galley Podium Probe DG LatticeModifications PIT Emission

set_option backward.isDefEq.lazyProjDelta false

theorem incomeLaw [RoofLaw] [InkLaw] [BrewLaw] [Rollout.Tools] [SealLaw] [PrismLaw]
    [PricingAPI] [WinchLaw] : IncomeLaw where
  income := by
    intro _ _ _ _ _ _ _ a _ _ _ _ F _ _ _ _ L c g _ _ _ _ v i t _ f age openD openA earning
    have k : a.port.Ripe a.recd F L := ⟨_, _, age⟩
    have ok := InkLaw.good a.br
    obtain ⟨l⟩ := (k.brewed .direct).sightline ok
    obtain ⟨z⟩ := g.focusOfOpens l k openA
    obtain ⟨live, h⟩ := Earning.receive z t v i f (openA.inked_top ok) ok earning
    exact income_of_here c g v i t f openD openA live h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
