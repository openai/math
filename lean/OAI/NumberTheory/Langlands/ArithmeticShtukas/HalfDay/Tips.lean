module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Power.Steward
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Azalea
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.SeedLaw.SeedClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.ClimaxLaw.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Gloaming
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure

/-!
# Settling terminal wages
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
open scoped Staff

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

public theorem eventually_tip [Zenith] :
    ∀ᶠ t in season, t.W.Power → t.Each t.W.Tip := by
  filter_upwards [serves, hired, enamel, dusk] with t serve hire hue dawn power p b e d hd
  have := Retrolaw.SeedLaw.proved
  have := Retrolaw.SeedLaw.lengths t.W.B
  have h : Law.JoinPrinciple t.W.B.R.N.op := Law.JoinAPI.join (Retrolaw.SeedLaw.seed t.W.B)
  have := CurtainLaw.proved h
  have := Denouement.ClimaxLaw.proved h
  obtain ⟨_,tab⟩ := hue p d hd
  obtain ⟨_,lit⟩ := dawn _ (t.W.scope d hd)
  intro A Y light
  exact (hire p d hd).rose tab (serve p d hd)
    (power.lease d hd (p.warranty d hd).polished)
    lit.sponsors (b.fixed_weight (t.W.scope d hd)) .direct light

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
