module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.SpiralConcrete
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SilverClosure

/-!
# Gloaming: lit backing at half days
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications Wall _root_.Filter
open scoped AG.Concrete Concrete

public theorem dusk [Zenith] :
    ∀ᶠ t in HalfDay.season, ∀ (p : Nat.Primes) (l : t.g.setup.Scope p),
    ∃ k : Dusk t.g l, k.Lit t.r := by
  let := J.haveValid
  filter_upwards [tendsto_day.eventually (Day.eventually_r Reservoir.wellspring.fits)]
    with t hr p l
  let := t.g.arc_no_aux l
  obtain ⟨k,blue,sponsors,festival,silver,aperture,tells⟩ :=
    Closure.silverParade (t.g.arcForm l) (t.g.arcCenter l).rankOne hr (t.g.arcCenter l)
  exact ⟨k,sponsors,blue,festival,silver,aperture,tells,Dusk.issues k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
