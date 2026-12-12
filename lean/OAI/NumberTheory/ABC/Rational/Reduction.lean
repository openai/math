module

public import OAI.NumberTheory.ABC.Rational.ListBound
public import OAI.NumberTheory.ABC.Obstruction
import OAI.NumberTheory.ABC.Rational.Assembly
import OAI.NumberTheory.ABC.Rational.Deduction
import OAI.NumberTheory.ABC.Rational.Transfer
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Vanishing.Target
import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Rational.Split

/-!
# Theorem A reduced to the finite obstruction
-/

namespace OAI.NumberTheory.ABC.Rational

/-- Finite-list result, from the finite obstruction. -/
public theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma

/-- Classical abc, from the finite obstruction. -/
public theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)

end OAI.NumberTheory.ABC.Rational
