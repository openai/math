module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Scene.Geometry

/-!
# Transport to internal arithmetic conventions
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open BSD BSD.Common Polynomial

variable (T : Target)

theorem isogenous_iff (U : Target) :
    T.A.Isogenous U.A ↔ T.av.av.Isogenous U.av.av :=
  Abelian.Points.spec_isogenous_iff T.av.av.toGS U.av.av.toGS

theorem g_av : T.g = T.av.av.dim := by
  exact Scene.g_av T

theorem toC_eq (p : Nat.Primes) :
    toC (T.P p) =
      (T.av.av.euler (ratPlace p)).reverse.comp (C (p:ℂ) * Polynomial.X) := by
  exact Scene.toC_eq T p

theorem degree_av (p : Nat.Primes) :
    (T.P p).natDegree = (T.av.av.euler (ratPlace p)).natDegree := by
  exact Scene.degree_av T p

theorem t_eq (p : Nat.Primes) (j : ℕ) :
    (T.t p j : ℂ) = (p:ℂ)^j * T.av.av.euler.tr (ratPlace p) j := by
  rw [T.t_cast]
  exact Scene.powers_eq T p j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
