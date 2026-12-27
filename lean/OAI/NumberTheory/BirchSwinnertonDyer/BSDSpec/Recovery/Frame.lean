module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Scene.Geometry

/-!
# Arithmetic properties of recovery targets
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

open Abelian P5 Filter

theorem exists_target (A : Points ℚ) (h : A.IsAV) : ∃ T : Target, T.A = A := by
  exact Scene.exists_target A h

namespace Target

variable (T U : Target)

theorem D_eq : T.D = T.A.euler := by
  exact Scene.D_eq T

theorem g_eq : T.g = T.A.dim := by
  exact Scene.g_eq T

theorem B_pos : 0 < T.X.B := by
  exact Scene.B_pos T

theorem tuned (p : ℕ) : BSD.Sonar.WellTuned (toC (T.P p)) p (2*T.g) := by
  exact Scene.tuned T p

theorem bound : ∃ N, T.Bound N := by
  exact Scene.bound T

theorem g_congr (h : T.A.Isogenous U.A) : T.g = U.g := by
  exact Scene.g_congr T U h

theorem P_congr (h : T.A.Isogenous U.A) : T.P = U.P := by
  exact Scene.P_congr T U h

theorem isogenous_of_powers
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → powers (T.P p) 1 = powers (U.P p) 1) :
    T.A.Isogenous U.A := by
  exact Scene.isogenous_of_powers T U h

theorem outcome : Outcome (centered T.D) T.A.rank T.X.B := by
  exact Scene.outcome T

end Target

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
