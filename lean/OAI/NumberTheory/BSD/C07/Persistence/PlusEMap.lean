module

public import OAI.NumberTheory.BSD.C07.Persistence.Plus
public import OAI.NumberTheory.BSD.C08.Persist.Ext

/-!
# Evaluation pullback with spectator
-/

public section

namespace OAI.NumberTheory.BSD.ArithSys.Plus

open Filter

variable {S T : ArithSys} (f : S.Plus T)
variable (pr : Set Nat.Primes) [Fact (pr ∈ cofinite)]
variable [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]

theorem compat_eMap : (f.base.eMap pr).Compat f.F f.factor := by
  rcases f with ⟨e, _ | N⟩
  · exact e.compat_eMap pr
  · have h := (PlaceEnv.EMap.compat_tensRight (T.env pr) (T.A.nb N)).comp (e.compat_eMap pr)
    rw [mul_one, AC.rank_nb] at h
    exact h

end OAI.NumberTheory.BSD.ArithSys.Plus
