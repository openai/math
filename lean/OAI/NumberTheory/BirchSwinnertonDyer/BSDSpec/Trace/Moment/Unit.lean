module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.UnitImpl.UnitImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar Filter

theorem elliptic (A : Points ℚ) (hA : A.IsAV) (hd : A.dim = 1) :
    A.homDim A = 1 ∧ A.tau = 1 := by
  exact UnitImpl.elliptic A hA hd

theorem isogenous_Q (A B : Points ℚ) (hA : A.IsAV) (hB : B.IsAV)
    (h : ∀ᶠ v in cofinite, tones A.euler v 1 = tones B.euler v 1) :
    A.Isogenous B := by
  exact UnitImpl.isogenous_Q A B hA hB h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
