module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.IndependenceImpl.IndependenceImpl

/-!
# Independence, and comparison to the internal invariants
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K]

theorem BSDSpec.Abelian.independence : Independence := by
  exact IndependenceImpl.independence

theorem BSDSpec.Abelian.Points.IsAV.stable {A : Points K} (h : A.IsAV) :
    Stable A :=
  independence K _ h

namespace BSD.Common.AV

omit [NumberField K] in
theorem spec_dualTorsion (A : AV K) :
    A.spec.dualTorsion = A.dual.torsCount := by
  exact IndependenceImpl.dualTorsion A

variable [Places K]

theorem spec_period (A : AV K) :
    A.spec.period = A.period := by
  exact IndependenceImpl.period A

theorem spec_regulator (A : AV K) :
    A.spec.regulator = A.regulator := by
  exact IndependenceImpl.regulator A

theorem spec_tamagawa (A : AV K) (v : FPlace K) :
    A.spec.tamagawa v.toPrime = A.tamagawa v := by
  exact IndependenceImpl.tamagawa A v

theorem spec_shaOrder (A : AV K) :
    A.spec.shaOrder = Nat.card A.Sha := by
  exact IndependenceImpl.shaOrder A

theorem spec_B (A : AV K) :
    A.spec.B = A.B := by
  obtain ⟨x⟩ := A.spec_isAV.nonempty_arithmetic
  rw [← A.spec_isAV.stable.B x]
  exact Arithmetic.B_eq A x

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
