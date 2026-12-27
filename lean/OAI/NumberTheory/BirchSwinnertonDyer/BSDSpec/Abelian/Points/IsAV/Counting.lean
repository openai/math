module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone

import OAI.NumberTheory.BirchSwinnertonDyer.CountingImpl

/-! # Counting API -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV

variable {K : Type} [Field K] [NumberField K] {A : Points K}

theorem counted (h : A.IsAV) : A.Counted := by
  exact CountingImpl.counted h

theorem normalized_pos (h : A.IsAV) (v) {j : ℕ} (hj : 0 < j) :
    0 < A.normalized v j := by
  exact CountingImpl.normalized_pos h v hj

theorem normalized_one (h : A.IsAV) (v) :
    (A.normalized v 1 : ℂ) = (A.euler v).eval (1 / (q v : ℂ)) := by
  exact CountingImpl.normalized_one h v

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV
