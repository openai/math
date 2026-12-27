module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Impl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer

/-- Tag layer substitution theorem. -/
public theorem eventually_exists {k : ℕ} (step : Step k) {a : ℚ} (ha : 0 < a) (ha' : a < 1)
    {t : ℕ} (ht : 2^20 ≤ t) (tp : t.isPowerOfTwo) : Claim k a t := by
  exact proveClaim step ha ha' ht tp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
