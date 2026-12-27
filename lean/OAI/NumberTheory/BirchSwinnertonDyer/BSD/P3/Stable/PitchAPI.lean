module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Draft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Canvas.Canvas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Keel.Keel

/-!
# Late string joins
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
variable {ι G : Type} [LinearOrder ι] [Group G] {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}

/-- From any source with pitched windows to any target. -/
theorem exists_drift (A B : Sample b.Valid) (C : Cloth A.block) (hp : C.HasPitch)
    (large : C.Large bw) (short : C.Short ℓ) (under : C.Under A.test.val) :
    ∃ η > 0, ∀ L, ∃ j : Join A B, Drift ℓ bw C.radius C.height η L j := by
  exact Canvas.drift A B C hp large short under

/-- For any firm source, persistent self-transfer. -/
theorem exists_convoy (A : Sample b.Valid) (firm : A.test.val.Firm ℓ bw) :
    Nonempty (Convoy A ℓ bw) := by
  exact Keel.convoy A firm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
