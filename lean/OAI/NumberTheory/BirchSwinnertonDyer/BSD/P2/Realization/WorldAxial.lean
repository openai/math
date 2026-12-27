module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Axial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

public section

variable (R : Realization) [R.World]

theorem axial_laws : R.AxialLaws := by
  exact R.world_heavy.axial

/-- Subgroup (after saturation) on the reference rectangle with finite
coefficients: invariant under axial permutations fixing some countable
set pointwise. -/
theorem axial_countable {M : Type} [AddCommGroup M] [Finite M]
    (H : Subobject (R.q.up.W M))
    (hle : H ≤ (R.rect Box.base).up.group R.q.up M) :
    ∃ T : Set ℝ, T.Countable ∧ R.AxiallyOver T H :=
  R.axial_laws.countable H hle

/-- If invariant in this sense, have an extension working over the
free region. -/
theorem axial_extend {T : Set ℝ} (hT : T.Countable) {M : Type} [AddCommGroup M] [Finite M]
    (H : Subobject (R.q.up.W M))
    (hle : H ≤ (R.rect Box.base).up.group R.q.up M)
    (hinv : R.AxiallyOver T H) :
    ∃ E, R.Extension T H E :=
  R.axial_laws.extend hT H hle hinv

end

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
