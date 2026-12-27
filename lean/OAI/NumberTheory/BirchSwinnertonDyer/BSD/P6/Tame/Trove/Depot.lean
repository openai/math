module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Customs

/-!
# First twist: wholesome classes

The extension classes constructed from tiles, at the first
twist and at tiles with order divisible by two distinct primes,
belong to a submodule from K satisfying BK. More precisely,
`wholesome_bk` gives the Bloch–Kato condition for every mark aligned
with a class in this submodule.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove

open Common Plate Esis Spray Garden Polar

/-- The sustainable source: basin image of the span
of K-classes with integrity certificates. -/
noncomputable def wholesome (E : EC ℚ) :
    Submodule ℚ ((Cord.unit meshQ).Ext (E.qp.cordOne.twist 2)) := by
  exact nutritious E

variable {E : EC ℚ}

theorem wholesome_proffer {D : ℕ} [Tall D] {ι : Type} [Fintype ι]
    (φ : PoseD D E) {P : ι → Tile D} {Q : Tile D}
    (hp : ∀ i, Color (P i)) (hq : Color Q) :
    Octave.proffer φ 0 P Q ∈ wholesome E := by
  exact nutritious_proffer φ hp hq

theorem wholesome_bk {ξ s} (h : ξ ∈ wholesome E)
    (k : (E.coordinates 1).Aligned ξ s) : s.BK := by
  exact nutritious_bk h k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
