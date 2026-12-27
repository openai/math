module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ground

/-! # Rank of an arithmetic plate -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open Real (exp)

namespace BSD.P4.Rect

/-- Rank with any pole-adapted basis. Nominal spectator widths. -/
theorem plate_rank {C : Context} (Y : Primary) (A : Plate) (h : Here C A.face)
    (p : Nat.Primes) {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ_[p] (Y.dR p)) (m : ι → ℕ)
    (hm : ∀ i, m i ≤ Y.height ∧ b i ∈ Y.flag p (m i) ∧
      (0 < m i → Y.Silent p (m i - 1) (b.coord i))) :
    C.R.rankA.raw (𝟙 ((Backdrop.nominal C).cellZ Y A)) =
      (∑ i, (↑(m i) / C.R.b) ^ A.face.card) *
        ∏ j ∈ A.face, max (exp (A.slab j).hi - exp (A.slab j).lo) 0 := by
  exact Badge.plate_rank b m hm A h

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
