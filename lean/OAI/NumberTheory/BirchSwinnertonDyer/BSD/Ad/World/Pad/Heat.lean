module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Fire

-- Includes column heat.

/-!
# Heat API for pairs
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

variable {S : World} {I J : Span}
variable {x y : S.Pad I (Fin 2)} {K p : ℝ} {P Q : Couple S I}

theorem Node.easy (hx : x.Node) (hy : y.Node) (lx : x.Local) (ly : y.Local)
    (s : x.PairSPD y K) : Easy (x, y) := by
  exact Fire.easy hx hy lx ly s

theorem Node.diagonal (hx : x.Node) (s : x.Speed p) :
    Easy (x, x) ∧ H (x, x) ≤ 2*p^2 := by
  exact Fire.diagonal hx s

theorem H_nonneg (P : Couple S I) : 0 ≤ H P := by
  exact Fire.nonneg P

theorem Easy.reverse (h : Easy P) :
    Easy (P.2.bar, P.1.bar) ∧ H (P.2.bar, P.1.bar) = H P := by
  exact Fire.reverse h

theorem Easy.dilate (h : Easy P) (t : ℝ) :
    Easy (P.1.dilate t, P.2.dilate t) ∧ H (P.1.dilate t, P.2.dilate t) = H P := by
  exact Fire.dilate h t

theorem Easy.clip (h : Easy P) (hj : J ≤ I) :
    Easy (P.1.clip hj, P.2.clip hj) ∧ H (P.1.clip hj, P.2.clip hj) ≤ H P := by
  exact Fire.clip h hj

theorem Easy.compare (h : Easy P) (g : Easy Q) :
    Easy (P.1.low Q.1, P.2.low Q.2) ∧ Easy (P.1.high Q.1, P.2.high Q.2) ∧
    H (P.1.low Q.1, P.2.low Q.2) + H (P.1.high Q.1, P.2.high Q.2) ≤ H P + H Q := by
  exact Fire.compare h g

theorem roast_easy (h : Easy P) (n : ℕ) : Easy (roast n P) := by
  exact Fire.roast_easy h n

theorem roast_apart_le (h : Easy P) (g : Easy Q) (n : ℕ) :
    apart (roast n P) (roast n Q) ≤ apart P Q := by
  exact Fire.roast_apart_le h g n

/-- Heating rows controls column energies. -/
theorem roast_column (h : Easy P) (g : Easy Q) (a : Easy (P.1, Q.1)) (b : Easy (P.2, Q.2)) (n : ℕ) :
    Easy ((roast n P).1, (roast n Q).1) ∧ Easy ((roast n P).2, (roast n Q).2) ∧
    H ((roast n P).1, (roast n Q).1) + H ((roast n P).2, (roast n Q).2) ≤
      H (P.1, Q.1) + H (P.2, Q.2) := by
  exact Fire.roast_column h g a b n

theorem Easy.low (h : Easy P) (g : Easy Q) :
    Easy (P.1.low Q.1, P.2.low Q.2) ∧ H (P.1.low Q.1, P.2.low Q.2) ≤ H P + H Q := by
  obtain ⟨a, _, c⟩ := h.compare g
  exact ⟨a, (le_add_of_nonneg_right (H_nonneg _)).trans c⟩

theorem Easy.high (h : Easy P) (g : Easy Q) :
    Easy (P.1.high Q.1, P.2.high Q.2) ∧ H (P.1.high Q.1, P.2.high Q.2) ≤ H P + H Q := by
  obtain ⟨_, b, c⟩ := h.compare g
  exact ⟨b, (le_add_of_nonneg_left (H_nonneg _)).trans c⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
