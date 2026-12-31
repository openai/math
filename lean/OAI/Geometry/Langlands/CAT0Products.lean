module

public import OAI.NumberTheory.Langlands.CAT0Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.LinearCombination

/-!
# CAT(0) products
-/

public section

open WithLp

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

variable {X Y : Type*}

section
variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

lemma dist_sq_prodLp (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [prod_dist_eq_add (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  norm_cast
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma dist_sq_toLp (x y : X × Y) :
    dist (toLp 2 x) (toLp 2 y) ^ 2 = dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 :=
  dist_sq_prodLp _ _

variable [CAT0 X] [CAT0 Y]

private lemma comparison (x y : WithLp 2 (X × Y)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsComparisonPoint x y t
      (toLp 2 (interp x.fst y.fst t, interp x.snd y.snd t)) := by
  intro z
  simp only [dist_sq_prodLp]
  change dist (interp x.fst y.fst t) z.fst ^ 2 + dist (interp x.snd y.snd t) z.snd ^ 2 ≤ _
  linear_combination dist_interp_sq_le x.fst y.fst z.fst ht ht'
    + dist_interp_sq_le x.snd y.snd z.snd ht ht'

instance : CAT0 (WithLp 2 (X × Y)) where
  comparison x y t ht ht' := ⟨_, comparison x y t ht ht'⟩

end

variable [MetricSpace X] [MetricSpace Y] [CAT0 X] [CAT0 Y]

lemma interp_prodLp (x y : WithLp 2 (X × Y)) (t : ℝ) :
    interp x y t = toLp 2 (interp x.fst y.fst t, interp x.snd y.snd t) := by
  rw [← interp_clamp, ← interp_clamp x.fst, ← interp_clamp x.snd]
  have h := le_max_left 0 (min t 1)
  have h' := max_le zero_le_one (min_le_right t 1)
  exact ((comparison x y _ h h').eq h h').symm

lemma interp_toLp (x y : X × Y) (t : ℝ) :
    interp (toLp 2 x) (toLp 2 y) t = toLp 2 (interp x.1 y.1 t, interp x.2 y.2 t) :=
  interp_prodLp _ _ _

end OAI.Geometry.Langlands
