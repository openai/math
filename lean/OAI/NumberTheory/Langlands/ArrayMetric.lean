module

public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.CutsGap

/-! Rank-metric Lipschitz bounds on arrays. -/

public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Packet
variable {a b : Mat}

namespace RawPP.Length

variable {S : PP Mat} {G : Type} [AddCommGroup G] (l : S.Length G)

theorem gap_cols (b) (p p' : S.pred a) :
    l.gap (S.cols b p) (S.cols b p') = Fintype.card (Idx b) • l.gap p p' := by
  rw [gap, gap, ← S.cols_inf, l.cols, l.cols, smul_sub]

theorem gap_rows (b) (p p' : S.pred a) :
    l.gap (S.rows b p) (S.rows b p') = Fintype.card (Idx b) • l.gap p p' := by
  rw [gap, gap, ← S.rows_inf, l.rows, l.rows, smul_sub]

theorem dist_cols (b) (p p' : S.pred a) :
    l.dist (S.cols b p) (S.cols b p') = Fintype.card (Idx b) • l.dist p p' := by
  rw [dist, dist, ← S.cols_sup, ← S.cols_inf, l.cols, l.cols, smul_sub]

theorem dist_rows (b) (p p' : S.pred a) :
    l.dist (S.rows b p) (S.rows b p') = Fintype.card (Idx b) • l.dist p p' := by
  rw [dist, dist, ← S.rows_sup, ← S.rows_inf, l.rows, l.rows, smul_sub]

variable {l} [PartialOrder G] [IsOrderedAddMonoid G]
  (p p' : S.pred a) (q q' : S.pred b)

theorem Mono.gap_rect (h : l.Mono) :
    l.gap (S.rect p q) (S.rect p' q') ≤
      Fintype.card (Idx b) • l.gap p p' + Fintype.card (Idx a) • l.gap q q' := by
  rw [← l.gap_cols, ← l.gap_rows]
  exact h.gap_inf ..

theorem Mono.gap_corect (h : l.Mono) :
    l.gap (S.corect p q) (S.corect p' q') ≤
      Fintype.card (Idx b) • l.gap p p' + Fintype.card (Idx a) • l.gap q q' := by
  rw [← l.gap_cols, ← l.gap_rows]
  exact h.gap_sup ..

theorem Mono.dist_rect (h : l.Mono) :
    l.dist (S.rect p q) (S.rect p' q') ≤
      Fintype.card (Idx b) • l.dist p p' + Fintype.card (Idx a) • l.dist q q' := by
  rw [← l.dist_cols, ← l.dist_rows]
  exact h.dist_inf ..

theorem Mono.dist_corect (h : l.Mono) :
    l.dist (S.corect p q) (S.corect p' q') ≤
      Fintype.card (Idx b) • l.dist p p' + Fintype.card (Idx a) • l.dist q q' := by
  rw [← l.dist_cols, ← l.dist_rows]
  exact h.dist_sup ..

end RawPP.Length

namespace RankPP

variable (S : RankPP Mat)

theorem gap_cols (b) (p p' : S.pred a) :
    gap (S.cols b p) (S.cols b p') = Fintype.card (Idx b) * gap p p' := by
  rw [S.gap_eq, S.gap_eq, S.len.gap_cols, nsmul_eq_mul]

theorem dist_cols (b) (p p' : S.pred a) :
    dist (S.cols b p) (S.cols b p') = Fintype.card (Idx b) * dist p p' := by
  rw [S.dist_eq, S.dist_eq, S.len.dist_cols, nsmul_eq_mul]

theorem lipschitz_cols (b) :
    LipschitzWith (Fintype.card (Idx b)) (S.cols (a := a) b) :=
  LipschitzWith.of_dist_le_mul fun p q => by rw [S.dist_cols, NNReal.coe_natCast]

theorem gap_rows (b) (p p' : S.pred a) :
    gap (S.rows b p) (S.rows b p') = Fintype.card (Idx b) * gap p p' := by
  rw [S.gap_eq, S.gap_eq, S.len.gap_rows, nsmul_eq_mul]

theorem dist_rows (b) (p p' : S.pred a) :
    dist (S.rows b p) (S.rows b p') = Fintype.card (Idx b) * dist p p' := by
  rw [S.dist_eq, S.dist_eq, S.len.dist_rows, nsmul_eq_mul]

theorem lipschitz_rows (b) :
    LipschitzWith (Fintype.card (Idx b)) (S.rows (b := a) b) :=
  LipschitzWith.of_dist_le_mul fun p q => by rw [S.dist_rows, NNReal.coe_natCast]


variable (p p' : S.pred a) (q q' : S.pred b)

theorem gap_rect :
    gap (S.rect p q) (S.rect p' q') ≤
      Fintype.card (Idx b) * gap p p' + Fintype.card (Idx a) * gap q q' := by
  simpa only [S.gap_eq, nsmul_eq_mul] using S.mono.gap_rect p p' q q'

theorem dist_rect :
    dist (S.rect p q) (S.rect p' q') ≤
      Fintype.card (Idx b) * dist p p' + Fintype.card (Idx a) * dist q q' := by
  simpa only [S.dist_eq, nsmul_eq_mul] using S.mono.dist_rect p p' q q'

theorem lipschitz_rect (a b) :
    LipschitzWith (Fintype.card (Idx b) + Fintype.card (Idx a))
      (fun x : S.pred a × S.pred b => S.rect x.1 x.2) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Prod.dist_eq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_natCast, add_mul]
    exact (S.dist_rect ..).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)))

theorem gap_corect :
    gap (S.corect p q) (S.corect p' q') ≤
      Fintype.card (Idx b) * gap p p' + Fintype.card (Idx a) * gap q q' := by
  simpa only [S.gap_eq, nsmul_eq_mul] using S.mono.gap_corect p p' q q'

theorem dist_corect :
    dist (S.corect p q) (S.corect p' q') ≤
      Fintype.card (Idx b) * dist p p' + Fintype.card (Idx a) * dist q q' := by
  simpa only [S.dist_eq, nsmul_eq_mul] using S.mono.dist_corect p p' q q'

theorem lipschitz_corect (a b) :
    LipschitzWith (Fintype.card (Idx b) + Fintype.card (Idx a))
      (fun x : S.pred a × S.pred b => S.corect x.1 x.2) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Prod.dist_eq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_natCast, add_mul]
    exact (S.dist_corect ..).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)))

end RankPP
end OAI.NumberTheory.Langlands
