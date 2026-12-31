module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.MirrorProduct

/-!
# Comparison defect estimates under products

The cross terms in bounding the new toll can be controlled by
the total amplified ranks at the respective scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space} {P Q : Palette S} {g : Sym} {s t : Set Wire}


lemma shortfall_add {I : Ivl S} {D : Cut S} (h : D ≤ I.hi) :
    shortfall I D + D.gap I.lo = I.rk := by
  rw [shortfall,Cut.gap_of_ge (sup_le h I.le),Cut.gap_eq,
    ← Ivl.size_hi,Ivl.size_def]
  ring

namespace Mirror

variable (M : Mirror P g s) (N : Mirror Q g t) (j : Joint g s t)

def cap (M : Mirror P g s) := P.base.rk * M.mass

theorem rank_left : (M.left .one).rk = M.cap := by
  rw [left,Ivl.rk_tensor M.pass.bare (M.pass.arr .one),Ivl.rk_smul]
  rfl

theorem cap_product : (M.product N j).cap = M.cap * N.cap := by
  unfold cap
  rw [mass_product,base_product,Ivl.rk_tensor N.bound.bare
    (j.apart M.bound.base N.bound.base).symm,mul_mul_mul_comm]

theorem left_supp : Supports (s ∪ g • s) (M.left .one) :=
  (M.bound.base.mono Set.subset_union_left).tensorI
    ((M.supp.smul g).mono Set.subset_union_right)

theorem loss_add :
    M.loss .one + M.D.gap (M.left .one).lo = M.cap := by
  rw [← rank_left]
  exact shortfall_add (M.block_le .one)



theorem lift_low : M.lift .one P.base.lo = (M.left .one).lo := M.lift_lo .one

theorem floor_product :
    ((M.product N j).left .one).lo =
      (hall P g).corect (hall Q g) (M.left .one).lo (N.left .one).lo := by
  rw [← lift_low, ← lift_low, ← lift_low, base_product, ← Ivl.corect_lo_lo]
  exact lift_product M N j (.lo _) (.lo _)

theorem loss_nonneg : 0 ≤ M.loss .one := Cut.gap_nonneg ..

theorem loss_product :
    (M.product N j).loss .one ≤
      M.loss .one * N.cap + M.cap * N.loss .one := by
  have e := (M.product N j).loss_add
  rw [cap_product,floor_product,show (M.product N j).D = _ from block_product M N j,
    Ivl.gap_rect_corect M.has N.has
      M.left_quotient.within.has_lo N.left_quotient.within.has_lo N.hall_bare
      (j.crosses.apart
        (M.hall_supp.prod (M.both.prod M.left_supp.loK))
        (N.hall_supp.prod (N.both.prod N.left_supp.loK))).symm,
    ← M.loss_add, ← N.loss_add] at e
  rw [← M.loss_add, ← N.loss_add]
  linarith only [e,mul_nonneg M.loss_nonneg N.loss_nonneg]

theorem lift_support {X} (hx : P.base.Has X) (sx : Supports s X) :
    Supports (s ∪ g • s) (M.lift .one X) ∧ Supports (s ∪ g • s) (g • M.lift .one X) := by
  constructor
  · rw [lift_one _ hx]
    exact (M.bound.base.mono Set.subset_union_left).corectK
      ((M.bound.base.smul g).mono Set.subset_union_right)
      (sx.mono Set.subset_union_left)
      ((M.supp.loK.smul g).mono Set.subset_union_right)
  · rw [twin_lift _ hx]
    exact (M.bound.base.mono Set.subset_union_left).corectK
      ((M.bound.base.smul g).mono Set.subset_union_right)
      (M.supp.loK.mono Set.subset_union_left)
      ((sx.smul g).mono Set.subset_union_right)

theorem bracket {X} (x : Gen P .one X) :
    M.D.gap (g • M.lift .one X) ≤ M.cap := by
  have d : M.D ≤ (g • M.left .one).hi :=
    M.has.2.trans_eq M.right_quotient.hi_eq.symm
  have t := (M.has_lift x.has).smul g
  refine (Cut.gap_mono d t.1).trans ?_
  rw [← Ivl.rk_eq_gap,Ivl.rk_smul,rank_left]

private theorem gap_sup_bound (x y z : Cut S) : (x ⊔ y).gap z ≤ x.gap z + y.gap z := by
  simpa using Cut.gap_sup x z y z

theorem toll_product {X Y} (x : Gen P .one X) (y : Gen Q .one Y) :
    (M.product N j).toll .one (P.base.corect Q.base X Y) ≤
      M.toll .one X * N.cap + M.cap * N.toll .one Y := by
  obtain ⟨sx,sx'⟩ := M.lift_support x.has (M.bound.gen x)
  obtain ⟨sy,sy'⟩ := N.lift_support y.has (N.bound.gen y)
  have hx := M.left_quotient.within.has (M.has_lift x.has)
  have hy := N.left_quotient.within.has (N.has_lift y.has)
  have hx' := M.right_quotient.within.has ((M.has_lift x.has).smul g)
  have hy' := N.right_quotient.within.has ((N.has_lift y.has).smul g)
  have sep {X Y X' Y' : Cut S}
      (a : Supports (s ∪ g • s) X) (b : Supports (t ∪ g • t) Y)
      (c : Supports (s ∪ g • s) X') (d : Supports (t ∪ g • t) Y') :
      Apart (hall Q g,Y,Y') (hall P g,X,X') :=
    (j.crosses.apart
      (M.hall_supp.prod (a.prod c))
      (N.hall_supp.prod (b.prod d))).symm
  rw [toll,defect,block_product,lift_product _ _ _ x y,Cut.smul_corect,
    M.hall_smul,N.hall_smul,
    Ivl.rect_inf_corect M.has N.has hx hy N.hall_bare (sep M.both N.both sx sy)]
  apply (gap_sup_bound ..).trans
  rw [Ivl.gap_rect_corect (M.has.inf hx) N.has hx' hy' N.hall_bare
      (sep (M.both.infK sx) N.both sx' sy'),
    Ivl.gap_rect_corect M.has (N.has.inf hy) hx' hy' N.hall_bare
      (sep M.both (N.both.infK sy) sx' sy')]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (N.bracket y) (Cut.gap_nonneg ..))
    (mul_le_mul_of_nonneg_right (M.bracket x) (Cut.gap_nonneg ..))

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
