module

public import OAI.NumberTheory.Langlands.EN.PrintWorld.OK.WorldPrintLaw
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.PosReal.ScaleEReal
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.EN.AugCost

/-! # Cost compatibility and preservation of minimizers -/

public section

namespace OAI.NumberTheory.Langlands.EN.PrintWorld.OK

variable {K : LabelKit} {V : Type} {C : Ac} [Tensor C] [Rows C]
variable {W : World K V} {D : LMS.ArithSetup C V} {F : SGFun K.groupoid (Row.core C)} {t}
    {P : PrintWorld W D F t}
    [IsCone W.gen] (h : P.OK)
    {S : RefSpec V} {A : Lab K}

include h

section
variable [D.G.Cone]

theorem J (p) (x : State W.gen A) (y : State (W.geo p) A) :
    (D.sunMap _ p).J (P.gen x) (P.site p y) = t.val * (W.sunAt p).J x y :=
  ((W.sunAt p).atLab A).J_of_dist_sq _ P.gen.app (P.site p).app _
    (P.gen.map_zero A) (P.gen.similar A) ((P.site p).similar A)
    (h.site_sun p) ..

theorem cost (z : W.Refs S A) (x : State W.gen A) :
    D.cost S (P.refs z) (P.gen x) = ↑t.val * W.cost S z x := by
  unfold LMS.ArithSetup.cost World.cost augCost lossSum
  rw [h.height, EReal.mul_sub_of_nonneg_of_ne_top t.scale_nonneg (EReal.coe_ne_top _),
    ← EReal.coe_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold refs
  rw [h.J, mul_left_comm]

end

theorem map_min (hd : D.Good) (hs : S.Valid W.wt) (z : W.Refs S A)
    (hmem : D.minimizer S (P.refs z) ∈ Set.range P.gen.app) :
    P.gen (W.minimizer S z) = D.minimizer S (P.refs z) := by
  have := hd.cone
  obtain ⟨x, hx⟩ := hmem
  have hh : IsHN (D.cost S (P.refs z)) (P.gen x) := by
    rw [hx]
    exact (hd.goodHeight (h.neutral A)).isHN_aug (by rwa [h.wt]) _
  have hw : IsHN (W.cost S z) x := by
    constructor
    · intro y
      have e := hh.support (P.gen y)
      rwa [h.cost, P.gen.pairing_map, ← mul_neg, EReal.coe_mul, t.scale_le] at e
    · have e := hh.value
      rwa [h.cost, P.gen.norm_sq, ← mul_neg, EReal.coe_mul, t.scale_inj] at e
  rw [World.minimizer, hw.hn_eq, hx]

end OAI.NumberTheory.Langlands.EN.PrintWorld.OK
