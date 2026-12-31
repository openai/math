module

public import OAI.NumberTheory.Langlands.Search.Fare
public import OAI.NumberTheory.Langlands.Search.Ignite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Fuel
import OAI.NumberTheory.Langlands.Prism.JBill
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Driving price and heat -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Search _root_.MeasureTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private lemma fare {D : Degree L} {f : Score L} {c : ℝ}
    (hd : D.Neutral) (hf : f.InRange 0 1)
    (hp : ∀ t, -D (f.ge t) ≤ ↑(rk (f.ge t) * c)) :
    -D.lovasz f ≤ ↑(f.mean * c) := by
  rw [EReal.neg_le, ← EReal.coe_neg, ← mul_neg, ← Score.pair_constant,
    Score.pair_comm, ← Score.lovasz_degree (Score.bounded_constant _).l2.l1
      ((Score.bounded_constant _).l2.pairable hf.bounded.l2), Score.degree_constant]
  refine eIntegral_mono fun t => ?_
  rw [hd.layer_eq, Degree.layer, Degree.flat_apply]
  split
  · rename_i ht
    rw [hf.ge_eq_top ht, hd.2, Degree.flat_apply]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  · rw [sub_zero, neg_mul, mul_comm, EReal.coe_neg, ← EReal.neg_le]
    exact hp t

variable {Z : Type} [Lattice Z] [Ranked Z] [BT Z]
    {o : Z} {α ε : ℝ}

private lemma sqGap_box {x y : Z} (ha : 0 ≤ α)
    (hx : x ≤ shift o α) (hy : shift o 0 ≤ y) (h : gap x y ≤ α * (ε ^ 2 / 4)) :
    sqGap x y ≤ (α * ε) ^ 2 / 2 := by
  rw [shift_zero] at hy
  refine (sqGap_le_shift x y ha).trans ?_
  rw [sqGap_of_le (hx.trans (shift_mono_left _ hy)), zero_add]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

public lemma Search.Heat.of_gap [RankCC Z] (P : Prism L o) (ha : 0 < α) (he : 0 < ε)
    {f g : Score L} (hf : f.InRange 0 1) (hg : g.InRange 0 1)
    (h : let x := P.send (f.scale α)
         let y := P.send (g.scale α)
         gap y x ≤ α * (ε ^ 2 / 4) ∧ gap x y ≤ α * (ε ^ 2 / 4)) :
    Heat P α ε f g := by
  refine ⟨hf.bounded,hg.bounded,ha,le_of_sq_le_sq ?_ (by positivity)⟩
  have hx := P.send_mem (hf.scale ha.le)
  have hy := P.send_mem (hg.scale ha.le)
  rw [mul_zero, mul_one] at hx hy
  rw [d₂_sq]
  exact (add_le_add (sqGap_box ha.le hx.2 hy.1 h.2)
    (sqGap_box ha.le hy.2 hx.1 h.1)).trans_eq (add_halves _)

namespace ArithmeticIntersections.First.Machine

variable {o : OrdFrame} {T : PlaceTower} (M : Machine o T) {X : o.plan.rows}
    {S : Type} [CompleteLattice S] [Ranked S] [CutOK S] {Λ : ℝ}
    {H : Score (Sb (M.gen X)) → Score S} {E : Degree S}

local notation "L₀" => Sb (M.gen X)
local notation "β" => Real.sqrt (den L₀) * Λ

public theorem drive (r : ThresholdRule)
    (c : BasicCompartment Λ ((M.ar 0).degree X) E H)
    (p : ∀ k, ∃ bonus, WithBonus (fun u => -E u)
        (fun v : FinPlace (T.K k) => v.toPlace.weight) bonus ∧
      ∀ v, ∃ P : (M.ar k).Room (M.shift k) v X, ∀ α ε f g,
        Heat P.prism α (β * ε) f g → PaidBy (bonus v) α ε (H f) (H g)) :
    M.Motor Λ H (fun u => -E u) where
  pos := c.pos
  rank := c.den_pos
  budget {f a t} hf _ hp ht := by
    refine c.fare r hf.bounded ((fare c.source hf hp).trans (EReal.coe_le_coe ?_))
    have hd : 0 < den L₀ := c.den_pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hd.le)
    rw [← mul_assoc, mul_div_cancel₀ _ hd.ne']
  pay_error k ε he := by
    have he' : 0 < β * ε := mul_pos (mul_pos (Real.sqrt_pos.mpr c.den_pos) c.pos) he
    refine ⟨_, div_pos (sq_pos_of_pos he') (by norm_num : (0:ℝ)<4),
      fun s α goal b ha ht hw => ?_⟩
    choose f g hf hg hgoal hm using hw
    obtain ⟨_,hb,hp⟩ := p k
    refine hb.canPay s α f g (fun v => v.val.toPlace.weight_pos.le) (fun v => (ha v).le)
      ht hgoal (fun v => ?_)
    obtain ⟨P,hP⟩ := hp v
    exact hP _ _ _ _ (Heat.of_gap P.prism (ha v) he' (hf v) (hg v) (hm v P))

end ArithmeticIntersections.First.Machine
end OAI.NumberTheory.Langlands
