module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Reading optimal scores

A request's score compares directly with the profit, the error bounded
by the quadratic bonus times squared mass. Thus the book score determines
the profit for any syntactic tilt, by sending this bonus to zero.

At the modified rate given by tangency, the request itself is an upper
level of the tilted slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} [W.Complete] {A : C}

namespace Pricing

variable {P : Pricing S W} {p : W.pred A}

/-- Net at a rational point. -/
theorem Rational.net (hp : P.Rational p) (x : S.sym A) (J : CutTilt (W.pred A)) (t : ℝ) :
    (P.tilt x J).net t p = ↑(P.pay x p + J.bonus p - t * rk p) := by
  rw [Degree.net, tilt, Degree.add_apply, CutTilt.degree_apply, EReal.coe_sub,
    EReal.coe_add, hp.coe_pay]

theorem Rational.le_profit (hp : P.Rational p) (x : S.sym A)
    (J : CutTilt (W.pred A)) (t : ℝ) :
    P.pay x p + J.bonus p - t * rk p ≤ (P.tilt x J).profit t := by
  rw [← EReal.coe_le_coe_iff, ← hp.net]
  exact Degree.net_le_profit ..

theorem profit_eq (P : Pricing S W) (x : S.sym A) (J : CutTilt (W.pred A)) (t : ℝ) :
    let D := P.tilt x J
    let z := D.hn.ge t
    D.profit t = P.pay x z + J.bonus z - t * rk z := by
  rw [← EReal.coe_eq_coe_iff, ← (P.rational_hn_ge x J t).net]
  exact (Degree.net_hn_ge ..).symm

theorem Rational.offer_le (hp : P.Rational p) (b : Bid S A)
    (J : CutTilt (W.pred A)) :
    P.offer b J p ≤ (P.tilt b.label J).profit b.rate + b.bonus * W.mass A ^ 2 := by
  calc
    _ = (P.pay b.label p + J.bonus p - b.rate * rk p) + b.bonus * rk p ^ 2 := by
      unfold offer Bid.rent; ring
    _ ≤ _ := add_le_add (hp.le_profit ..) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rk_nonneg _) (W.rk_le_mass _) _) b.positive.le)

end Pricing

namespace Book

variable {T : Trial S I W} {B : Book T}

theorem score_le (B : Book T) (q : Ask S I A) :
    B.score q.query ≤ (T.price.tilt q.bid.label (B.tilt q)).profit q.bid.rate +
      q.bid.bonus * W.mass A ^ 2 :=
  (B.rat q).offer_le _ _

theorem Best.le_score (h : B.Best) (q : Ask S I A) :
    (T.price.tilt q.bid.label (B.tilt q)).profit q.bid.rate ≤ B.score q.query := by
  refine le_trans ?_ (h q _ (T.hn_mem q.bid.label _ (B.uses q) q.bid.rate))
  rw [T.price.profit_eq]
  unfold Pricing.offer Bid.rent
  linarith only [mul_nonneg q.bid.positive.le (sq_nonneg
    (rk ((T.price.tilt q.bid.label (B.tilt q)).hn.ge q.bid.rate)))]

/-- Upper-bound a profit by testing score upper bounds for requests of
the appropriate tilt form. -/
theorem Best.test_profit (h : B.Best) (x : S.sym A) (J : CutTilt (Ref S I A)) (t c k : ℝ)
    (test : ∀ q : Ask S I A, q.bid.label = x → q.refs = J → q.bid.rate = t →
      B.score q.query ≤ c + q.bid.bonus * k) :
    (T.price.tilt x (J.refMap B.read)).profit t ≤ c := by
  have aux (b : ℝ) (hb : 0 < b) :
      (T.price.tilt x (J.refMap B.read)).profit t ≤ c + b * k := by
    obtain ⟨q, he, hj⟩ := Ask.exists_request (S := S) ⟨x, t, b, hb⟩ J
    have ha := (h.le_score q).trans (test q (by rw [he]) hj (by rw [he]))
    rw [tilt, he, hj] at ha
    exact ha
  have hc : Continuous (fun b => c + b * k) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have tend := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [zero_mul, add_zero] using
    ge_of_tendsto tend (Filter.mem_of_superset self_mem_nhdsWithin aux)

variable {V : WireSys C} [V.Complete] {T' : Trial S I V} {B' : Book T'}

theorem Best.profit_le_of_score (h : B.Best) (hscore : B.score ≤ B'.score)
    (x : S.sym A) (J : CutTilt (Ref S I A)) (t : ℝ) :
    (T.price.tilt x (J.refMap B.read)).profit t ≤
      (T'.price.tilt x (J.refMap B'.read)).profit t := by
  apply h.test_profit _ _ _ _ (V.mass A ^ 2)
  intro q hx hj ht
  rw [← hx, ← hj, ← ht]
  exact (hscore _).trans (B'.score_le q)

theorem Best.eq_profit (h : B.Best) (h' : B'.Best) (hscore : B.score = B'.score)
    (x : S.sym A) (J : CutTilt (Ref S I A)) :
    (T.price.tilt x (J.refMap B.read)).profit =
      (T'.price.tilt x (J.refMap B'.read)).profit :=
  funext fun t => (h.profit_le_of_score hscore.le x J t).antisymm
    (h'.profit_le_of_score hscore.ge x J t)

private theorem tangent_aux {b r x u v p q : ℝ}
    (hb : 0 < b) (he : r = x - 2*b*u)
    (hle : q + (b*v^2 - x*v) ≤ p + (b*u^2 - x*u))
    (hge : p - r*u ≤ q - r*v) :
    u = v ∧ p - r*u = q - r*v := by
  subst r
  have he : u = v := by
    by_contra h
    linarith only [hle, hge, mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
  subst u
  constructor
  · rfl
  · linarith

/-- Requested cuts are prefix cuts for their own syntactic tilts. -/
theorem Best.get_eq_ge (h : B.Best) (q : Ask S I A) :
    ∃ t : ℝ, B.get q = (T.price.tilt q.bid.label (B.tilt q)).hn.ge t := by
  let D := T.price.tilt q.bid.label (B.tilt q)
  let t := q.bid.rate - 2 * q.bid.bonus * rk (B.get q)
  let z := D.hn.ge t
  have hle := h q z (T.hn_mem _ _ (B.uses q) t)
  rw [B.score_query, Pricing.offer, Pricing.offer,
    ← add_assoc, ← add_assoc _ ((B.tilt q).bonus (B.get q))] at hle
  have hge := (B.rat q).le_profit q.bid.label (B.tilt q) t
  rw [T.price.profit_eq] at hge
  obtain ⟨hr, he⟩ := tangent_aux (r := t) q.bid.positive rfl hle hge
  have opt : D.IsOpt t (B.get q) := by
    rw [Degree.IsOpt]
    unfold D
    rw [(B.rat q).net, he, T.price.profit_eq]
  exact ⟨t, eq_of_le_of_rk_ge opt.le_hn_ge hr.ge⟩

end Book
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
