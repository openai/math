module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub.Purse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
import OAI.NumberTheory.Langlands.GradeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place

/-!
# Cutting out one slab

We form cuts on a grade, intersecting with the high part then
projecting modulo a higher part. This advances a bankable sheet,
and degree covers the expected difference.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub

open CategoryTheory.Langlands

open scoped Ac
open Arith

variable {O : Arith} (h : Hub O) (P : h.R.Bundle)
  {A : O.B} (s : Slab)

private def ι (r : EReal) : Mor (P.high r).gen P.gen :=
  (P.hn.geE r).incl

private def π : Mor (P.high s.a).gen (P.grade s).gen :=
  ((P.high s.a).hn.geE s.b).proj

private theorem monic (r : EReal) : (h.ι P r).Monic :=
  (P.hn.geE r).incl_monic

private theorem epic : (h.π P s).Epic :=
  ((P.high s.a).hn.geE s.b).proj_epic

/-- Operation on cuts going to one slope grade. -/
public def harvest (p : h.Cut P.gen A) : h.Cut (P.grade s).gen A :=
  Tile.send h.F (h.π P s) (Tile.back h.F (h.ι P s.a) p)

private theorem range (r : EReal) :
    ((h.ι P r) ▷ₐ h.F A).range = h.high P A r := rfl

private theorem push_kernel :
    (h.ι P s.a).push (h.π P s).ker = P.hn.geE s.b := by
  rw [π, Sb.ker_proj, P.hn_high, P.map_highι, ι, Mor.push_pull, Sb.range_incl]
  exact inf_eq_left.mpr (P.hn.geE_antitone s.le)

private theorem image_kernel :
    Tile.send h.F (h.ι P s.a) (Tile.back h.F (h.π P s) ⊥) =
      h.high P A s.b := by
  rw [Tile.back_bot, high, ← h.push_kernel P s, (tRight_exact _).sub_push,
    (tRight_exact _).sub_ker]
  rfl

variable (p : h.Cut P.gen A)

private theorem section_a :
    Tile.send h.F (h.ι P s.a) (Tile.back h.F (h.ι P s.a) p) =
      p ⊓ h.high P A s.a := by
  rw [Tile.send_back, range]

private theorem section_b :
    Tile.send h.F (h.ι P s.a)
      (Tile.back h.F (h.ι P s.a) p ⊓ Tile.back h.F (h.π P s) ⊥) =
      p ⊓ h.high P A s.b := by
  rw [inf_comm, Tile.send_inf_back, image_kernel, inf_comm]

public theorem harvest_rank : rk (h.harvest P s p) = h.cells P s p := by
  rw [cells, Slab.diff, tail, tail, ← h.section_a P s p, ← h.section_b P s p,
    Tile.rk_send _ (h.monic P s.a), Tile.rk_send _ (h.monic P s.a)]
  exact eq_sub_of_add_eq (Tile.send_rank ..)

private theorem d_send (r : EReal) (q : h.Cut (P.high r).gen A) :
    h.d P (Tile.send h.F (h.ι P r) q) = h.d (P.high r) q :=
  ((P.rational_geE r).ses.right (h.m.bundle A)).d_push q

private theorem π_integral :
    (h.obj (P.high s.a) A).Integral (h.obj (P.grade s) A) ((h.π P s) ▷ₐ h.F A) :=
  (((P.high s.a).rational_geE s.b).ses.right (h.m.bundle A)).integral_out

private theorem partial_rat (hp : h.Rat P p) (r : EReal) :
    h.Rat P (p ⊓ h.high P A r) := by
  have ki : (h.obj (P.high r) A).Integral (h.obj P A) ((h.ι P r) ▷ₐ h.F A) :=
    ((P.rational_geE r).ses.right (h.m.bundle A)).integral_in
  rw [← range, ← Mor.push_pull]
  obtain ⟨i, e⟩ := ki
  rw [← e]
  exact Bundle.d_ne_bot.mpr (((Bundle.d_ne_bot.mp hp).pull _ i).push _ i)

private theorem reward (q : h.Cut (P.high s.a).gen A) :
    h.d (P.high s.a) q ≤ h.d (P.grade s) (Tile.send h.F (h.π P s) q) +
      h.d (P.high s.a) (q ⊓ Tile.back h.F (h.π P s) ⊥) := by
  have e := (h.π_integral P (A := A) s).exchange q ⊥
  rw [Bundle.d_bot, add_zero, sup_bot_eq] at e
  exact e

public theorem harvest_d (hp : h.Rat P p) :
    ↑(s.diff (h.partialValue P p)) ≤ h.d (P.grade s) (h.harvest P s p) := by
  apply EReal.addLECancellable_coe (h.partialValue P p s.b)
  rw [add_comm _ (h.d _ _), ← EReal.coe_add, Slab.diff, add_sub_cancel,
    partialValue, partialValue, coe_d (h.partial_rat P p hp _), coe_d (h.partial_rat P p hp _),
    ← h.section_a P s p, ← h.section_b P s p, d_send, d_send]
  exact h.reward P s _

variable {h P} {I : O.B → Type} {x : Run I} {f : Tile.Sheet h.F I P.gen}

public theorem harvest_step (hf : h.Bankable P x f) :
    Tile.Advances h.F x.plan f (h.harvest P s) ∧
      Reach x h (fun i => h.harvest P s (f i)) := by
  have hr : Tile.FitsRange f x.plan (h.ι P s.a) := by
    intro B
    rw [Tile.send, Mor.push_top, range]
    exact hf.fits B s.a
  have hm := h.monic P s.a
  have he := h.epic P s
  have hk : Tile.FitsKernel (fun i => Tile.back h.F (h.ι P s.a) (f i)) x.plan (h.π P s) := by
    intro B
    rw [Tile.fits_back_iff hm, image_kernel]
    exact hf.fits B s.b
  have adv := Tile.advances_back hf.reach.good hm hr
  exact ⟨adv.seq (Tile.advances_send adv.good he hk), (hf.reach.back _ hm hr).send _ he hk⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub

/-! ### Paying for one slab, and completing the cash proof -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable [DeviationAPI] {O : Arith}

namespace Hub

variable {I : O.B → Type} {x : Run I} {h : Hub O}
  {P : h.R.Bundle} {f : Tile.Sheet h.F I P.gen}

omit [DeviationAPI] in
private theorem move (Q : h.R.Bundle) (v : h.R.Place) (a : ℝ) {A : O.B}
    (p : h.Cut Q.gen A) :
    h.d (Q.shift v a) p = h.d Q p + ↑(rk p * (v.weight * a)) := by
  have e : (h.obj (Q.shift v a) A).form = ((h.obj Q A).shift v a).form := by
    unfold obj
    rw [← Bundle.tensor_form, ← Bundle.shift_form, Form.shift_tensor, Bundle.tensor_form,
      Bundle.shift_form]
  rw [d, ← Bundle.d_form, e, Bundle.d_form, Bundle.d_shift]
  rfl

private theorem draw_single (hf : h.Bankable P x f) (v : h.R.Place) (s : Slab) (y : ℝ) :
    Draw (h.purse P) x f s (h.cost P s y) := by
  let a := -y / v.weight
  have e : v.weight * a = -y := mul_div_cancel₀ _ v.weight_pos.ne'
  obtain ⟨adv, reach⟩ := harvest_step s hf
  refine ⟨{
    Q := (P.grade s).shift v a
    mass := by rw [mul_one]; exact P.rank_grade s
    dev := ?_
    pay := h.harvest P s
    adv := adv
    reach := reach
    rank p := by rw [mul_one]; exact h.harvest_rank P s p
    bound := ?_
  }⟩
  · rw [Bundle.dAbs_shift, e, sub_neg_eq_add, zero_add, Bundle.dAbs_integral,
      Bundle.slope_grade, mul_one, cost]
  · intro A p hp
    rw [mul_one, move (P.grade s) _ _ (h.harvest P s p), harvest_rank, e, mul_comm _ (-y),
      neg_mul]
    apply le_trans (EReal.coe_le_coe_iff.mpr (h.purse_bound P p s y))
    rw [sub_eq_add_neg, EReal.coe_add]
    exact add_le_add (h.harvest_d P s p hp) le_rfl

end Hub

public theorem Zone.Portable.cash (res : Resources O)
    {Z : Zone O} (hc : Z.Portable) : Z.Cash := by
  intro I x h zh P f hf
  obtain ⟨v, -⟩ := res.places
  exact ⟨h.purse P, Hub.cash_payments hf _ (fun s hs =>
    Hub.payment_of_draw res hc zh hf hs
      (Hub.draw_small (Hub.draw_single hf (h.m.place (v 0))) s))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
