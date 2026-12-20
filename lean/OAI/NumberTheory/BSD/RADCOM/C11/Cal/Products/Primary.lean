module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Pack
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Cell
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI

-- Primary variance and Euler data on step.
public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Step

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
  {P : Program C} {J : Deck} (s : Step P J)

variable {β : Beta} {G : Guard C} (hP : P.Valid β G) (hp : s.p.Valid)

omit [C.Length] [C.Complete] in
lemma e_next (x y) : s.next.e x y = s.p.e x y + (s.q:ℝ)^4 * s.ref.e x y := by
  rw [e_eq, e_eq, run_next, run_next, ← s.ref.e_smul]
  rw [← Equiv.sum_comp J.e, Fintype.sum_sum_type]
  simp only [appendFn_inl, appendFn_inr, Fintype.sum_unique]
  rfl

include hP
lemma e_ref (x y i) : s.ref.e x y = (s.letter i).e x y := by
  rw [Ticket.e, Ticket.e, s.X_eq hP i]

private lemma reg (x i) : (s.ref.h x).ChainReg (s.chains i) := by
  rw [Ticket.h, s.X_eq hP i]
  exact (hP.valid (s.spot i)).h _

include hp

lemma primary [C.ProductLength] [C.PureRects] (x) :
    (s.next.h x).ChainReg s.next.c ∧
    ∀ i j, s.next.lot.g false x ⟨i,j⟩ =
      s.p.lot.g false x i + (s.q:ℝ)^2 * (s.letter i).lot.g false x j := by
  obtain ⟨r,g⟩ := primary_append s.p.c s.chains J.e hP.desk.raw.law (run s.p x)
    (s.ref.X (s.z x)) (s.strict hP hp)
    ((h_chain s.p hP.desk x).mp (hp.h x)) (s.reg hP _)
  have r' := (h_chain s.next hP.desk x).mpr r
  refine ⟨r', fun i j => ?_⟩
  rw [h_label _ hP.desk x r', h_label _ hP.desk x (hp.h x), ← Ticket.g_smul]
  refine (g i j).trans (congrArg (Add.add _) ?_)
  rw [s.X_eq hP i]
  rfl

lemma horizontal_next {v : HV P.D.W P.D.σ} (hv : v.Valid P.D.r β) (x) :
    horizontal s.next v x = horizontal s.p v x +
      ∑ i, (s.p.c.mass i : EReal) *
        v.letter ((s.letter i).X (s.z x)) (s.chains i) := by
  have h := hv.append (run s.p x) (s.ref.X (s.z x)) J.e s.p.c s.chains
    ((h_chain s.p hP.desk x).mp (hp.h x)) (s.reg hP _)
  refine h.trans (congrArg (Add.add _) (Finset.sum_congr rfl fun i _ => ?_))
  rw [s.X_eq hP i]

omit hp in
lemma letter_le {v : HV P.D.W P.D.σ} (hv : v.Valid P.D.r β) (i : Spot) (q : ℝ) (x) :
    v.letter ((P.p i).X (q • x)) (P.p i).c ≤ ((q^4 * P.fee i false x : ℝ) : EReal) := by
  let t := P.p i
  let z := q • x
  have tgood : t.Valid := hP.valid i
  have e : (β.val : EReal) * v.letter (t.X z) t.c ≤
      t.vh z + (((1-β.val) * (t.h z).betweenV t.c - t.e z z : ℝ) : EReal) :=
    hv.upper _ _ (tgood.h z)
  rw [Ticket.h_gram, tgood.vh_smul hP.desk, Ticket.gram_smul, Ticket.e_smul] at e
  have bound := e.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hP.h i x) (by exact_mod_cast (show 0 ≤ q^4 by positivity)))
    le_rfl)
  have w : 0 ≤ ((β.val⁻¹ : ℝ) : EReal) := by exact_mod_cast (inv_pos.mpr β.pos).le
  have h := mul_le_mul_of_nonneg_left bound w
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ β.pos.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul] at h
  refine h.trans (le_of_eq (congrArg Real.toEReal ?_))
  unfold t
  rw [inv_mul_eq_iff_eq_mul₀ β.pos.ne']
  ring

end Step

end ProdStep
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
