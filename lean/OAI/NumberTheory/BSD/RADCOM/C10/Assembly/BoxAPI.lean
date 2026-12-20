module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Box
public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Box products compute independently

Evaluation in product contexts, numeric rank identity.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR

section Cat

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {A B X Y : C.Ob} {U V a b : C.Cut}

private theorem weave_left (hab : A.Apart B)
    (hu : U ≤ (A * X).full) (hb : b ≤ B.full) :
    (A.interchange X B Y).map (U * (b * Y.full)) = b * U * Y.full := by
  have e : (A * X).swap B = A.id * X.swap B := by
    rwₒ [swap_mul_left, hab.swap, ← Ob.id_mul, id_comp]
  rwₒ [interchange, ← e, ← mul_assoc, map_mul_id, map_swap_mul hu hb]

private theorem weave_right (hab : A.Apart B)
    (ha : a ≤ A.full) (hv : V ≤ (B * Y).full) :
    (A.interchange X B Y).map (a * X.full * V) =
      ((A * B).id * Y.swap X).map (a * V * X.full) := by
  rwₒ [← map_swap_mul hv (Cut.mul_le_full ha le_rfl), ← map_comp, interchange_swap_rows,
    map_comp, weave_left hab.symm hv ha]
  rw [hab.symm.swap, hab.eq]

private theorem weave_box [C.PureRects] (hab : A.Apart B)
    (ha : a ≤ A.full) (hb : b ≤ B.full)
    (hu : U ≤ a * X.full) (hv : V ≤ b * Y.full) :
    b * U * Y.full ⊓ ((A * B).id * Y.swap X).map (a * V * X.full) =
      (A.interchange X B Y).map (U * V) := by
  have ha' := Cut.mul_le_full ha (le_refl X.full)
  have hb' := Cut.mul_le_full hb (le_refl Y.full)
  have hu' := hu.trans ha'
  have hv' := hv.trans hb'
  rw [← weave_left hab hu' hb, ← weave_right hab ha hv',
    ← (iso_interchange ..).mono.map_inf, Cut.mul_inf_mul_cut hu' ha' hb' hv',
    inf_eq_left.mpr hu, inf_eq_right.mpr hv]

end Cat

public section

variable {s : Kit} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {P : Pins I} {Q : Pins J} {R : Pins L}
  {X Y : s.N.Ob} {e : PinEmb P R} {f : PinEmb Q R}
  (U : Term s P X) (V : Term s Q Y)

theorem eval_box [s.PlugLaw] [s.PPLaw] {a b c} (d : Ctx.Sum e f a b c) :
    (box e f U V).eval c =
      ((a.board s).interchange X (b.board s) Y).map (U.eval a * V.eval b) := by
  rwₒ [box, lamp, eval_inf, eval_map, eval_amp, eval_amp, eval_lift, eval_lift]
  rw [d.toSum.symm.eval_right (d := c.restrict e) d.left_comm U,
    d.toSum.eval_right (d := c.restrict f) d.right_comm V, d.board s]
  exact weave_box (d.apart s) (a.core_le s) (b.core_le s) (U.eval_le a) (V.eval_le b)

theorem rk_box [s.AtomLaw] [s.PPLaw] [s.PPRank]
    {A B} (h : PinSum e f) (ha : P.Legal A) (hb : Q.Legal B) :
    (box e f U V).rk (h.anc.block A B) = U.rk A * V.rk B := by
  obtain ⟨a, b, c, wa, wb, ⟨d⟩⟩ := h.exists_sum (ha.exists_ctx s) (hb.exists_ctx s)
  have wc := d.weighs h wa wb
  apply mul_left_cancel₀ (wc.pos_core s).ne'
  rw [← wc.len_eval (h.legal ha hb), eval_box _ _ d,
    (iso_interchange ..).mono.len_map, Cut.len_mul (U.eval_le_full a) (V.eval_le_full b),
    wa.len_eval ha, wb.len_eval hb, d.core s,
    Cut.len_mul (a.core_le s) (b.core_le s), mul_mul_mul_comm]
  rw [src_interchange]
  exact Cut.mul_le_full (U.eval_le_full a) (V.eval_le_full b)

variable (e f)

theorem box_mono {U U' : Term s P X} {V V' : Term s Q Y} (hu : U ≤ U') (hv : V ≤ V') :
    box e f U V ≤ box e f U' V' :=
  inf_le_inf (amp_mono (lift_mono hu _) _) (map_mono (amp_mono (lift_mono hv _) _) _ _)

theorem box_bot_left : box e f (⊥ : Term s P X) V = ⊥ := by
  rw [box, lift_bot, amp_bot, bot_inf_eq]

theorem box_bot_right : box e f U (⊥ : Term s Q Y) = ⊥ := by
  rw [box, lamp, lift_bot, amp_bot, map_bot, inf_bot_eq]

theorem box_top_left : box e f (⊤ : Term s P X) V = (V.lift f).lamp X := by
  rw [box, lift_top, amp_top, top_inf_eq]

theorem box_top_right : box e f U (⊤ : Term s Q Y) = (U.lift e).amp Y := by
  rwₒ [box, lamp, lift_top, amp_top, map_top_of_epi, inf_top_eq]

theorem inf_box (U' : Term s P X) (V' : Term s Q Y) :
    box e f U V ⊓ box e f U' V' = box e f (U ⊓ U') (V ⊓ V') := by
  unfold box lamp
  rwₒ [lift_inf, lift_inf, amp_inf, amp_inf, map_inf_of_mono, inf_inf_inf_comm]

theorem lift_box {K : Type} [Fintype K] {R' : Pins K} (g : PinEmb R R') :
    (box e f U V).lift g = box (e.trans g) (f.trans g) U V :=
  rfl

theorem map_swap_box :
    (box e f U V).map (Y * X) (X.swap Y) = box f e V U := by
  unfold box lamp
  rwₒ [map_inf_of_mono, map_map, swap_swap, map_id, inf_comm]

theorem box_top_top :
    box e f (⊤ : Term s P X) (⊤ : Term s Q Y) = ⊤ := by
  rw [box_top_right, lift_top, amp_top]

variable [s.AtomLaw] [s.PPLaw] [s.PPRank]
  {U V e f} {u : Term s P X} {v : Term s Q Y} {A : HMat I} {B : HMat J}
  (h : PinSum e f) (ha : P.Legal A) (hb : Q.Legal B)

include ha hb

theorem rk_lo_box (hu : u ≤ U) (hv : v ≤ V) :
    (box e f u V ⊔ box e f U v).rk (h.anc.block A B) =
      U.rk A * v.rk B + u.rk A * (V.rk B - v.rk B) := by
  have g := rk_val (h.legal ha hb) (box e f u V) (box e f U v)
  rw [inf_box, inf_eq_left.mpr hu, inf_eq_right.mpr hv,
    rk_box _ _ h ha hb, rk_box _ _ h ha hb, rk_box _ _ h ha hb] at g
  rw [eq_sub_iff_add_eq'.mpr g, mul_sub, add_comm (u.rk A * V.rk B), add_sub_assoc]

theorem rk_inf_lo_box (t : Term s P X) (hu : u ≤ U) (hv : v ≤ V) :
    ((t.lift e).amp Y ⊓ (box e f u V ⊔ box e f U v)).rk (h.anc.block A B) =
      (t ⊓ U).rk A * v.rk B + (t ⊓ u).rk A * (V.rk B - v.rk B) := by
  have g : box e f u V ⊔ box e f U v ≤ box e f U V :=
    sup_le (box_mono _ _ hu le_rfl) (box_mono _ _ le_rfl hv)
  -- clamp test predicate
  rw [← box_top_right (f := f), ← inf_eq_right.mpr g, ← inf_assoc, inf_box,
    top_inf_eq, ← rk_lo_box h ha hb (inf_le_inf_left _ hu) hv]
  -- distribute in product contexts
  obtain ⟨a, b, c, wa, wb, ⟨d⟩⟩ := h.exists_sum (ha.exists_ctx s) (hb.exists_ctx s)
  have w := d.weighs h wa wb
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval (h.legal ha hb), ← w.len_eval (h.legal ha hb)]
  simp only [eval_inf, eval_sup, eval_box _ _ d, ← Arr.map_sup]
  rw [← (iso_interchange ..).mono.map_inf,
    Cut.inf_sup_rect_left inf_le_right (hu a) (hv b) (U.eval_le_full a) (V.eval_le_full b),
    inf_assoc, inf_eq_right.mpr (hu a)]

end
end OAI.NumberTheory.BSD.RADCOM.C10.Term
