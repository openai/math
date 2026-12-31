module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Book.Wedge
public import OAI.NumberTheory.Langlands.BlochKato.Spring.Edge
import OAI.NumberTheory.Langlands.BlochKato.S7.Wage

/-!
# Edge access under raw majorization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Book

open Raw S7

structure Witness (T : Book L) (g : L → Prop) (d e : L → ℝ) : Prop extends T.Strong where
  dh : Edge T.h g d
  ev : Edge T.v g e
  dh_ok {x} : T.R x → (Tablet.mk g d).Seal T.h x
  ev_ok {x} : T.R x → (Tablet.mk g e).Seal T.v x
  under (p) {x} (hx : g x) : ↑(p.a * d x + p.b * e x) ≤ T.B p x

namespace Witness
variable {T : Book L} {g : L → Prop} {d e : L → ℝ} (h : T.Witness g d e)
include h

lemma eq (p) {x} (hx : T.R x) :
    T.B p x = ↑(p.a * d x + p.b * e x) := by
  rw [← EReal.coe_toReal ((T.B p).ne_top x) (h.regular p hx).finite,
    h.price p hx, (h.dh_ok hx).real,(h.ev_ok hx).real]

variable [Degree.EnergyAPI.{0}]

omit h [Degree.EnergyAPI.{0}] in
private lemma sub {D : Degree L} {x y : L} (le : x ≤ y)
    (hx : (Tablet.mk g d).Seal D x)
    (hy : (Tablet.mk g d).Seal D y)
    {z : RankIcc le} (hz : (Tablet.mk g d).Seal D z.val) :
    (Tablet.mk (fun u => g u.val) (fun u => d u.val - d x)).Seal (D.slice' le) z := by
  refine ⟨hz.good, ?_⟩
  rw [D.slice'_apply hx.finite hy.finite, hz.eq, hx.eq, ← EReal.coe_sub]

lemma slice {x y} (le : x ≤ y) (hx : T.R x) (hy : T.R y) :
    (T.slice le).Witness (fun z => g z.val)
      (fun z => d z.val - d x) (fun z => e z.val - e x) where
  toStrong := h.toStrong.slice le hx hy
  dh := h.dh.slice le (h.dh_ok hx) (h.dh_ok hy)
  ev := h.ev.slice le (h.ev_ok hx) (h.ev_ok hy)
  dh_ok hz := sub le (h.dh_ok hx) (h.dh_ok hy) (h.dh_ok hz)
  ev_ok hz := sub le (h.ev_ok hx) (h.ev_ok hy) (h.ev_ok hz)
  under p {z} hz := by
    dsimp only [Book.slice]
    rw [(T.B p).slice'_apply (h.regular p hx).finite (h.regular p hy).finite, h.eq p hx,
      mul_sub, mul_sub, sub_add_sub_comm,EReal.coe_sub]
    exact EReal.sub_le_sub (h.under p hz) le_rfl

variable [Degree.GridAPI.{0}]

private lemma test {X} (hx : Test g X) : T.Under X (wage d X) (wage e X) := by
  intro p
  have v := hx.wage_le (T.B p) (h.eq p h.bot) (h.eq p h.top) (fun _ => h.under p)
  have j := (T.B p).pf (h.bl p)
  have mem := ((j.mem_dom X).mpr ((EReal.bot_lt_coe _).trans_le v).ne')
  rw [j.lovasz_eq mem,EReal.coe_le_coe_iff] at v
  refine ⟨mem, ?_⟩
  rw [← mul_wage, ← mul_wage, ← hx.add_wages]
  exact v

lemma access : T.Access where
  hor X _ _ ht hr := h.dh.envelope h.hl X ht (fun _ hy => hr _ _ _ (h.test hy))
  ver X _ _ ht hr := h.ev.envelope h.vl X ht (fun _ hy => hr _ _ _ (h.test hy))

theorem reserve : (T.h.pairWith T.v).HasReserve (T.c ⊥ ⊤) :=
  h.toStrong.reserve h.access

theorem identify (p) : T.B p = T.mix p :=
  h.toStrong.identify h.access p

end Witness
end Book

end OAI.NumberTheory.Langlands.BlochKato.Spring
