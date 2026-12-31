module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Buy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Through
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Abode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
Reflection of narrow price through an extension for resident purchases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable [Finite L]
variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L} {a b r : ℝ}
variable {x y : Probe c.D.data L} {z : State c.D.data L}

lemma Desk.payment_mono (h : x ≤ y) :
    d.payment x ≤ d.payment y :=
  Probe.price_mono (mul_le_mul' le_rfl (Probe.pull_mono _ h))

lemma Fund.mono (h : Fund P B K x a) (hy : y ≤ x) (hab : a ≤ b) :
    Fund P B K y b :=
  fun d hd => (Desk.payment_mono hy).trans
    ((h d hd).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hab)))

lemma Fund.extend (h : Fund P B K x a) (s : K.Sub J) :
    Fund P B J x a :=
  fun d hd => h d (hd.mono s)

variable [Process] [Helpers]

omit [Finite L] in
/-- Move the lower bound past an independent factor. -/
private lemma Band.disjoint (h : Band P B K J a b) (hd : d.Tests P B K) (q : d.Open K J)
    {V : Kit c.s p N d.M} (hv : V.Good) (hp : Printed c V)
    (ha : Disjoint (d.after J).H.osc.dom V.osc.dom) (t) :
    (d.base * output c V t).price + (a : EReal) ≤
      ((d.after J).base * output c V t).price := by
  let d' : Desk c L := {d with H := d.H.union V}
  have test := hd.after h.sub h.target h.append q
  have va := Kit.empty_apart.mpr ha
  have vj : Kit.empty.Apart V (d.image J) := va.symm.mono (.refl _) (.refl _) test.sub
  have cvj := vj.compat Kit.empty_sub Kit.empty_sub
  have vh : Kit.empty.Apart d.H V := va.mono (.refl _) Kit.sub_union_left (.refl _)
  have cvh := vh.compat Kit.empty_sub Kit.empty_sub
  have gg := hd.good.union hv cvh
  have hd' : d'.Tests P B K :=
    ⟨hd.pins,P.closed hd.good hd.legal Kit.sub_union_left gg
      (.union_printed hp hd.good hv cvh) hd.allows,gg,
      Kit.sub_union_left.legal_stamp hd.good gg hd.legal,hd.sub.trans Kit.sub_union_left⟩
  have k := (h.bounds hd'
    (Kit.Apart.union_left q (vj.mono Kit.empty_sub (.refl _) (.refl _)))).1
  rw [output,Probe.mul_shift,Probe.mul_shift,Probe.price_shift,Probe.price_shift,
    add_right_comm]
  refine add_le_add ?_ le_rfl
  change (total _ d.bg d.H d.T * _).price + _ ≤
    (total _ d.bg (d.H.union (d.image J)) d.T * _).price
  rw [← total_union_one hd.good hv (Kit.empty_apart.mp vh) hd.legal]
  have eq : (d'.after J).H = (d.H.union (d.image J)).union V := by
    change (d.H.union V).union (d.image J) = _
    rw [Kit.union_assoc, cvj.union_comm,← Kit.union_assoc]
  have eq' := total_union_one (P := d.bg) test.good hv ha test.legal
  exact (k.trans_eq (congrArg (fun W => (total c d.bg W d.T).price) eq)).trans_eq
    (congrArg Probe.price eq')

lemma Band.le_payment (h : Band P B K J a b) (hz : Resident c z)
    (hd : d.Tests P B K) (q : d.Open K J) :
    d.payment z.val + (a : EReal) ≤ (d.after J).payment z.val := by
  let Y : Probe c.D.data d.M := z.val.pull d.g
  apply Probe.le_add_eps
  intro ε he
  obtain ⟨V,t,v⟩ := hz.pull d.g _ (half_pos he)
  obtain ⟨e,_,ha⟩ := Kit.empty.exists_apart V (d.after J).H
  let Z := output c (V.rename e) t
  have hi : Z ≤ Y.shift (ε/2 : ℝ) := (v.rename e).upper
  have lo : Y ≤ Z.shift (ε/2 : ℝ) := (v.rename e).lower
  have m := h.disjoint hd q (v.rename e).good (v.rename e).printed
    (Kit.empty_apart.mp ha.symm) t
  have l := Probe.price_mono (mul_le_mul' (le_refl d.base) lo)
  have u := Probe.price_mono (mul_le_mul' (le_refl (d.after J).base) hi)
  rw [Probe.mul_shift,Probe.price_shift] at l u
  refine (add_le_add l le_rfl).trans ?_
  rw [add_right_comm]
  refine (add_le_add (m.trans u) le_rfl).trans_eq ?_
  rw [add_assoc,← EReal.coe_add,add_halves]
  rfl

lemma Fund.reflect (h : Band P B K J a b) (hB : B ⊆ K.osc.dom)
    (hz : Resident c z)
    (k : Fund P B J z.val r) :
    Fund P B K z.val (b - a + r) := by
  intro d hd
  obtain ⟨e,_,hd,q⟩ := hd.fresh h.source hB J
  refine cancel_price (h.le_payment (d := d.before e) hz hd q) ?_
  rw [EReal.coe_add,← add_assoc]
  exact (k _ (hd.after h.sub h.target h.append q)).trans
    (add_le_add (h.bounds hd q).2 le_rfl)

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
