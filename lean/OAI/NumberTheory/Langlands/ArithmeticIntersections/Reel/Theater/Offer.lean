module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Token
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Robust offers and ticket calculus

An offer on a box provides badges against all sets of traps in
a neighborhood of that box; restrict to synchronize.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open Geometry.Langlands

open BLine Jensen MeasureTheory Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {A B : Row C} {T : Theater K S}
variable {V V' : Set (BLine K)} {b : Box K} {W : Set K} {x : K} {μ : Measure ℝ}
  {r s e : S A} {u : K → S A} {c c' ε δ p q : ℝ} {m n : K → ℝ}

structure Venue (T : Theater K S) (b : Box K) (V : Set (BLine K)) : Prop where
  isOpen : IsOpen V
  inside : b.set ⊆ V
  sub : V ⊆ T.U

lemma Venue.inter (h : T.Venue b V) (k : T.Venue b V') : T.Venue b (V ∩ V') :=
  ⟨h.isOpen.inter k.isOpen, subset_inter h.inside k.inside, inter_subset_left.trans h.sub⟩

/-- Uniformize local bounds around a box. -/
lemma Valid.venue (tv : T.Valid) (hb : b.set ⊆ T.U) (P : ℝ → K → Prop)
    (mono : Monotone P) (h : ∀ y ∈ T.U, ∃ d, ∀ᶠ z in y.cn, P d z) :
    ∃ V, T.Venue b V ∧ ∃ d, ∀ z, pt z ∈ V → P d z := by
  let v (d : ℝ) := {y : BLine K | ∀ᶠ z in y.cn, P d z}
  have o d : IsOpen (v d) := isOpen_iff_mem_nhds.mpr fun _ hy => eventually_cn hy
  have inc : Monotone v := by
    intro a d k y hy
    exact (show ∀ᶠ z in y.cn, P a z from hy).mono (mono k)
  obtain ⟨d, hd⟩ := b.isCompact.elim_directed_cover v o
    (fun y hy => mem_iUnion.mpr (h y (hb hy))) inc.directed_le
  refine ⟨_, ⟨(o d).inter tv.isOpen, subset_inter hd hb, inter_subset_right⟩,
    d, fun z hz => ?_⟩
  have hz : ∀ᶠ w in (pt z).cn, P d w := hz.1
  rw [cn_pt] at hz
  exact hz.self_of_nhds

lemma Lit.venue (h : T.Lit u) (tv : T.Valid) (hb : b.set ⊆ T.U) :
    ∃ V, T.Venue b V ∧ ∃ d, ∀ z, pt z ∈ V → Between (u z) d :=
  tv.venue hb _ (fun _ _ k _ h => Between.weaken h k) h.bounds

lemma Lit.act (h : T.Lit u) (i : A.Iso B) : T.Lit (fun z => S.act i (u z)) where
  reg := h.reg.act i
  bounds y hy := by
    obtain ⟨d, b⟩ := h.bounds y hy
    exact ⟨d, b.mono fun _ h => h.act i⟩

lemma Lit.sup (h : T.Lit u) {v} (k : T.Lit v) : T.Lit (u ⊔ v) where
  reg := h.reg.sup k.reg
  bounds y hy := by
    obtain ⟨d, b⟩ := h.bounds y hy
    obtain ⟨d', b'⟩ := k.bounds y hy
    exact ⟨_, (b.and b').mono fun _ h => h.1.sup h.2⟩

lemma Lit.mul (h : T.Lit u) {v : K → S B} (k : T.Lit v) :
    T.Lit (fun z => S.mul (u z) (v z)) where
  reg := h.reg.mul k.reg
  bounds y hy := by
    obtain ⟨d, b⟩ := h.bounds y hy
    obtain ⟨d', b'⟩ := k.bounds y hy
    exact ⟨_, (b.and b').mono fun _ h => h.1.mul h.2⟩

lemma Lit.slide (h : T.Lit u) (k : RegOn T.U m) :
    T.Lit (fun z => shift (u z) (m z)) where
  reg := h.reg.shift k
  bounds y hy := by
    obtain ⟨d, b⟩ := h.bounds y hy
    obtain ⟨d', b'⟩ := k.bounded y hy
    exact ⟨d + d', (b.and b').mono fun _ h => h.1.slide (by simpa using h.2)⟩

@[expose] def Offer (T : Theater K S) (b : Box K) (W : Set K) (x : K) (μ : Measure ℝ)
    (r e : S A) (u : K → S A) (c ε : ℝ) : Prop :=
  ∃ V, T.Venue b V ∧ ∃ d, ∀ H : Set K, H ⊆ W → IsCompact H → x ∉ H → pt '' H ⊆ V →
    ∃ I, T.Badge V H x μ r e u c ε d I

lemma Offer.pair (h : T.Offer b W x μ r e u c ε)
    {ν} {s f : S B} {v} (j : T.Offer b W x ν s f v c' δ) (tv : T.Valid) :
    ∃ V, T.Venue b V ∧ ∃ d d', ∀ H : Set K, H ⊆ W → IsCompact H → x ∉ H → pt '' H ⊆ V →
      ∃ I J, T.Badge V H x μ r e u c ε d I ∧ T.Badge V H x ν s f v c' δ d' J := by
  obtain ⟨_, v, d, h⟩ := h
  obtain ⟨_, v', d', j⟩ := j
  refine ⟨_, v.inter v', d, d', fun H a b c w => ?_⟩
  obtain ⟨I, h⟩ := h H a b c (w.trans inter_subset_left)
  obtain ⟨J, j⟩ := j H a b c (w.trans inter_subset_right)
  exact ⟨I, J, Token.cut h tv inter_subset_left, Token.cut j tv inter_subset_right⟩

variable [IsAlgClosed K]

@[expose] def cash (b : Box K) (x : K) (p : ℝ) (m : K → ℝ) : ℝ :=
  b.avg (extend m) (pt x) - p

structure Scene (T : Theater K S) (x : K) (b : Box K) : Prop where
  expandable : T.study.Expandable b
  sub : b.set ⊆ T.U
  hx : pt x ∈ b.set

lemma TicketOn.offer (h : T.TicketOn W x μ r e p u m) [hp : IsProbabilityMeasure μ]
    (w : T.Scene x b) (he : 0 < ε) :
    T.Offer b W x μ r e u (cash b x p m) ε := by
  obtain ⟨_, o, s, t, d, k⟩ := h.approx hp b w.expandable w.sub w.hx ε he
  refine ⟨_, ⟨o, s, t⟩, d, fun H j k' l v => ?_⟩
  obtain ⟨I, _, a, b, c, g⟩ := k H j k' l v
  exact ⟨I, _, a, b, c, by unfold cash; linarith⟩

lemma ticket (lit : T.Lit u) (bill : WPSHOn T.U m)
    (h : IsProbabilityMeasure μ → ∀ b, T.Scene x b → ∀ ε, 0 < ε →
      T.Offer b W x μ r e u (cash b x p m) ε) :
    T.TicketOn W x μ r e p u m where
  lit := lit
  bill := bill
  approx hp b hb s hx ε he := by
    obtain ⟨_, v, d, k⟩ := h hp b ⟨hb, s, hx⟩ ε he
    refine ⟨_, v.isOpen, v.inside, v.sub, d, fun H i j l u => ?_⟩
    obtain ⟨I, _, a, b, c, g⟩ := k H i j l u
    exact ⟨I, _, a, b, c, by unfold cash at g; linarith⟩

lemma ticket_pass (tv : T.Valid) (l : T.Lit u) (p : T.Pos u) :
    T.TicketOn W x μ r e (-gap e (u x)) u 0 := by
  refine ticket l (wpshOn_const _) (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, bd⟩ := l.venue tv w.sub
  refine ⟨_, v, d, fun _ _ _ _ _ => ⟨1, Token.pad ?_ _⟩⟩
  refine ⟨u, (p.mono v.sub).of_le (tv.anti v.sub), bd,
    fun z _ => (gap_self _).trans_le he.le, (tab_le_gap ..).trans ?_⟩
  rw [cash, show extend (0 : K → ℝ) = fun _ => 0 from funext fun _ => extend_const ..,
    b.avg_const w.hx]
  linarith

lemma TicketOn.act (h : T.TicketOn W x μ r e p u m) (i : A.Iso B) :
    T.TicketOn W x μ (S.act i r) (S.act i e) p (S.act i ∘ u) m := by
  refine ticket (h.lit.act i) h.bill (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, k⟩ := h.offer w he
  refine ⟨_, v, d, fun H a b c g => ?_⟩
  obtain ⟨I, t⟩ := k H a b c g
  exact ⟨I, t.act i (.refl I)⟩

lemma TicketOn.raise (h : T.TicketOn W x μ r e p u m) (hs : r ≤ s) :
    T.TicketOn W x μ s e p u m := by
  refine ticket h.lit h.bill (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, k⟩ := h.offer w he
  refine ⟨_, v, d, fun H a b c g => ?_⟩
  obtain ⟨I, t⟩ := k H a b c g
  exact ⟨I, Token.raise t (S.mul_mono hs le_rfl)⟩

lemma TicketOn.slide (h : T.TicketOn W x μ r e p u m)
    (k : HarmOn T.U n) (tv : T.Valid) :
    T.TicketOn W x μ (shift r (n x)) (shift e (n x)) p (fun z => shift (u z) (n z)) m := by
  refine ticket (h.lit.slide k.regOn) h.bill (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, j⟩ := h.offer w he
  obtain ⟨_, v', d', j'⟩ := tv.venue w.sub (fun d z => dist (n z) 0 ≤ d)
    (fun _ _ k _ h => le_trans h k) k.regOn.bounded
  refine ⟨_, v.inter v', d + d', fun H a b c g => ?_⟩
  obtain ⟨I, t⟩ := j H a b c (g.trans inter_subset_left)
  use I
  simp only [Badge, S.shift_mul]
  exact (Token.cut t tv inter_subset_left).slide (k.mono (v.inter v').sub)
    fun z hz => by simpa using j' z hz.2

variable [CompleteSpace K]

lemma Scene.cash_add (w : T.Scene x b) (h : WPSHOn T.U m) (k : WPSHOn T.U n) (p q : ℝ) :
    cash b x (p + q) (m + n) = cash b x p m + cash b x q n := by
  rw [cash, cash, cash, sub_add_sub_comm, ← b.avg_add]
  congr 1
  exact b.avg_congr fun _ hy =>
    (h _ (w.sub (b.bd_subset hy))).extend_add (k _ (w.sub (b.bd_subset hy)))

lemma Scene.cash_mul (w : T.Scene x b) (h : WPSHOn T.U m) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    cash b x (c * p) (fun z => c * m z) = c * cash b x p m := by
  rw [cash, cash, mul_sub, ← b.avg_const_mul]
  congr 1
  exact b.avg_congr fun _ hy => (h _ (w.sub (b.bd_subset hy))).extend_const_mul hc

lemma TicketOn.sup (h : T.TicketOn W x μ r e p u m) {f v}
    (k : T.TicketOn W x μ r f q v n) (tv : T.Valid) :
    T.TicketOn W x μ r (e ⊔ f) (p + q) (u ⊔ v) (m + n) := by
  refine ticket (h.lit.sup k.lit) (h.bill.add k.bill) (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, d', j⟩ :=
    (h.offer w (half_pos he)).pair (k.offer w (half_pos he)) tv
  rw [w.cash_add h.bill k.bill, ← add_halves ε]
  refine ⟨_, v, max d d', fun H a b c g => ?_⟩
  obtain ⟨_, _, h, k⟩ := j H a b c g
  exact ⟨_, h.sup k⟩

lemma displacement_probability (x y : S A) : IsProbabilityMeasure (displacement x y) := by
  rw [isProbabilityMeasure_iff_real, displacement_univ, S.mass]

attribute [local instance] displacement_probability in
lemma TicketOn.tensor {s f : S B} {v}
    (h : T.TicketOn W x (μ ∗ displacement s f) r e p u m)
    (k : T.TicketOn W x (μ ∗ displacement r e) s f q v n) (tv : T.Valid) :
    T.TicketOn W x μ (S.mul r s) (S.mul e f) (p + q) (fun z => S.mul (u z) (v z)) (m + n) := by
  refine ticket (h.lit.mul k.lit) (h.bill.add k.bill) (fun hp b w ε he => ?_)
  obtain ⟨_, v, d, d', j⟩ :=
    (h.offer w (half_pos he)).pair (k.offer w (half_pos he)) tv
  rw [w.cash_add h.bill k.bill, ← add_halves ε]
  refine ⟨_, v, d + d', fun H a b c g => ?_⟩
  obtain ⟨_, _, h, k⟩ := j H a b c g
  exact ⟨_, h.tensor k tv.conv⟩

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
