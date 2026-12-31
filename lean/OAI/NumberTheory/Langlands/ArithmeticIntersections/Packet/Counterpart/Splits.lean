module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Indep
public import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Splitting window predicates over complementary passive constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

section
variable {S : RankPP Mat} (w : S.Window) {a : Mat}

theorem sp_rep (x : S.pred Mat.one) :
    w.sp (rep a x) = rep a (w.sp x) := by
  refine le_antisymm ((le_rep ..).mpr fun i => w.inc _ ?_)
    ((rep_le ..).mpr fun i => w.inc _ ?_)
  · exact (le_rep ..).mp le_rfl i
  · exact (rep_le ..).mp le_rfl i

theorem sup_of_inf {x y : S.pred a}
    (e : w.dst.len (w.sp x ⊓ w.sp y) = w.scale * S.len (x ⊓ y)) :
    w.sp (x ⊔ y) = w.sp x ⊔ w.sp y := by
  symm
  refine w.dst.strict.eq_of_le (w.le_sp_sup ..) ?_
  rw [w.len]
  have p := w.dst.len.sup_add_inf (w.sp x) (w.sp y)
  rw [e, w.len, w.len] at p
  linarith only [p, congrArg (fun t => w.scale * t) (S.len.sup_add_inf x y)]
end

theorem flat_add {S : RankPP Mat} {h : S.Height} {a} {x y : S.pred a}
    (hx : h x = 0) (hy : h y = 0) : h (x ⊔ y) = 0 := by
  have p := h.submod x y
  rw [hx, hy, add_zero] at p
  exact nonpos_iff_eq_zero.mp (le_self_add.trans p)

section
variable {L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]

def Split (p q x : L) : Prop := x = (x ⊓ p) ⊔ (x ⊓ q)

variable {p q x y : L}

omit [BoundedOrder L] [IsModularLattice L] in
theorem split_of (h : x ≤ (x ⊓ p) ⊔ (x ⊓ q)) : Split p q x :=
  le_antisymm h (sup_le inf_le_left inf_le_left)

omit [BoundedOrder L] [IsModularLattice L] in
theorem Split.sup (s : Split p q x) (t : Split p q y) : Split p q (x ⊔ y) := by
  unfold Split at *
  apply split_of
  exact sup_le (s.le.trans (sup_le_sup (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_left))) (t.le.trans
      (sup_le_sup (inf_le_inf_right _ le_sup_right) (inf_le_inf_right _ le_sup_right)))

theorem split_iff (c : IsCompl p q) : Split p q x ↔ p ⊓ (x ⊔ q) ≤ x := by
  constructor
  · intro s
    unfold Split at s
    have e : x ⊔ q = q ⊔ (x ⊓ p) :=
      calc
        _ = ((x ⊓ p) ⊔ (x ⊓ q)) ⊔ q := congrArg (· ⊔ q) s
        _ = _ := by rw [sup_assoc, sup_eq_right.mpr (inf_le_right : x ⊓ q ≤ q), sup_comm]
    rw [e, ← inf_sup_assoc_of_le _ inf_le_right, c.inf_eq_bot, bot_sup_eq]
    exact inf_le_left
  · intro h
    apply split_of
    rw [sup_comm, inf_sup_assoc_of_le _ inf_le_left]
    refine le_inf le_rfl (le_trans (b := q ⊔ (p ⊓ (x ⊔ q))) ?_
      (sup_le_sup_left (le_inf h inf_le_left) _))
    rw [← sup_inf_assoc_of_le _ le_sup_right, c.symm.sup_eq_top, top_inf_eq]
    exact le_sup_left

theorem Split.inf (s : Split p q x) (t : Split p q y) (c : IsCompl p q) :
    Split p q (x ⊓ y) := by
  rw [split_iff c] at *
  exact le_inf ((inf_le_inf le_rfl (sup_le_sup inf_le_left le_rfl)).trans s)
    ((inf_le_inf le_rfl (sup_le_sup inf_le_right le_rfl)).trans t)

theorem Split.partial (s : Split p q x) (d : Disjoint p q) (h : y ≤ q) :
    x ⊓ (p ⊔ y) = (x ⊓ p) ⊔ (x ⊓ y) := by
  unfold Split at s
  conv_lhs => arg 1; rw [s]
  rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left), inf_assoc,
    ← inf_sup_assoc_of_le _ h, d.symm.eq_bot, bot_sup_eq]
end

variable {S : RankPP Mat} {a b : Mat}

theorem Split.map {p q : S.pred Mat.one} {x : S.pred a}
    (s : Split (rep a p) (rep a q) x) (f : Mor a b) :
    Split (rep b p) (rep b q) (S.map f x) := by
  unfold Split at s
  apply split_of
  refine (S.map_mono f s.le).trans ?_
  rw [S.map_sup]
  exact sup_le_sup
    (le_inf (S.map_mono f inf_le_left) ((S.map_mono f inf_le_right).trans (map_rep_le ..)))
    (le_inf (S.map_mono f inf_le_left) ((S.map_mono f inf_le_right).trans (map_rep_le ..)))

theorem add_disj {x y : S.pred a} (h : Disjoint x y) :
    S.len (x ⊔ y) = S.len x + S.len y := by
  rw [← S.len.sup_add_inf x y, h.eq_bot, S.len.bot, add_zero]

theorem split_test {p q x : S.pred a} (d : Disjoint p q)
    (e : S.len x ≤ S.len (x ⊓ p) + S.len (x ⊓ q)) : Split p q x := by
  unfold Split
  symm
  refine S.strict.eq_of_le (sup_le inf_le_left inf_le_left) ?_
  rw [add_disj (d.mono inf_le_right inf_le_right)]
  exact e

variable {K : WordKit} {g : K.Height} {X Y H : Word}

theorem flat_cyl {x : (K.sys X).pred a} (hx : g X x = 0) (f : X.Ar H) :
    g H (K.cyl f x) = 0 :=
  nonpos_iff_eq_zero.mp ((g.cyl_le f x).trans hx.le)

namespace Pane
variable (W : Pane g)

theorem flat_sup {x y : (K.sys X).pred a} (hx : g X x = 0) (hy : g X y = 0) :
    (W.w X).sp (x ⊔ y) = (W.w X).sp x ⊔ (W.w X).sp y := by
  apply sup_of_inf
  rw [← W.flat x y hx hy, (W.w X).len]

variable (f : X.Ar H) (k : Y.Ar H)
variable (sep : ∀ i j, f i ≠ k j)

def post (a) (y : (K.sys Y).pred Mat.one) : (W.w H).dst.pred a :=
  rep a ((W.w H).sp (K.cyl k y))

theorem post_top : W.post k a ⊤ = ⊤ := by simp [post]

theorem post_le {y z} (h : y ≤ z) : W.post k a y ≤ W.post k a z := by
  have h' := (W.w H).mono ((K.cyl k).mono h)
  rw [post, post, ← inf_eq_left, ← rep_inf, inf_eq_left.mpr h']

variable {b c : (K.sys Y).pred Mat.one}
  (hb : g Y b = 0) (hc : g Y c = 0) (comp : IsCompl b c)
include hb hc

theorem post_sup :
    W.post k a (b ⊔ c) = W.post k a b ⊔ W.post k a c := by
  rw [post, post, post, (K.cyl k).app_sup, W.flat_sup (flat_cyl hb k) (flat_cyl hc k), rep_sup]

include comp

theorem post_compl : IsCompl (W.post k a b) (W.post k a c) := by
  constructor
  · rw [post, post, disjoint_iff, ← rep_inf, ← W.flat _ _ (flat_cyl hb k) (flat_cyl hc k),
      ← (K.cyl k).app_inf, comp.inf_eq_bot]
    simp
  · rw [codisjoint_iff, ← W.post_sup k hb hc, comp.sup_eq_top, W.post_top]

include sep

theorem splits (x : (W.w X).dst.pred a) :
    Split (W.post k a b) (W.post k a c) (W.extCyl f x) := by
  have t := add_disj comp.disjoint
  rw [comp.sup_eq_top, (K.sys Y).len_one] at t
  induction W.made x with
  | @sp a x =>
    rw [W.ext_sp]
    apply split_test (W.post_compl k hb hc comp).disjoint
    have h (z) : (W.w H).scale * ((K.sys X).len x * (K.sys Y).len z) ≤
        (W.w H).dst.len ((W.w H).sp (K.cyl f x) ⊓ W.post k a z) := by
      rw [post, ← sp_rep, ← indep f k sep, ← (W.w H).len]
      exact (W.w H).dst.mono ((W.w H).sp_inf_le ..)
    rw [(W.w H).len, K.len_cyl]
    refine le_trans ?_ (add_le_add (h b) (h c))
    rw [← mul_add, ← mul_add, ← t, mul_one]
  | marker i =>
    rw [W.ext_mark]
    apply split_test (W.post_compl k hb hc comp).disjoint
    rw [post, post, rep_one, rep_one, W.section_len, W.section_len,
      K.len_cyl, K.len_cyl, ← mul_add, ← t, mul_one]
  | sup _ _ a b =>
    rw [(W.extCyl f).app_sup]
    exact a.sup b
  | inf _ _ a b =>
    rw [(W.extCyl f).app_inf]
    exact a.inf b (W.post_compl k hb hc comp)
  | map l _ ih =>
    rw [(W.extCyl f).app_map]
    exact ih.map l

end Pane

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
