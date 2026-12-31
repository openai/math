module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Scroll.ScrollBasic

/-!
# The basic pair-test bound; powers

Finite-stage calculus. `PairTest.Good.call_bound`: the call of a test is at
most the product of spectator ranks times number of labels times the call of
the tested arrow.

Also: the singular law for two-colored pairs, and shape powers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

namespace PairTest

variable {T : PairTest A B} {c e : ℝ≥0}

theorem src_rank : k.rank (T.src c e).obj = T.source k := k.rank_tensor ..

theorem tgt_rank : k.rank (T.tgt c e).obj = T.target k := k.rank_tensor ..

theorem Good.source_pos (g : T.Good k) : 0 < T.source k := mul_pos g.pos_X g.pos_Y

theorem Good.target_pos (g : T.Good k) : 0 < T.target k := mul_pos g.pos_U g.pos_V

theorem Good.right_pos (g : T.Good k) : 0 < T.right k := div_pos g.pos_V g.pos_Y

theorem Good.ratio_pos (g : T.Good k) : 0 < T.ratio k := div_pos g.target_pos g.source_pos

theorem Good.src (g : T.Good k) (c e) : (T.src c e).Valid k :=
  (valid_leaf g.good_X _).pair (valid_leaf g.good_Y _)

theorem Good.tgt (g : T.Good k) (c e) : (T.tgt c e).Valid k :=
  (valid_leaf g.good_U _).pair (valid_leaf g.good_V _)

theorem Good.capped (g : T.Good k) (h : s.Law k) (c e f) : Capped (T.law s c e f) :=
  h.capped (g.src ..) (g.tgt ..) _

theorem Good.call_bound (g : T.Good k) (h : s.Law k) (ha : k.good A) (hb : k.good B)
    (c e f t) :
    callPayoff (T.law s c e f) t ≤
      Fintype.card T.L * (k.rank T.U * (k.rank T.Y *
        callPayoff (s.law (.leaf A c) (.leaf B e) f) t)) := by
  refine (h.sum (g.src c e) (g.tgt c e) Finset.univ (T.term f) t).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l _ => ?_
  have a := valid_leaf ha c
  have b := valid_leaf hb e
  have u := valid_leaf g.good_U c
  have y := valid_leaf g.good_Y e
  have i : s.Move k (.leaf T.X c) (.pair (.leaf T.U c) (.leaf A c)) (T.enter l) := by
    simpa using h.move_seq (h.move_leaf g.good_X (g.good_U.tensor ha) (g.enter l) c)
      (h.fuse_pair' g.good_U ha c).inv
  have j : s.Move k (.pair (.leaf B e) (.leaf T.Y e)) (.leaf T.V e) (T.exit l) := by
    simpa using h.move_seq (h.fuse_pair' hb g.good_Y e).hom
      (h.move_leaf (hb.tensor g.good_Y) g.good_V (g.exit l) e)
  have m := h.move_seq (h.move_tensor i (h.move_id y)) (h.assoc' u a y).hom
  have n := h.move_tensor (h.move_id u) j
  rw [term, ← Mor.seq_assoc]
  apply (h.pre m.src m.tgt n.tgt m.clean _ t).trans
  apply (h.post m.tgt n.src n.tgt _ n.clean t).trans
  rw [h.spectator_left (a.pair y) (b.pair y) u, h.spectator_right a b y]
  rw [callPayoff_smul_measure, callPayoff_smul_measure, ENNReal.toReal_ofReal (k.rank_nonneg _),
    ENNReal.toReal_ofReal (k.rank_nonneg _)]

end PairTest

namespace Scroll.Law

variable (h : s.Law k)
include h

theorem pair_unit (c e) :
    s.law (.leaf (tUnit C) c) (.leaf (tUnit C) e) (aid _) = Measure.dirac 0 := by
  have q := h.square (h.fuse_one' c) (h.fuse_one' e) (f := aid _) (g := aid _) (by simp)
  rw [← q, h.id (valid_one _)]
  change ENNReal.ofReal (k.rank (tUnit C)) • _ = _
  simp [k.rank_unit]

theorem pair_tensor {D E} (ha : k.good A) (hb : k.good B) (hd : k.good D) (he : k.good E)
    (c e f g) :
    s.law (.leaf (A ⊗ₒ B) c) (.leaf (D ⊗ₒ E) e) (f ⊗ₐ g) =
      s.law (.leaf A c) (.leaf D e) f ∗ s.law (.leaf B c) (.leaf E e) g := by
  rw [← h.tensor (valid_leaf ha c) (valid_leaf hb c) (valid_leaf hd e) (valid_leaf he e)]
  exact (h.square (h.fuse_pair' ha hb c) (h.fuse_pair' hd he e) (by simp)).symm

end Scroll.Law

private theorem card_add (p q : Shape) :
    Fintype.card (p.pair q).pos = Fintype.card p.pos + Fintype.card q.pos :=
  Fintype.card_sum

private theorem card_one : Fintype.card Shape.one.pos = 0 := Fintype.card_empty

private theorem card_leaf : Fintype.card Shape.leaf.pos = 1 := Fintype.card_unit

namespace Kit

theorem rank_pow (k : Kit C) (A : C) (p : Shape) :
    k.rank (p.eval (fun _ => A)) = k.rank A ^ Fintype.card p.pos := by
  induction p with
  | one => rw [Shape.eval_one, k.rank_unit, card_one, pow_zero]
  | leaf => rw [Shape.eval_leaf, card_leaf, pow_one]
  | pair _ _ l r => rw [Shape.eval_pair, k.rank_tensor, l, r, card_add, pow_add]

theorem fits.pow {t} (h : k.fits A t) (p : Shape) :
    k.fits (p.eval (fun _ => A)) (Fintype.card p.pos * t) := by
  induction p with
  | one => rw [card_one, Nat.cast_zero, zero_mul]; exact k.fits_unit
  | leaf => rw [card_leaf, Nat.cast_one, one_mul]; exact h
  | pair _ _ l r => rw [card_add, Nat.cast_add, add_mul]; exact l.tensor r

theorem good.pow (h : k.good A) (p : Shape) : k.good (p.eval (fun _ => A)) :=
  let ⟨_,h⟩ := h
  (h.pow p).good

theorem Pays.pow {a} {f : Mor A B} (h : k.Pays a f) (p : Shape) :
    k.Pays (Fintype.card p.pos • a) (p.map (fun _ => f)) := by
  induction p with
  | one => exact (k.free_id _).pays _
  | leaf => rw [card_leaf, one_smul]; exact h
  | pair _ _ l r => rw [card_add, add_smul]; exact l.tensor r

theorem Free.pow {f : Mor A B} (h : k.Free f) (p : Shape) :
    k.Free (p.map (fun _ => f)) := by
  induction p with
  | one => exact k.free_id _
  | leaf => exact h
  | pair _ _ l r => exact l.tensor r

end Kit

/-- Two-colored power law. -/
abbrev Scroll.power (s : Scroll C) (p : Shape) (c e : ℝ≥0) (f : Mor A B) : Measure ℝ :=
  s.law (.leaf (p.eval fun _ => A) c) (.leaf (p.eval fun _ => B) e) (p.map fun _ => f)

namespace Scroll.Law

variable (h : s.Law k) (ha : k.good A) (hb : k.good B)
include h ha hb

theorem power_capped (p c e) (f : Mor A B) : Capped (s.power p c e f) :=
  h.capped (valid_leaf (ha.pow p) _) (valid_leaf (hb.pow p) _) _

theorem power_pair (p q : Shape) (c e) (f : Mor A B) :
    s.power (p.pair q) c e f = s.power p c e f ∗ s.power q c e f :=
  h.pair_tensor (ha.pow p) (ha.pow q) (hb.pow p) (hb.pow q) _ _ _ _

omit ha hb in
theorem power_one (c e) (f : Mor A B) : s.power .one c e f = Measure.dirac 0 :=
  h.pair_unit _ _

theorem power_moment (p : Shape) (c e) (f : Mor A B) (d : ℝ) :
    thermalZ (s.power p c e f) d =
      thermalZ (s.law (.leaf A c) (.leaf B e) f) d ^ Fintype.card p.pos := by
  induction p with
  | one => rw [h.power_one, thermalZ_dirac, zero_div, Real.exp_zero, card_one, pow_zero]
  | leaf => rw [card_leaf, pow_one]; rfl
  | pair p q l r =>
    have := (h.power_capped ha hb p c e f).finite
    have := (h.power_capped ha hb q c e f).finite
    rw [h.power_pair ha hb, thermalZ_conv, l, r, card_add, pow_add]

theorem power_cap (p : Shape) {c e} {f : Mor A B} {z : ℝ}
    (hc : s.law (.leaf A c) (.leaf B e) f (Set.Ioi z) = 0) :
    s.power p c e f (Set.Ioi (Fintype.card p.pos * z)) = 0 := by
  induction p with
  | one => rw [h.power_one, card_one]; simp
  | leaf => rw [card_leaf, Nat.cast_one, one_mul]; exact hc
  | pair p q l r =>
    have := (h.power_capped ha hb p c e f).finite
    have := (h.power_capped ha hb q c e f).finite
    rw [h.power_pair ha hb, card_add, Nat.cast_add, add_mul]
    exact cap_conv l r

end Scroll.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
