module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Vane
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Fuse
import Mathlib.Tactic.LinearCombination

/-!
# Shearing a band

A shear measures the gap of two cuts at a band cell as seen by
wind. This file compares its sky budget with the band-average gap
at cell apertures, via meter tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Analysis.Langlands

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

variable {s : Scale} {b a o : Band B} {w : Belt b a}

lemma Meter.imp {i t P Q d} (h : Meter B i t P d) (f : ∀ u v, P u v → Q u v) :
    Meter B i t Q d := by
  cases h with
  | rel h hw test =>
    exact .rel h hw (fun g a b c => f _ _ (test g a b c))
  | axis hp h test =>
    exact .axis hp h (fun g a b c => f _ _ (test g a b c))

namespace Belt

def Tests (w : Belt b a) (o : Band B) (e : B.D) (r t : ℝ) : Prop :=
  ∀ j, Meter B o.i w.s
    (fun u v => r * (w.bill e v / (b.T*a.T)) ≤ t * (u / o.T)) (o.d j)

private lemma abs_tests {u v p q δ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : |v - q*u| ≤ δ*(q*u)) :
    1 * (v / (p*q)) ≤ (1+δ)*(u/p) ∧ -1 * (v / (p*q)) ≤ (-1+δ)*(u/p) := by
  constructor <;> field_simp
  · linear_combination (abs_le.mp h).2
  · linear_combination (abs_le.mp h).1

lemma Valid.tests_l (V : w.Valid s) : w.Tests b a.D 1 (1 + s (-10000)) :=
  fun j => (V.marg_l j).imp fun _ _ h => (abs_tests V.left.pos V.right.pos h).1

lemma Valid.tests_back (V : w.Valid s) : w.Tests b a.D (-1) (-1 + s (-10000)) :=
  fun j => (V.marg_l j).imp fun _ _ h => (abs_tests V.left.pos V.right.pos h).2

lemma Valid.tests_r (V : w.Valid s) : w.Tests a b.D 1 (1 + s (-10000)) :=
  fun j => (V.marg_r j).imp fun _ _ h => by
    rw [mul_comm b.T]
    exact (abs_tests V.right.pos V.left.pos h).1

lemma Valid.tests_third (V : w.Valid s) {c C} (h : w.Third o c C) :
    w.Tests o (b.D+a.D) 1 (C^2) :=
  fun j => (h.cost j).imp fun _ _ h => by
    rw [one_mul, div_le_iff₀ V.prod_pos]
    exact h.trans_eq (by ring)

def load (w : Belt b a) (e : B.D) (k : Sky G) : ℝ := w.foot e k / w.s

end Belt

namespace Deck

open _root_.Filter

variable (D : Deck F)

def shear (w : Belt b a) (d : B.D) (x y : F.Generic) :=
  D.puff w.toMatches (D.cup d x) (D.cup d x ⊓ D.cup d y)

def drag (w : Belt b a) (o : Band B) (c : Sky G → o.Cell) (e : B.D)
    (f g : o.Cell → F.Generic) (k : Sky G) : ℝ :=
  w.load e k * D.shear w (o.d (c k)) (f (c k)) (g (c k)) k

variable [F.Sound] [VentAPI] {D}
  {d e : B.D} {k : Sky G} {x y : F.Generic}

lemma real_cut (hx : F.Regular x) : F.Actual x := (F.rr.regular_good hx).1

lemma Vent.shear_le (v : D.Vent w.toMatches k d) (hd : 0 ≤ d)
    (hx : F.Actual x) (hy : F.Actual y) :
    D.shear w d x y k ≤ gap x y * w.foot d k := by
  rw [shear, puff, v.cup hd hx, gap, sub_mul]
  refine sub_le_sub_left ?_ _
  rw [← v.cup hd (hx.inf hy)]
  exact v.mono (D.filled_cup hd _) ((D.filled_cup hd _).inf (D.filled_cup hd _))
    (le_inf (D.cup_mono le_rfl inf_le_left) (D.cup_mono le_rfl inf_le_right))

lemma Vent.shear_zero (v : D.Vent w.toMatches k d) (hd : 0 ≤ d)
    (z : w.foot d k = 0) (x y) :
    D.shear w d x y k = 0 := by
  have a {M} (m : D.Filled d M) : D.wind w.toMatches k M = 0 :=
    le_antisymm ((v.le m).trans_eq z) (v.nonneg m)
  rw [shear, puff, a (D.filled_cup hd _), a ((D.filled_cup hd _).inf (D.filled_cup hd _)),
    sub_zero]

variable [SecondCountableTopology G] {r t : ℝ}

lemma Valid.shear_test (h : D.Valid) (V : w.Valid s)
    (go : o.Good) (he : (B.age e).Compact)
    (tst : w.Tests o e r t) (j : o.Cell) (hx : F.Regular x) (hy : F.Regular y) :
    w.Fair (fun k => w.load e k * D.shear w (o.d j) x y k) ∧
    r * w.air (fun k => w.load e k * D.shear w (o.d j) x y k) ≤
      t / o.T * (B.D.deg (o.d j) o.i * gap (D.tint o.i (o.d j) x) (D.tint o.i (o.d j) y)) := by
  have m := D.filled_cup (go.nn j)
  have n := h.cup (go.nn j) (go.compact j) hx
  obtain ⟨u, Q⟩ := h.meter_air V he
    (P := fun u v => r * (v / (b.T*a.T)) ≤ t * (u / o.T)) (tst j) (go.compact j)
    ⟨m x, (m x).inf (m y), inf_le_left, n, h.inf n (h.cup (go.nn j) (go.compact j) hy)⟩
  refine ⟨u, ?_⟩
  rw [mul_div_cancel_left₀ _ V.prod_pos.ne', D.mass_cup (real_cut hx) (go.nn j),
    D.mass_meet_cup (go.nn j) (real_cut hx) (real_cut hy)] at Q
  refine Q.trans_eq ?_
  rw [gap, D.tint_rank]
  ring

lemma Valid.drag_test (h : D.Valid) (V : w.Valid s) {c}
    (go : o.Good) (hit : w.Hits o c) (he : (B.age e).Compact)
    (tst : w.Tests o e r t)
    {f g} (hf : ∀ j, F.Regular (f j)) (hg : ∀ j, F.Regular (g j)) :
    w.Fair (D.drag w o c e f g) ∧
    r * w.air (D.drag w o c e f g) ≤ t * D.dend o f g := by
  let price j k := w.load e k * D.shear w (o.d j) (f j) (g j) k
  have eq : (fun k => ∑ j, price j k) =ᶠ[w.weather] D.drag w o c e f g := by
    filter_upwards [V.ok.live, eventually_all.mpr fun j => h.vent V.ok (go.compact j)] with k hk v
    exact Fintype.sum_eq_single (c k) (fun j ne => by
      dsimp only [price]
      rw [(v j).shear_zero (go.nn j) (hit.miss hk _ ne), mul_zero])
  have q j := h.shear_test V go he tst j (hf j) (hg j)
  refine ⟨(Matches.Fair.sum _ (fun j => (q j).1)).congr eq, ?_⟩
  rw [←w.air_congr eq, w.air_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => (q j).2).trans_eq ?_
  rw [dend, ← Finset.mul_sum, ← go.expectation, ← mul_assoc, div_mul_cancel₀ _ go.pos.ne']

end Deck

open _root_.Filter

variable {k : Sky G}

lemma Matches.foot_nn {m : Matches B} (g : m.Good) {d} (h : 0 ≤ d) (k) :
    0 ≤ m.foot d k := B.foot_nonneg _ g.pos.le h

lemma Matches.Hits.foot {m : Matches B} {c} (hit : m.Hits b c)
    (go : b.Good) (hk : m.Live k) : m.foot (b.d (c k)) k = m.foot b.D k := by
  classical
  have add (s : Finset b.Cell) :
      m.foot (∑ j ∈ s, b.d j) k = ∑ j ∈ s, m.foot (b.d j) k := by
    induction s using Finset.induction_on with
    | empty => simp [Matches.foot]
    | insert i s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
      refine B.foot_add _ _ (go.compact _) ?_
      rw [map_sum]
      exact Finset.sum_induction _ Age.Compact (fun _ _ => Age.Compact.add)
        .zero (fun j _ => go.compact j)
  rw [Band.D, add, Fintype.sum_eq_single (c k) _]
  exact fun j ne => hit.miss hk j ne

namespace Belt

def rho (w : Belt b a) (k : Sky G) : ℝ :=
  w.load a.D k * w.foot b.D k

lemma rho_right (w : Belt b a) (k) : w.rho k = w.load b.D k * w.foot a.D k := by
  unfold rho load; ring

lemma Valid.load_nn (V : w.Valid s) {d} (h : 0 ≤ d) (k) : 0 ≤ w.load d k :=
  div_nonneg (Matches.foot_nn V.ok h _) V.ok.pos.le

lemma Valid.rho_nn (V : w.Valid s) (k) : 0 ≤ w.rho k :=
  mul_nonneg (V.load_nn V.right.nnD _) (Matches.foot_nn V.ok V.left.nnD _)

end Belt

namespace Deck

variable [F.Sound] [VentAPI] (D : Deck F)

lemma dend_all (o) : D.dend o (fun _ => ⊤) (fun _ => ⊥) = 1 := by
  simp only [dend, gap, tint_bot, inf_bot_eq, rk_bot, tint_rank, F.basic.rk_top,
    sub_zero, FinLaw.expect_const]

lemma dend_le (o f g) : D.dend o f g ≤ 1 := by
  refine FinLaw.expect_le _ (fun j _ => ?_)
  rw [gap, tint_rank]
  exact (sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans_eq F.basic.rk_top)

variable [SecondCountableTopology G] {D}

lemma Valid.rho_budget (h : D.Valid) (V : w.Valid s) :
    w.Fair w.rho ∧ 1 - s (-10000) ≤ w.air w.rho := by
  obtain ⟨fair, q⟩ := h.drag_test V V.left V.l V.right.compactD V.tests_back
    (fun _ => F.rr.regular_top) (fun _ => F.rr.regular_bot)
  have eq : D.drag w b w.l a.D (fun _ => ⊤) (fun _ => ⊥) =ᶠ[w.weather] w.rho := by
    filter_upwards [V.ok.live, eventually_all.mpr fun j => h.vent V.ok (V.left.compact j)]
      with k hk v
    have hd := V.left.nn (w.l k)
    rw [drag, shear, puff, cup_bot, inf_of_le_right (D.filled_cup hd _).lo,
      (v _).cup hd F.actual_top, F.basic.rk_top, (v (w.l k)).free, one_mul, sub_zero,
      V.l.foot V.left hk, Belt.rho]

  refine ⟨fair.congr eq, ?_⟩
  rw [dend_all, w.air_congr eq] at q
  linear_combination q

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
