module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve.Variance

/-!
# Variance across the principal pitch grid

The remaining chord tests use movements of a few principal pitches at
a time (keeping the hub charges fixed). For a pair of principal legs
plus satellites, move one and not the other: this opens the pair
variance. For a single principal leg with no assigned chain, sweep
among such legs, keeping both chains *identical*.

For simultaneous exclusions, each test needs to succeed on most of
the grid. It suffices that *some* coordinate works well for that
test. (See `Thin`.) We use the grid to choose a split satisfying all
the non-single-chain discrepancy tests at once. See `race_safe`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice

section
open ZoomCalc Plane Det

open Finset

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {N : ℕ} {j : Jig N}

namespace Split

/-- Traveling across a line that moves one principal leg appreciably
(in the transverse component) while leaving the other virtually fixed. -/
structure Slide (c c' : Split s j) (k l : Principal) : Prop where
  u : c'.u = c.u
  q (i) : (c'.X i).q = (c.X i).q
  small (i) : Price 0 (c'.X i - c.X i)
  moving : ExactPrice (s.ny 0.3) ((c'.X k).b - (c.X k).b)
  still : Price s.bandN ((c'.X l).b - (c.X l).b)

namespace OK

variable {t : ℝ} {c c' : Split s j} {k l : Principal}
  (h : c.OK t) (h' : c'.OK t) (g : Slide c c' k l)
include h h' g

private theorem slide_sat (i) : Price s.bandN (c'.sat i - c.sat i) := by
  have dx (i) := (h.large i).shift (g.small i)
  have dd : Price s.bandN (c'.d - c.d) := by
    rw [d, d, g.u, ← sub_mul]
    dprice s.weight_pos [dx right, dx left, h.good.step_app.price]
  have dr : Price s.bandN (c'.R - c.R) := by
    rw [R, R]
    dprice s.weight_pos [dd, h.d_app.exactPrice, h.χ_app.price]
  have w := (h.good.w_app i).exactPrice
  have dq : Price s.bandN ((c'.sat i).q - (c.sat i).q) := by
    have e := (h'.sat_approx i).sub (h.sat_approx i)
    rw [g.u, sub_sub_sub_comm, ← sub_div] at e
    dprice s.weight_pos [e, w, dr]
  have dy : Price s.bandN (c'.target i - c.target i) := by
    rw [target, target, g.u]
    dprice s.weight_pos [dx (j.train i), dd, h.d_app.price, w, h'.price_twist, h.price_twist]
  refine ⟨?_, dq⟩
  change Price _ (c'.target i * (c'.sat i).q - c.target i * (c.sat i).q)
  dprice s.weight_pos [dy, dq, h.price_target i, (h.sat_plus i).price]

private theorem slide_swarm (T) : Price s.bandN (c'.swarm T - c.swarm T) := by
  rw [Split.swarm, Split.swarm, ← sum_sub_distrib]
  exact Price.sum fun i _ => h.slide_sat h' g i

private theorem slide_leaf : Price s.bandN (c'.leaf l - c.leaf l) := by
  rw [leaf_eq, leaf_eq, sub_sub_sub_comm]
  have x : Price s.bandN (c'.X l - c.X l) :=
    ⟨g.still, show Price _ ((c'.X l).q - (c.X l).q) from by rw [g.q, sub_self]; exact .zero⟩
  exact x.sub (h.slide_swarm h' g _)

private theorem slide_moving :
    ExactPrice (s.ny 0.3) ((c'.leaf k).b - (c.leaf k).b) ∧
    Price s.bandN ((c'.leaf k).q - (c.leaf k).q) := by
  let w := row j k N
  have e : c'.leaf k - c.leaf k =
      (c'.X k - c.X k) - (c'.swarm w - c.swarm w) := by
    rw [leaf_eq, leaf_eq, sub_sub_sub_comm]
  change ExactPrice _ (c'.leaf k - c.leaf k).b ∧ Price _ (c'.leaf k - c.leaf k).q
  rw [e]
  refine ⟨g.moving.sub ((h.slide_swarm h' g w).fst.high (by eprice [s.weight_pos])), ?_⟩
  change Price _ (((c'.X k).q - (c.X k).q)-_)
  rw [g.q, sub_self, zero_sub]
  exact (h.slide_swarm h' g w).snd.neg

private theorem slide_load (T) : Price s.bandN (c'.load l T - c.load l T) := by
  rw [Split.load, Split.load, add_sub_add_comm]
  exact (h.slide_leaf h' g).add (h.slide_swarm h' g _)

omit h h' g in
private theorem small_cone {x y : Coord} (nx : x.q ≠ 0) (ny : y.q ≠ 0)
    (px : Price 0 x.pitch) (py : Price 0 y.pitch) (e : Price s.bandN (x - y)) :
    Price s.bandN (x.cone - y.cone) := by
  rw [Coord.cone_secant nx ny]
  have b : Price s.bandN (x.b - y.b) := e.fst
  have q : Price s.bandN (x.q - y.q) := e.snd
  dprice s.weight_pos [px, py, b, q]

private theorem slide_one (T) :
    Price s.bandN (c'.V (singletonAt l T) - c.V (singletonAt l T)) := by
  have L {x y} (hx : Large s x) (hy : Large s y) :=
    small_cone (s := s) hx.ne hy.ne hx.pitch hy.pitch
  rw [V_one, V_one, sub_sub_sub_comm, add_sub_add_comm, ← sum_sub_distrib]
  refine ((L (h'.leaf_large _) (h.leaf_large _) (h.slide_leaf h' g)).add
    (Price.sum ?_)).sub (L (h'.load_large _ _) (h.load_large _ _) (h.slide_load h' g T))
  intro i _
  exact small_cone (h'.sat_plus i).ne (h.sat_plus i).ne
    (h'.sat_pitch i ▸ h'.price_target i) (h.sat_pitch i ▸ h.price_target i) (h.slide_sat h' g i)

end OK

/-- Gain from a merge. -/
def gain (x y : Coord) := x.q * y.q / (x.q + y.q) * (x.pitch - y.pitch) ^ 2

private theorem gain_chord {x y x' y' : Coord}
    (lx : Large s x) (ly : Large s y)
    (q : ExactPrice (-s.bandN) (x.q + y.q))
    (gap : ExactPrice 0 (x.pitch - y.pitch))
    (move : ExactPrice (s.ny 0.3) (x'.b - x.b)) (dx : Price s.bandN (x'.q - x.q))
    (still : Price s.bandN (y' - y)) :
    ExactPrice (s.ny 0.3) (gain x' y' - gain x y) := by
  have by' : Price s.bandN (y'.b - y.b) := still.fst
  have dy : Price s.bandN (y'.q - y.q) := still.snd
  have eg : ExactPrice (s.ny 1.3) ((x'.pitch - y'.pitch) - (x.pitch - y.pitch)) := by
    have ep : ExactPrice (s.ny 1.3) (x'.pitch - x.pitch) := by
      rw [Coord.pitch, Coord.pitch, show x'.b / x'.q - x.b / x.q =
        (x'.b - x.b) / x'.q + x.b * (x'.q⁻¹ - x.q⁻¹) by simp only [div_eq_mul_inv]; ring]
      dprice s.weight_pos [lx.b, lx.charge, move, dx]
    rw [sub_sub_sub_comm]
    dprice s.weight_pos [ep, lx.b, lx.charge, ly.b, ly.charge, move, dx, by', dy]
  have es : ExactPrice (s.ny 1.3) ((x'.pitch - y'.pitch) ^ 2 - (x.pitch - y.pitch) ^ 2) := by
    rw [sq_sub_sq, show ∀ a b : K, a + b = a - b + 2 * b by intros;ring]
    dprice s.weight_pos [eg, gap]
  unfold gain
  rw [show ∀ a b d e : K, a * b - d * e = a * (b - e) + (a - d) * e by intros;ring]
  dprice s.weight_pos [lx.charge, ly.charge, q, gap, dx, dy, es]

namespace OK

variable {t : ℝ} {c c' : Split s j} (h : c.OK t) (h' : c'.OK t)
include h

theorem gain_two {k l} (hne : k ≠ l) (T) : c.V (disjSum {k, l} T) =
    c.V (singletonAt l T) + gain (c.leaf k) (c.load l T) := by
  have q : (c.leaf k).q + (c.load l T).q ≠ 0 := (h.two_large hne _).ne
  rw [V_eq, V_one, gain, ← Coord.cone_add (h.leaf_large _).ne (h.load_large _ _).ne q,
      total_two _ hne, sum_disjSum, sum_pair hne]
  simp only [legs_inl, legs_inr]; abel

include h'
theorem pair_chord {k l} (hne : k ≠ l) (g : Slide c c' k l) (T) :
    ExactPrice (s.ny 0.3) (c'.V (disjSum {k, l} T) - c.V (disjSum {k, l} T)) := by
  rw [h.gain_two hne, h'.gain_two hne, add_sub_add_comm, add_comm]
  obtain ⟨b, q⟩ := h.slide_moving h' g
  refine (gain_chord (h.leaf_large k) (h.load_large l T)
    (h.two_large hne T).charge ?_ b q (h.slide_load h' g T)).add
      ((h.slide_one h' g T).high (by eprice [s.weight_pos]))
  refine transfer (h.sep _ _ hne).exactPrice ?_
  rw [sub_sub_sub_comm]
  exact (((h.large _).shift (h.leaf k)).sub ((h.large _).shift (h.load l T))).high
    (by eprice [s.weight_pos])

end OK

/-- The data on owner legs are identical. -/
structure Tie (c c' : Split s j) : Prop where
  u : c'.u = c.u
  X (i) : Owned i → c'.X i = c.X i

namespace Tie

variable {c c' : Split s j} (g : Tie c c')
include g

theorem d : c'.d = c.d := by
  rw [Split.d, g.X right (.inr rfl), g.X left (.inl rfl), g.u]; rfl

theorem R : c'.R = c.R := by rw [Split.R, g.d]; rfl

theorem twist : c'.twist = c.twist := by
  rw [Split.twist, g.u, g.R, g.X right (.inr rfl), g.X left (.inl rfl)]; rfl

theorem target (i) : c'.target i = c.target i := by
  rw [Split.target, g.X _ (owner _ _), g.u, g.d, g.twist]; rfl

theorem split (x i) : c'.split x i = c.split x i := by
  simp only [Split.split, cost, g.target]

theorem chain {k} (hk : Owned k) (v) : c'.chain k v = c.chain k v := by
  induction v using Fin.reverseInduction with
  | last => rw [last, last, g.X _ hk]
  | cast _ ih => rw [castSucc, castSucc, ih, g.split]

theorem leaf {k} (hk : Owned k) : c'.leaf k = c.leaf k := g.chain hk _
theorem through (i) : c'.through i = c.through i := g.chain (owner _ _) _
theorem sat : c'.sat = c.sat := by funext i; rw [Split.sat, g.through, g.split]; rfl
theorem swarm (T) : c'.swarm T = c.swarm T := by rw [Split.swarm, g.sat]; rfl
end Tie

structure Sweep (c c' : Split s j) (k : Principal) : Prop extends Tie c c' where
  q : (c'.X k).q = (c.X k).q
  moving : ExactPrice (s.ny 0.3) ((c'.X k).b - (c.X k).b)

/-- Variance shift in a useful range for the rational-stage test. -/
def Chord (s : Stage) (a : K) : Prop :=
  Price (s.ny 0.2) a ∧ Low (s.ny 2.8) a

theorem Chord.neg {a} (h : Chord s a) : Chord s (-a) := ⟨h.1.neg, h.2.neg⟩

namespace OK

variable {t : ℝ} {c c' c'' : Split s j} {k : Principal} (h : c.OK t)
include h

theorem gain_lone (hk : ¬ Owned k) {T} (ht : T.Nonempty) :
    c.V (singletonAt k T) = variance c.sat T + gain (c.X k) (c.swarm T) := by
  have q : (c.leaf k).q + (c.swarm T).q ≠ 0 := (h.load_large k T).ne
  rw [← c.other hk, gain, ← Coord.cone_add (h.leaf_large k).ne (h.swarm_plus ht).ne q,
      V_one, variance]
  unfold Split.load Split.swarm; abel

theorem pitch_sweep (g : Sweep c c' k) :
    ExactPrice (s.ny 1.3) ((c'.X k).pitch - (c.X k).pitch) := by
  rw [Coord.pitch, Coord.pitch, g.q, ← sub_div]
  dprice s.weight_pos [g.moving, h.charge k]

private theorem chord_low (h' : c'.OK t) (g : Sweep c c' k) (hk : ¬ Owned k)
    {T} (ht : T.Nonempty)
    (l : Low (s.ny 1.3) (((c'.X k).pitch - (c.swarm T).pitch) +
      ((c.X k).pitch - (c.swarm T).pitch))) :
    Chord s (c'.V (singletonAt k T) - c.V (singletonAt k T)) := by
  rw [h'.gain_lone hk ht, h.gain_lone hk ht, g.swarm, g.sat, add_sub_add_left_eq_sub,
    gain, gain, g.q, ← mul_sub, sq_sub_sq, sub_sub_sub_cancel_right]
  unfold Chord
  dprice s.weight_pos [l, h.pitch_sweep g, h.charge k, h.pitch k,
    (h.swarm_plus ht).toExactPrice, h.swarm_pitch ht]

theorem chord_three (h' : c'.OK t) (h'' : c''.OK t) (hk : ¬ Owned k)
    (g : Sweep c c' k) (g' : Sweep c c'' k) (g'' : Sweep c' c'' k)
    {T} (ht : T.Nonempty) :
    Chord s (c'.V (singletonAt k T) - c.V (singletonAt k T)) ∨
    Chord s (c''.V (singletonAt k T) - c.V (singletonAt k T)) := by
  refine Or.imp (h.chord_low h' g hk ht) (h.chord_low h'' g' hk ht) ?_
  unfold Low
  by_contra! bad
  have e := bad.2.sub bad.1
  rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] at e
  exact (h'.pitch_sweep g'').low e

end OK

end Split

/-! ## A finite rectangular sieve -/

section
omit [Zoom] [Request] [Design] [Forecast]

abbrev Grid (D : Type) (n : ℕ) := D → Fin n

/-- Along one coordinate in increasing order. -/
structure Along {D : Type} {n : ℕ} (i : D) (x y : Grid D n) : Prop where
  lt : x i < y i
  rest (j : D) : j ≠ i → x j = y j

variable {D : Type} {n : ℕ}

theorem Along.trans {x y z : Grid D n} {i}
    (a : Along i x y) (b : Along i y z) : Along i x z :=
  ⟨a.lt.trans b.lt, fun _ h => (a.rest _ h).trans (b.rest _ h)⟩

private theorem writeStep [DecidableEq D] (x : Grid D n) (i : D)
    {t u : Fin n} (h : t < u) :
    Along i (Function.update x i t) (Function.update x i u) where
  lt := by simpa
  rest _ ne := by simp [ne]

/-- One coordinate sees an obstruction at most twice on each line. -/
def Thin (P : Grid D n → Prop) : Prop :=
  ∃ i, ∀ x y z, Along i x y → Along i y z → P x → P y → ¬ P z

variable [Fintype D]

private theorem Thin.sum [DecidableEq D] {P : Grid D n → Prop} [DecidablePred P]
    (h : Thin P) :
    ∑ x, (if P x then n else 0) ≤ ∑ _ : Grid D n, 2 := by
  obtain ⟨i, hi⟩ := h
  let f : Grid D n × Fin n → Grid D n × Fin n :=
    fun (x, t) => (Function.update x i t, x i)
  let e := Function.Involutive.toPerm f (by intro ⟨x, t⟩; simp [f])
  have eq := Equiv.sum_comp e (fun p => if P p.1 then 1 else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  have rhs (x) : ∑ _ : Fin n, (if P x then 1 else 0) = if P x then n else 0 := by
    split <;> simp
  simp only [rhs] at eq
  rw [← eq]
  refine sum_le_sum fun x _ => ?_

  let s := univ.filter (fun t => P (Function.update x i t))
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  change s.card ≤ 2
  by_contra! bad
  let r := s.orderEmbOfFin rfl
  have p (t) : P (Function.update x i (r t)) :=
    (mem_filter.mp (show r t ∈ s by simp [r])).2
  let a : Fin s.card := ⟨0, by omega⟩
  let b : Fin s.card := ⟨1, by omega⟩
  let c : Fin s.card := ⟨2, bad⟩
  exact hi _ _ _
    (writeStep _ _ (r.strictMono (show a < b from Nat.lt_succ_self _)))
    (writeStep _ _ (r.strictMono (show b < c from Nat.lt_succ_self _)))
    (p a) (p b) (p c)

private theorem sieve {ι : Type} [Fintype ι] (P : ι → Grid D n → Prop)
    (h : ∀ i, Thin (P i)) (width : 2 * Fintype.card ι < n) :
    ∃ x, ∀ i, ¬ P i x := by
  classical
  let : NeZero n := ⟨by omega⟩
  by_contra! bad
  apply lt_irrefl (∑ _ : Grid D n, n)
  calc
    _ ≤ ∑ x, ∑ i, if P i x then n else 0 := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨i, p⟩ := bad x
      simpa [p] using single_le_sum (f := fun i => if P i x then n else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ ≤ ∑ _ : ι, ∑ _ : Grid D n, 2 := by
      rw [sum_comm]; exact sum_le_sum fun i _ => (h i).sum
    _ < _ := by
      rw [sum_comm]
      refine sum_lt_sum_of_nonempty univ_nonempty fun x _ => ?_
      simpa [mul_comm] using width

end

/-! ## Simultaneous tests -/

namespace Split

variable {D : Type} {n : ℕ}

structure Race (t : ℝ) (c : Grid D n → Split s j) : Prop where
  ok (x) : (c x).OK t
  open_axis : ∃ i, ∀ x y, Along i x y → Plus (s.ny 0.5) ((c y).u - (c x).u)
  sweep (k) : ¬ Owned k → ∃ i, ∀ x y, Along i x y → Sweep (c x) (c y) k
  slide (k l) : k ≠ l → ∃ i, ∀ x y, Along i x y → Slide (c x) (c y) k l

namespace Race

variable {t : ℝ} {c : Grid D n → Split s j} (h : Race t c)
include h

theorem across {I} (hi : Minority I) (wide : ¬ Single j I) :
    ∃ i, ∀ x y z, Along i x y → Along i y z →
      Chord s ((c y).V I - (c x).V I) ∨ Chord s ((c z).V I - (c x).V I) := by
  obtain ⟨w, hw⟩ := h.open_axis
  have lt : s.ny 0.5 < s.bandN := by eprice [s.weight_pos]
  obtain ⟨T, ⟨rfl, ht⟩ | ⟨k, rfl, ht⟩ | ⟨k, l, rfl, hne⟩⟩ := hi.cases
  · refine ⟨w, fun x y _ a _ => .inl ?_⟩
    have e := (h.ok x).sat_chord (h.ok y) lt (hw _ _ a) ht
    unfold Chord
    dprice s.weight_pos [e]
  · by_cases hk : Owned k
    · refine ⟨w, fun x y _ a _ => .inl ?_⟩
      have off : ∃ i ∈ T, j.train i ≠ k := by
        by_contra! bad
        exact wide ⟨k, T, rfl, ht, bad⟩
      have e := (h.ok x).off_chord (h.ok y) lt (hw _ _ a) hk off
      unfold Chord
      dprice s.weight_pos [e]
    obtain ⟨i, g⟩ := h.sweep _ hk
    refine ⟨i, fun x y z a b => (h.ok x).chord_three (h.ok y) (h.ok z)
      hk (g _ _ a) (g _ _ (a.trans b)) (g _ _ b) ht⟩
  · obtain ⟨i, g⟩ := h.slide _ _ hne
    refine ⟨i, fun x y _ a _ => .inl ?_⟩
    have e := (h.ok x).pair_chord (h.ok y) hne (g _ _ a) T
    unfold Chord
    dprice s.weight_pos [e]

end Race

end Split

/-! ## Liftable rounding and comparison, on discrete index sets

Values exactly halfway between two integers may round either way.
Likewise comparisons at equality may come out either way. Allowing
this, the outputs can be chosen liftable.
-/

section
omit [Request] [Design] [Forecast]

open Ultra

variable {A R : Type} [Reps A R] [DiscreteZ A]

omit [Zoom] in
private theorem lifts_on_reps {B S : Type} [Reps B S] {f : A → B} (g : Hy (R → S))
    (h : ∀ a, Reads (f a) (g (rep a))) : Lifts f :=
  ⟨g, fun a _ _ hx => (h a).congr (((Reads.rep a).ev_eq hx).mono fun e => congrArg _ e)⟩

theorem rounded {f : A → K} (h : Lifts f) :
    ∃ z : A → K, Lifts z ∧ ∀ a, IntK (z a) ∧ |f a - z a| ≤ 1 / 2 := by
  let g : Hy (R → ℝ) := fun r => round (h.model r)
  have ex (a) : ∃ z : K, Reads z (g (rep a)) ∧ IntK z ∧ |f a - z| ≤ 1 / 2 := by
    let x : Hy ℝ := h.model (rep a)
    have hx : Reads (f a) x := h.models (Set.mem_univ a) (.rep a)
    have half : Reads (1 / 2 : K) (1 / 2) := Reads.one.div (.ofNat 2) two_ne_zero
    have hm : Moderate (x - (round x : ℝ)) :=
      half.moderate.of_bound (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
    have mg : Moderate (g (rep a)) := by
      simpa only [sub_sub_cancel] using hx.moderate.sub hm
    obtain ⟨z, hz⟩ := mg.exists_value
    exact ⟨z, hz, ⟨round x, hz⟩, (hx.sub hz).abs.le half (.of_forall (abs_sub_round _))⟩
  choose z hz hz' using ex
  exact ⟨z, lifts_on_reps g hz, hz'⟩

theorem le_mask {f g : A → K} (h : Lifts f) (k : Lifts g) :
    ∃ P, Lifts P ∧ ∀ a, (P a → f a ≤ g a) ∧ (¬ P a → g a ≤ f a) := by
  let m : Hy (R → Prop) := fun r => h.model r ≤ k.model r
  refine ⟨fun a => Ev (m (rep a)), lifts_on_reps m (fun _ => reads_prop_iff.mpr .rfl), ?_⟩
  intro a
  have ha := h.models (Set.mem_univ a) (.rep a)
  have ka := k.models (Set.mem_univ a) (.rep a)
  exact ⟨ha.le ka, fun hp => ka.le ha ((ev_not.mpr hp).mono fun p => le_of_not_ge p)⟩

end

/-- A test includes choices of leaf and slot spin. -/
abbrev Shout (N : ℕ) := Option (Quire N) → Bool

omit [Zoom] [Request] [Design] [Forecast] in
def parity (b : Bool) : ℤ := if b then 1 else -1

omit [Zoom] [Request] [Design] [Forecast] in
def turn (I : Finset (Quire N)) (f : Shout N) :=
  parity (f none) - ∑ i ∈ I, parity (f (some i))

/-- Discrepancy test at an integer lattice point. Multiplication
by twice the stage denominator suppresses all oscillator taxes. -/
def knock (s : Stage) (z : K) (k : ℤ) := 2 * s.Q * (-s.c * z + k * s.Ω)

def OpenGap (s : Stage) (x : K) : Prop :=
  ∀ z, IntK z → Low (s.ny 4) (x - z)

omit [Request] [Design] [Forecast] in
private theorem nearest {x a b : K} (ha : IntK a) (hb : IntK b) (near : |x - a| ≤ 1 / 2) :
    |x - a| ≤ |x - b| := by
  by_cases eq : a = b
  · rw [eq]
  by_contra! bad
  have ⟨_, _⟩ := abs_lt.mp (bad.trans_le near)
  rw [abs_le] at near
  rcases lt_or_gt_of_ne eq with h | h
  · linarith [ha.add_one_le hb h]
  · linarith [hb.add_one_le ha h]

def Closed (s : Stage) (x : K) : Prop :=
  ∃ z, IntK z ∧ Price (s.ny 4) (x - z)

theorem red_flag (s : Stage) {A R : Type} [Reps A R] [DiscreteZ A]
    {x : A → K} (hx : Lifts x) :
    ∃ P, Lifts P ∧ ∀ a, (P a → Closed s (x a)) ∧ (¬ P a → OpenGap s (x a)) := by
  obtain ⟨z, lz, hz⟩ := rounded hx
  obtain ⟨P, lp, h⟩ := le_mask ((hx.sub lz).abs) (.const (mon (s.ny 4)))
  refine ⟨P, lp, fun a => ⟨fun p => ⟨z a, (hz a).1, ?_⟩, fun np b hb => ?_⟩⟩
  · exact (Price.mon _).of_abs_le (((h a).1 p).trans (le_abs_self _))
  apply (ExactPrice.mon _).low.of_abs_le
  rw [abs_of_pos (mon_pos _)]
  exact ((h a).2 np).trans (nearest (hz a).1 hb (hz a).2)

/- A high-priced integer must vanish. -/

omit [Request] [Design] [Forecast] in
theorem int_high {x : K} (i : IntK x) (h : High 0 x) : x = 0 := by
  have a := h.abs_lt (ExactPrice.one (A:=K)).low
  rw [abs_one, abs_lt] at a
  rcases lt_trichotomy x 0 with neg | e | pos
  · linarith [i.add_one_le .zero neg]
  · exact e
  · linarith [IntK.zero.add_one_le i pos]

theorem Q_exact (hs : s.Valid) : ExactPrice (s.fy (-s.ν)) s.Q := by
  dprice s.weight_pos [hs.Q_price, hs.Q_inv_price, hs.Q_pos.ne']

namespace Split

private theorem chord_closed (hs : s.Valid) (g : Bounds s.toPlane)
    {x y : K} {k : ℤ} (hx : Closed s (knock s x k)) (hy : Closed s (knock s y k))
    (c : Chord s (y - x)) : False := by
  obtain ⟨u, iu, hx⟩ := hx
  obtain ⟨v, iv, hy⟩ := hy
  have d := hy.sub hx
  rw [sub_sub_sub_comm, knock, knock, ← mul_sub, add_sub_add_right_eq_sub, ← mul_sub] at d
  have both : High 0 (2 * s.Q * (-s.c * (y - x))) ∧ Low (s.ny 3) (2 * s.Q * (-s.c * (y - x))) := by
    dprice s.weight_pos [Q_exact hs, g.c.exactPrice, c.1, c.2]
  have z := both.1.sub (d.high (by eprice [s.weight_pos]))
  rw [sub_sub_cancel] at z
  rw [int_high (iv.sub iu) z, sub_zero] at d
  exact both.2 (d.high (by eprice [s.weight_pos]))

abbrev Trial (j : Jig N) :=
  {I : Finset (Quire N) // Minority I ∧ ¬ Single j I} × Shout N

def width (j : Jig N) := 2 * Nat.card (Trial j) + 1

def Safe (c : Split s j) : Prop :=
  ∀ I, Minority I → ¬ Single j I →
    ∀ f, OpenGap s (knock s (c.V I) (turn I f))

variable {A R : Type} [Reps A R] {t : ℝ}

omit [Zoom] [Request] [Design] [Forecast] in
private theorem lifts_all {ι : Type} [Fintype ι] {P : ι → A → Prop}
    (h : ∀ i, Lifts (P i)) : Lifts (fun a => ∀ i, P i a) := by
  classical
  have aux (S : Finset ι) : Lifts (fun a => ∀ i ∈ S, P i a) := by
    induction S using Finset.induction_on with
    | empty => simp; exact .const _
    | insert i _ _ ih =>
      simp only [forall_mem_insert]
      exact (h i).and ih
  simpa using aux univ

private theorem family_pick {ι : Type} [Fintype ι] [Nonempty ι]
    (c : ι → A → Split s j) (fam : ∀ i, Family t (c i))
    (P : ι → A → Prop) (lp : ∀ i, Lifts (P i)) (cov : ∀ a, ∃ i, P i a) :
    ∃ f : A → ι, Family t (fun a => c (f a) a) ∧ ∀ a, P (f a) a := by
  classical
  have aux (S : Finset ι) :
      ∃ f : A → ι, Lifts (fun a => (c (f a) a).X) ∧ Lifts (fun a => (c (f a) a).u) ∧
        ∀ a, (∃ i ∈ S, P i a) → P (f a) a := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.ofNonempty, (fam _).X, (fam _).u, by simp⟩
    | insert i S _ ih =>
      obtain ⟨f, lx, lu, good⟩ := ih
      refine ⟨fun a => if P i a then i else f a, ?_, ?_, ?_⟩
      · refine ((lp i).if_then_else (fam i).X lx).congr ?_
        intro a _; beta_reduce; split <;> rfl
      · refine ((lp i).if_then_else (fam i).u lu).congr ?_
        intro a _; beta_reduce; split <;> rfl
      · rintro a ⟨v, hv, p⟩
        beta_reduce
        split
        · assumption
        · rcases mem_insert.mp hv with rfl | hv
          · contradiction
          · exact good a ⟨v, hv, p⟩
  obtain ⟨f, lx, lu, h⟩ := aux univ
  exact ⟨f, ⟨fun a => (fam _).ok a, lx, lu⟩, fun a => h a (by simpa using cov a)⟩

/-- Liftably choose a jigging on which all the multi-chain tests have a gap. -/
theorem race_safe [DiscreteZ A] {D : Type} [Finite D] (hs : s.Valid)
    (c : Grid D (width j) → A → Split s j)
    (fam : ∀ x, Family t (c x)) (race : ∀ a, Race t (fun x => c x a)) :
    ∃ c' : A → Split s j, Family t c' ∧ (∀ a, (c' a).Safe) ∧
      ∀ a, ∃ x, c' a = c x a := by
  classical
  let := Fintype.ofFinite D
  let : NeZero (width j) := ⟨Nat.succ_ne_zero _⟩
  let value (x) (v : Trial j) (a) := knock s ((c x a).V v.1.1) (turn v.1.1 v.2)
  have l (x v) : Lifts (value x v) :=
    .mul (.const _) (.add (.mul (.const _) ((fam x).var v.1.2.1)) (.const _))
  choose B lB spec using fun x v => red_flag s (l x v)

  have cov (a) : ∃ x, ∀ v, ¬ B x v a := by
    refine sieve (fun v x => B x v a) ?_ (by simp [width, Nat.card_eq_fintype_card])
    intro v
    obtain ⟨i, h⟩ := (race a).across v.1.2.1 v.1.2.2
    refine ⟨i, ?_⟩
    intro x y z xy yz bx by' bz
    have nope {w} := chord_closed (y := w) hs ((fam x).ok a).bounds ((spec _ _ _).1 bx)
    rcases h x y z xy yz with m | m
    · exact nope ((spec _ _ _).1 by') m
    · exact nope ((spec _ _ _).1 bz) m
  obtain ⟨f, h, hf⟩ := family_pick c fam (fun x a => ∀ v, ¬ B x v a)
    (fun x => lifts_all (fun v => (lB x v).not)) cov
  refine ⟨_, h, ?_, fun a => ⟨_, rfl⟩⟩
  intro a I hi hw u
  let v : Trial j := (⟨I, hi, hw⟩, u)
  exact (spec (f a) v a).2 (hf a v)

end Split
end

/-!
# Adjusting the principal legs

Pitch moves at fixed charge.

* A pivot pair (without trains) to restore transverse energy.
* A finite grid of small triple moves, with energy restored.
* Output: a split with the simultaneous arithmetic gaps, at
  prescribed total conic energy.
-/

open scoped ZoomCalc.ZMove
open ZoomCalc Plane Det

open Finset

variable [Zoom]

/-- Conic energy on the five-leg hub. -/
def energy (X : Hub) := ∑ i, (X i).cone

/-- Transverse shift. -/
def addB (X : Hub) (v : Principal → K) : Hub :=
  fun i => ((X i).b + v i, (X i).q)

/-- Controlled recoil at fixed momentum and fixed charges. -/
structure Recoil (X Y : Hub) (D : K) (p : ℝ) : Prop where
  q (i) : (Y i).q = (X i).q
  shift (i) : Price p (Y i - X i)
  total : ∑ i, Y i = ∑ i, X i
  energy : energy Y = energy X + D

variable {X Y Z : Hub} {D D' : K} {p : ℝ}

theorem Recoil.trans (h : Recoil X Y D p) (k : Recoil Y Z D' p) :
    Recoil X Z (D + D') p where
  q i := (k.q i).trans (h.q i)
  shift i := by simpa using (k.shift i).add (h.shift i)
  total := k.total.trans h.total
  energy := by rw [k.energy, h.energy, add_assoc]

theorem Recoil.mono {p' : ℝ} (h : Recoil X Y D p) (lt : p' ≤ p) :
    Recoil X Y D p' :=
  ⟨h.q, fun i => (h.shift i).mono lt, h.total, h.energy⟩

private theorem recoil_of {v : Principal → K} (small : ∀ i, Price p (v i))
    (tot : ∑ i, v i = 0) (en : energy (addB X v) = energy X + D) :
    Recoil X (addB X v) D p where
  q _ := rfl
  energy := en
  shift i :=
    ⟨show Price p ((X i).b + v i - (X i).b) by simpa using small i,
     show Price p ((X i).q - (X i).q) by rw [sub_self]; exact .zero⟩
  total := by
    apply Prod.ext
    · simp [Prod.fst_sum, addB, sum_add_distrib, tot, Coord.b]
    · simp [Prod.snd_sum, addB, Coord.q]

variable [Request] [Design] [Forecast] {s : Stage}

theorem Sound.recoil (h : Sound s X) (k : Recoil X Y D 0) :
    Sound s Y where
  charge i := k.q i ▸ h.charge i
  positive i g := k.q i ▸ h.positive i g
  pitch i := ((h.large i).near (k.shift i)).pitch
  pair i v g := by rw [k.q, k.q]; exact h.pair i v g
  sep i v g := by
    obtain ⟨y, hv, hy⟩ := h.sep i v g
    have p (l) := (h.large l).shift (k.shift l)
    have d := (((p i).sub (p v)).high (show 0 < s.bandN by eprice [s.weight_pos])).shadows
    rw [sub_sub_sub_comm] at d
    exact ⟨y, by simpa using d.add hv, hy⟩

def spike (k : Principal) (a : K) (i : Principal) := if i = k then a else 0

section
omit [Request] [Design] [Forecast]

private theorem sum_spike (k) (a) : ∑ i, spike k a i = a := by simp [spike]
private theorem mul_spike (k) (a) (f : Principal → K) :
    ∑ i, f i * spike k a i = f k * a := by simp [spike]
private theorem spike_price {a} (pa : Price p a) (k) (i) : Price p (spike k a i) := by
  unfold spike; split; exact pa; exact .zero

/-- Pivot pair correction. -/
def tweak (X : Hub) (D : K) :=
  Motion.swap (X 3).q (X 4).q ((X 3).pitch - (X 4).pitch) D

def refit (X : Hub) (D : K) :=
  addB X fun i => spike 3 (tweak X D) i - spike 4 (tweak X D) i

private theorem refit_else (X) (D) {i} (h3 : i ≠ 3) (h4 : i ≠ 4) :
    refit X D i = X i := by
  simp [refit, addB, spike, h3, h4, Coord.b, Coord.q]

theorem refit_owned (X) (D) {i} (hi : Owned i) :
    refit X D i = X i := by
  rcases hi with rfl | rfl <;> exact refit_else _ _ (by decide) (by decide)

end

theorem Sound.refit_spec (h : Sound s X) (hp : 0 ≤ p) (d : Price p D) :
    Recoil X (refit X D) D p := by
  have gap := (h.sep 3 4 (by decide)).exactPrice.low
  have pc : Price p (tweak X D) := by
    rw [tweak]
    simpa using Motion.price_swap (q := (X 3).q) (p := (X 4).q) gap d
  refine recoil_of (fun i => (spike_price pc 3 i).sub (spike_price pc 4 i))
    (by rw [sum_sub_distrib, sum_spike, sum_spike, sub_self]) ?_
  change energy (refit X D) = _
  have e : (refit X D 3).cone + (refit X D 4).cone = (X 3).cone + (X 4).cone + D := by
    have hp' : 2 * 0 + -s.bandN < p :=
      lt_of_lt_of_le (by eprice [s.weight_pos]) hp
    have w := Motion.swap_spec (h.charge 3).low (h.charge 4).low gap d hp' rfl
    simpa [refit, addB, spike, tweak, Coord.cone, Coord.b, Coord.q, sub_eq_add_neg] using w

  let T : Finset Principal := univ \ {3, 4}
  have split (Y : Hub) : energy Y = (∑ i ∈ T, (Y i).cone) + ((Y 3).cone + (Y 4).cone) := by
    have a := sum_sdiff (f := fun i => (Y i).cone) (subset_univ {3, 4})
    rw [sum_pair (by decide)] at a
    exact a.symm
  rw [split, split X, e, ← add_assoc]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have h34 : i ≠ 3 ∧ i ≠ 4 := by simpa [T] using hi
  rw [refit_else X D h34.1 h34.2]

variable {A R : Type} [Reps A R]

omit [Request] [Design] [Forecast] in
private theorem lifts_spike {v : A → K} (l : Lifts v) (k i) :
    Lifts (fun a => spike k (v a) i) := by
  by_cases e : i = k
  · simpa [spike, e] using l
  · simp only [spike, e, ↓reduceIte]; exact .const _

theorem lifts_refit {x : A → Hub} {d : A → K} (lx : Lifts x) (ld : Lifts d)
    (h : ∀ a, Sound s (x a)) :
    Lifts (fun a => refit (x a) (d a)) := by
  have q (i) : Lifts (fun a => (x a i).q) := by unfold Coord.q; zmove [lx]
  have y (i) : Lifts (fun a => (x a i).pitch) := by
    zmove [Coord.lifts_pitch, lx]; exact fun a _ => ((h a).large _).ne

  have ne (i a) := ((h a).large i).ne
  have l : Lifts (fun a => tweak (x a) (d a)) :=
    Motion.liftsOn_swap (q 3) (q 4) ((y 3).sub (y 4)) ld (fun a _ => ne _ a)
      (fun a _ => ne _ a) (fun a _ => ((h a).sep 3 4 (by decide)).ne)
  apply LiftsOn.pi
  intro i
  have b : Lifts (fun a => (x a i).b) := by unfold Coord.b; zmove [lx]
  exact .pair (b.add ((lifts_spike l 3 i).sub (lifts_spike l 4 i))) (q i)

/-! ## Triple grid -/

abbrev Triplet := Principal × Principal × Principal

/-- Tangent kick. -/
def swing (X : Hub) (t : Triplet) (i : Principal) :=
  spike t.1 ((X t.2.1).pitch - (X t.2.2).pitch) i +
  spike t.2.1 ((X t.2.2).pitch - (X t.1).pitch) i +
  spike t.2.2 ((X t.1).pitch - (X t.2.1).pitch) i

abbrev Panel (n : ℕ) := Grid (Option Triplet) n

variable {n : ℕ}

def nudge (s : Stage) (X : Hub) (x : Panel n) (i) :=
  ∑ t, (mon (s.ny 0.3) * (x (some t)).val) * swing X t i

def spill (s : Stage) (X : Hub) (x : Panel n) :=
  ∑ i, (nudge s X x i) ^ 2 / (X i).q

def first (s : Stage) (X : Hub) (x : Panel n) :=
  addB X (nudge s X x)

def kick (s : Stage) (X : Hub) (x : Panel n) :=
  refit (first s X x) (-spill s X x)

section
omit [Request] [Design] [Forecast]

private theorem swing_sum (X : Hub) (t : Triplet) : ∑ i, swing X t i = 0 := by
  simp only [swing, sum_add_distrib, sum_spike]; abel

private theorem swing_dot (X : Hub) (t : Triplet) :
    ∑ i, (X i).pitch * swing X t i = 0 := by
  let f i := (X i).pitch
  change ∑ i, f i * _ = _
  simp only [swing, mul_add, sum_add_distrib, mul_spike]
  unfold f; ring

private theorem index_gap {u v : Fin n} (lt : u < v) :
    Plus 0 ((v.val : K) - u.val) := by
  simpa using Plus.real (sub_pos.mpr (Nat.cast_lt.mpr lt))
end

private theorem nudge_sum (s : Stage) (X : Hub) (x : Panel n) :
    ∑ i, nudge s X x i = 0 := by
  unfold nudge
  rw [sum_comm]
  simp only [← mul_sum, swing_sum, mul_zero, sum_const_zero]

private theorem nudge_dot (s : Stage) (X : Hub) (x : Panel n) :
    ∑ i, (X i).pitch * nudge s X x i = 0 := by
  simp only [nudge, mul_sum, mul_left_comm (X _).pitch (mon _ * _)]
  rw [sum_comm]
  simp only [← mul_sum, swing_dot, mul_zero, sum_const_zero]

private theorem first_energy (s : Stage) (X : Hub) (x : Panel n) :
    energy (first s X x) = energy X + spill s X x := by
  have eq (i) : (first s X x i).cone =
      (X i).cone + 2 * ((X i).pitch * nudge s X x i) + (nudge s X x i) ^ 2 / (X i).q := by
    simp only [first, addB, Coord.cone, Coord.pitch, Coord.b, Coord.q]; ring
  unfold energy spill
  simp only [eq, sum_add_distrib, ← mul_sum, nudge_dot, mul_zero, add_zero]

namespace Sound

variable (h : Sound s X)
include h

private theorem nudge_price (x : Panel n) (i) : Price 0 (nudge s X x i) := by
  have sw (t) : Price 0 (swing X t i) := by
    unfold swing
    repeat' first | apply Price.add | apply spike_price | exact (h.pitch _).sub (h.pitch _)
  refine Price.sum fun t _ => ?_
  dprice s.weight_pos [sw t, (Price.natCast (x (some t)).val : Price 0 (_ : K))]

private theorem first_ok (x : Panel n) : Recoil X (first s X x) (spill s X x) 0 :=
  recoil_of (h.nudge_price x) (nudge_sum s X x) (first_energy s X x)

private theorem kick_refit (x : Panel n) :
    Recoil (first s X x) (kick s X x) (-spill s X x) s.bandN := by
  have p : Price s.bandN (spill s X x) := by
    refine Price.sum fun i _ => ?_
    dprice s.weight_pos [h.nudge_price x i, h.charge i]
  exact (h.recoil (h.first_ok x)).refit_spec (by eprice [s.weight_pos]) p.neg

theorem kick_ok (x : Panel n) : Recoil X (kick s X x) 0 0 := by
  simpa using (h.first_ok x).trans ((h.kick_refit x).mono (by eprice [s.weight_pos]))

variable {x y : Panel n} {t : Triplet} (a : Along (some t) x y)
include a

omit h in
private theorem delta (s : Stage) (X : Hub) (i) :
    nudge s X y i - nudge s X x i =
      (mon (s.ny 0.3) * ((y (some t)).val - (x (some t)).val)) * swing X t i := by
  rw [nudge, nudge, ← sum_sub_distrib, sum_eq_single t]
  · rw [← sub_mul, ← mul_sub]
  · intro u _ ne
    rw [a.rest _ (by simpa using ne), sub_self]
  · simp

private theorem after (i) :
    Price s.bandN (((kick s X y i).b - (kick s X x i).b) -
      (mon (s.ny 0.3) * ((y (some t)).val - (x (some t)).val)) * swing X t i) := by
  have p (z : Panel n) : Price s.bandN ((kick s X z i).b - ((X i).b + nudge s X z i)) :=
    ((h.kick_refit z).shift i).fst
  have u := (p y).sub (p x)
  rwa [sub_sub_sub_comm, add_sub_add_left_eq_sub, delta a] at u

private theorem moving (ha : t.1 ≠ t.2.1) (hb : t.1 ≠ t.2.2) (hd : t.2.1 ≠ t.2.2) :
    ExactPrice (s.ny 0.3) ((kick s X y t.1).b - (kick s X x t.1).b) := by
  refine transfer ?_ ((h.after a t.1).high (by eprice [s.weight_pos]))
  simp only [swing, spike, ite_eq_right ha, ite_eq_right hb, ↓reduceIte, add_zero]
  simpa using (((Plus.mon (s.ny 0.3)).right (index_gap a.lt)).toExactPrice.mul
    (h.sep _ _ hd).exactPrice)

private theorem still (i) (sw : swing X t i = 0) :
    Price s.bandN ((kick s X y i).b - (kick s X x i).b) := by
  simpa [sw] using h.after a i

omit h in
private theorem fixed (s : Stage) (i) (sw : swing X t i = 0) (o : Owned i) :
    kick s X y i = kick s X x i := by
  have d := delta a s X i
  rw [sw, mul_zero, sub_eq_zero] at d
  rw [kick, kick, refit_owned _ _ o, refit_owned _ _ o]
  simp only [first, addB, d]

end Sound

omit [Zoom] [Request] [Design] [Forecast] in
private theorem draw (k l r : Principal) :
    ∃ a b : Principal, k ≠ a ∧ k ≠ b ∧ a ≠ b ∧ l ≠ a ∧ l ≠ b ∧ r ≠ a ∧ r ≠ b := by
  have c : 1 < (univ \ {k, l, r}).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have p := card_insert_le k {l, r}
    have q := card_insert_le l {r}
    rw [card_singleton] at q
    omega

  obtain ⟨a, ha, b, hb, n⟩ := one_lt_card.mp c
  simp at ha hb
  exact ⟨a, b, Ne.symm ha.1, Ne.symm hb.1, n, Ne.symm ha.2.1, Ne.symm hb.2.1,
    Ne.symm ha.2.2, Ne.symm hb.2.2⟩

theorem lifts_kick {x : A → Hub} (lx : Lifts x) (h : ∀ a, Sound s (x a))
    (d : Panel n) : Lifts (fun a => kick s (x a) d) := by
  have b (i) : Lifts (fun a => (x a i).b) := by unfold Coord.b; zmove [lx]
  have q (i) : Lifts (fun a => (x a i).q) := by unfold Coord.q; zmove [lx]
  have ne (i a) := ((h a).large i).ne
  have y (i) : Lifts (fun a => (x a i).pitch) := by
    zmove [Coord.lifts_pitch, lx]; exact fun a _ => ne i a
  have sw (t i) : Lifts (fun a => swing (x a) t i) := by
    unfold swing
    repeat' first | apply LiftsOn.add | apply lifts_spike | exact (y _).sub (y _)
  have u (i) : Lifts (fun a => nudge s (x a) d i) := by
    unfold nudge
    zmove [sw]
  have p : Lifts (fun a => spill s (x a) d) := by
    unfold spill
    zmove [u, q]
    intro i _ a _
    exact ne i a
  have f : Lifts (fun a => first s (x a) d) :=
    .pi fun i => .pair ((b i).add (u i)) (q i)
  exact lifts_refit f p.neg fun a => (h a).recoil ((h a).first_ok d)

/-! ## Harnessing the grid -/

namespace Jig

variable {N : ℕ}

def panelU (s : Stage) (j : Jig N) (x : Panel n) :=
  K.real j.base + mon (s.ny 0.5) * (x none).val

def panel (s : Stage) (j : Jig N) (X : Hub) (x : Panel n) : Split s j :=
  ⟨kick s X x, panelU s j x⟩

namespace Good

variable {j : Jig N} {t : ℝ} (g : j.Good t) (b : Bounds s.toPlane) (h : Sound s X)
include g b h

theorem panel_ok (x : Panel n) : (panel s j X x).OK t := by
  refine ⟨h.recoil (h.kick_ok x), ⟨g, ?_⟩, b⟩
  have p := (Price.mon (s.ny 0.5)).mul (Price.natCast (x none).val)
  simpa using! (Shadows.real j.base).add ((p.high (show 0 < _ by eprice [s.weight_pos])).shadows)

theorem panel_race : Split.Race t (panel (n := n) s j X) where
  ok := g.panel_ok b h
  open_axis := by
    refine ⟨none, fun x y z => ?_⟩
    simp only [panel, panelU, add_sub_add_left_eq_sub, ← mul_sub]
    exact (Plus.mon _).right (index_gap z.lt)

  sweep k hk := by
    obtain ⟨p, q, u, v, w, d, e, f, hq⟩ := draw k left right
    refine ⟨some (k, p, q), fun x y z =>
      ⟨⟨?_, ?_⟩, ((h.kick_ok y).q k).trans ((h.kick_ok x).q k).symm, h.moving z u v w⟩⟩
    · simp only [panel, panelU, z.rest none (by simp)]
    · intro i hi
      refine Sound.fixed z s i ?_ hi
      have ne : i ≠ k := by rintro rfl; exact hk hi
      rcases hi with rfl | rfl
      · simp [swing, spike, d, e, ne]
      · simp [swing, spike, f, hq, ne]
  slide k l ne := by
    obtain ⟨p, q, u, v, w, d, e, _, _⟩ := draw k l l
    refine ⟨some (k, p, q), fun x y z =>
      ⟨?_, fun i => ((h.kick_ok y).q i).trans ((h.kick_ok x).q i).symm,
        ?_, h.moving z u v w, h.still z l (by simp [swing, spike, d, e, ne.symm])⟩⟩
    · simp only [panel, panelU, z.rest none (by simp)]
    · intro i
      simpa using! ((h.kick_ok y).shift i).sub ((h.kick_ok x).shift i)

omit h in
/-- Choose splits with prescribed energy change at hub, without
changing momentum. The choices are liftable in discrete families.
We retain the prefix and nonprefix gaps for use after choosing
actions. -/
theorem adjust [DiscreteZ A] {x : A → Hub} {d : A → K}
    (hs : s.Valid) (hx : ∀ a, Sound s (x a)) (pd : ∀ a, Price 0 (d a))
    (lx : Lifts x) (ld : Lifts d) :
    ∃ c : A → Split s j, Split.Family t c ∧ (∀ a, (c a).Safe) ∧
      ∀ a, Recoil (x a) (c a).X (d a) 0 := by
  let y a := refit (x a) (d a)
  have r (a) : Recoil (x a) (y a) (d a) 0 := (hx a).refit_spec le_rfl (pd a)
  have hy (a) := (hx a).recoil (r a)
  have ly : Lifts y := lifts_refit lx ld hx
  let f (i : Panel (Split.width j)) (a) := panel s j (y a) i
  have lf (i) : Split.Family t (f i) := ⟨fun a => g.panel_ok b (hy a) i,
    lifts_kick ly hy i, .const (panelU s j i)⟩
  obtain ⟨c, fam, safe, e⟩ := Split.race_safe hs f lf (fun a => g.panel_race b (hy a))
  refine ⟨c, fam, safe, fun a => ?_⟩
  obtain ⟨i, eq⟩ := e a
  rw [eq]
  simpa using! (r a).trans ((hy a).kick_ok i)

end Good
end Jig

/-! ## Stability and a final energy refit

After the grid moves we need one more adjustment, taking care
of the actual oscillator levels (these may now depend on the
experiment, not just the Latin square). This is a tiny correction,
essentially at the scale of the stage detuning D₀.
-/

namespace Split

variable {N : ℕ} {j : Jig N} {c : Split s j} {t : ℝ}

namespace OK

variable (h : c.OK t)
include h

theorem leg_bound (i) : (c.legs i).Bounded s.bandN :=
  ⟨h.leg_price _, (h.leg_low _).mono (by eprice [s.weight_pos])⟩

theorem total_bound {I} (hi : Minority I) : (c.total I).Bounded s.bandN :=
  ⟨Price.sum (fun _ _ => h.leg_price _), (h.total_low hi).mono (by eprice [s.weight_pos])⟩

theorem variance_move {v} (hp : s.bandN < p) (e : ∀ i, Price p (v i - c.legs i))
    {I} (hi : Minority I) :
    Price (p - 4 * s.bandN) (variance v I - c.V I) := by
  have cone {x y : Coord} (b : x.Bounded s.bandN) (d : Price p (y - x)) :=
    (b.near hp d).cone_lip b d
  rw [V_eq, variance, sub_sub_sub_comm, ← sum_sub_distrib]
  refine (Price.sum (fun i _ => cone (h.leg_bound i) (e i))).sub (cone (h.total_bound hi) ?_)
  rw [total, ← sum_sub_distrib]
  exact Price.sum (fun i _ => e i)

theorem knock_move (hs : s.Valid) {v} (e : ∀ i, Price (s.ny 12) (v i - c.legs i))
    {I} (hi : Minority I) (k)
    (g : OpenGap s (knock s (c.V I) k)) :
    OpenGap s (knock s (variance v I) k) := by
  have d := h.variance_move (by eprice [s.weight_pos]) e hi
  have m : High (s.ny 4) (knock s (variance v I) k - knock s (c.V I) k) := by
    rw [knock, knock, ← mul_sub, add_sub_add_right_eq_sub, ← mul_sub]
    dprice s.weight_pos [d, hs.Q_price, h.bounds.c.price]
  intro z hz
  have a := (g z hz).add m
  rwa [add_comm, ← add_sub_assoc, sub_add_cancel] at a

end OK

/-- Small energy change. -/
def finalFit (c : Split s j) (D : K) : Split s j :=
  ⟨refit c.X D, c.u⟩

theorem fit_tie (c : Split s j) (D) : Tie c (c.finalFit D) where
  u := rfl
  X _ := refit_owned _ _

namespace OK

variable (h : c.OK t)
include h

theorem fit_recoil (d : Price (s.ny 12) D) :
    Recoil c.X (c.finalFit D).X D (s.ny 12) :=
  h.toSound.refit_spec (by eprice [s.weight_pos]) d

theorem fit (d : Price (s.ny 12) D) : (c.finalFit D).OK t :=
  ⟨h.toSound.recoil ((h.fit_recoil d).mono (by eprice [s.weight_pos])), h.good, h.bounds⟩

theorem fit_safe (hs : s.Valid) (g : c.Safe) (d : Price (s.ny 12) D) :
    (c.finalFit D).Safe := by
  intro I hi hw f
  refine h.knock_move hs ?_ hi _ (g I hi hw f)
  rintro (k | i)
  · rw [legs_inl, legs_inl, leaf_eq, leaf_eq, (c.fit_tie D).swarm, sub_sub_sub_cancel_right]
    exact (h.fit_recoil d).shift k
  · rw [legs_inr, legs_inr, (c.fit_tie D).sat, sub_self]
    exact .zero

end OK

theorem Family.finalFit {f : A → Split s j} (g : Family t f) {d}
    (ld : Lifts d) (pd : ∀ a : A, Price (s.ny 12) (d a)) :
    Family t (fun a => (f a).finalFit (d a)) :=
  ⟨fun a => (g.ok a).fit (pd a), lifts_refit g.X ld (fun a => (g.ok a).toSound), g.u⟩

end Split

/-! ## Returning to the single-branch exceptions

They were excluded from the rectangular sieve. For these we have
precise information about variance from the outset. It suffices to
apply the arithmetic hypothesis on the stage.
-/

theorem χ_eq (h : Bounds s.toPlane) : s.κ + s.c * χ s = mon (prefixGap s) :=
  Couple.radius_eq h _

theorem q_detune (hs : s.Valid) :
    s.Q * s.Φ - s.P = s.Q * s.detune := by
  rw [Stage.detune, mul_sub, mul_div_cancel₀ _ hs.Q_pos.ne']

private theorem coarse (hs : s.Valid) (z k : K) (iz : IntK z) (ik : IntK k) (pk : Price 0 k) :
    2 * s.Q * (k * s.Ω) - z = 0 ∨ Low (s.ny 0.3) (2 * s.Q * (k * s.Ω) - z) := by
  by_cases ek : k = 0
  · rw [ek, zero_mul, mul_zero, zero_sub]
    exact (em (-z = 0)).imp_right (fun nz high =>
      nz (int_high iz.neg (high.mono (by eprice [s.weight_pos]))))
  right
  obtain ⟨nz, h⟩ := hs.gap 0 k z .zero ik iz (.inr ek) .zero (pk.mono (by eprice [s.weight_pos]))
  rw [Stage.test, zero_mul, mul_zero, zero_add] at nz h
  dprice s.weight_pos [nz, h]

private theorem fine (hs : s.Valid) (h : Bounds s.toPlane) (V : K) (m : ℕ)
    (e : ExactPrice s.bandN (V - m * χ s)) (k : ℤ) :
    OpenGap s (knock s V k) := by
  intro z iz
  have pm : Price 0 (m : K) := Price.natCast _
  let a := 2 * s.Q * (((k : K) - m) * s.Ω) - (z - (m : K) * s.P)
  have ha : a = 0 ∨ Low (s.ny 0.3) a :=
    coarse hs _ _ (iz.sub ((IntK.natCast m).mul hs.int_P)) ((IntK.intCast k).sub (.natCast m))
      ((Price.intCast k).sub pm)
  let b := 2 * s.Q * (-s.c * (V - m * χ s))
  let d := m * (s.Q * s.detune - 2 * s.Q * mon (prefixGap s))
  have eq : knock s V k - z = a + b + d := by
    unfold a b d knock
    rw [← q_detune hs, ← χ_eq h, Plane.κ]; ring
  have hb : Price (s.ny 0.5) b ∧ Low (s.ny 2) b := by
    unfold b
    dprice s.weight_pos [Q_exact hs, h.c.exactPrice, e]
  have hd : Price (s.ny 5) d := by
    unfold d
    dprice s.weight_pos [pm, hs.Q_price, hs.detune_price]
  rw [eq]
  rcases ha with ha | ha
  · rw [ha, zero_add]
    dprice s.weight_pos [hb.2, hd]
  · dprice s.weight_pos [ha, hb.1, hd]

theorem Split.Safe.gap {N : ℕ} {j : Jig N} {t : ℝ} {c : Split s j}
    (g : c.Safe) (hs : s.Valid) (h : c.OK t)
    {I} (hi : Minority I) (np : ¬ j.train.IsPrefix I) (f) :
    OpenGap s (knock s (c.V I) (turn I f)) := by
  by_cases one : Single j I
  · obtain ⟨k, T, rfl, ht, own⟩ := one
    exact fine hs h.bounds _ _ (h.excess_plus ht own np).toExactPrice _
  · exact g _ hi one f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve
