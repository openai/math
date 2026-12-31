module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Chart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alcove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Recut

/-!
# Connecting charts

Paper 5, `cap:recut`. We connect any two charts (of the class used in the proof)
within a prescribed bounded range of absolute clocks at any one donor. No need for
generic polygonal paths: do explicit wall moves and rotations through a controlled
set of alcoves.

In usage the range can be fixed before connecting; more than one donor can be treated
by preparing all the individual paths. There is no need for the same wall itinerary
to work at two different primes (when transporting an invariant at one prime through
charts, no condition is imposed on other donors' folds).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications Filter Topology

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {c : ClockData d.Leg}
  {p : ℕ} {B : ℝ} {f : Fold d.Leg}

lemma Alcove.strict_shift {u : c.Color} (a : d.Alcove f) (hp : 1 < p)
    (hs : c.Strict f.order u) (hsp : c.Spread (Real.log p) u) :
    c.Strict d.order (c.shift (f.lag p) u) := by
  refine ⟨hs.basic.shift _, ?_⟩
  apply d.pairwise_absPos.imp
  intro i j lt k k'
  rw [ClockData.time_shift, ClockData.time_shift, ClockData.extend_inl, ClockData.extend_inl]
  rcases lt_or_eq_of_le (a.mono lt) with hm | hm
  · have h1 : (f.turn i : ℝ) + 1 ≤ f.turn j := by
      exact_mod_cast (show f.turn i + 1 ≤ f.turn j by omega)
    have hp' : 0 ≤ Real.log p := le_trans (by norm_num) (half_le_log hp)
    simp only [Fold.lag]
    linarith [mul_le_mul_of_nonneg_right h1 hp', hsp i k j k']
  · have hl : f.lag p i = f.lag p j := by simp only [Fold.lag, hm]
    rw [hl]
    have ne : i ≠ j := ne_of_apply_ne _ lt.ne
    rcases f.rel_or_rel (hs.pairwise.and a.tied) ne with h | h
    · exact add_lt_add_left (h.1 k k') _
    · exact False.elim (lt_asymm lt (h.2 hm.symm))

lemma Chart.exists_fold (c : ClockData d.Leg) (hp : 1 < p) (hb : 1 / 2 ≤ B)
    (a : d.Alcove f) (bound : ∀ i, f.lag p i < B) :
    ∃ x : d.Chart c B p, x.fold = f := by
  have room : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε < B - f.lag p i := by
    rw [eventually_all]
    intro i
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr (bound i)))
  obtain ⟨ε, hε, ep⟩ := (room.and self_mem_nhdsWithin).exists
  change 0 < ε at ep
  obtain ⟨u, rat, hu, small⟩ :=
    c.exists_short_strict f.nodup (lt_min ep (show (0 : ℝ) < 1 / 2 by norm_num))
  have tiny (j) : u j < 1 / 2 := (small j).2.trans_le (min_le_right ..)
  have spread : c.Spread (Real.log p) u := by
    intro i j i' j'
    exact (sub_lt_self _ (small _).1).trans ((tiny _).trans_le (half_le_log hp))
  refine ⟨⟨c.shift (f.lag p) u, f, ?_, rat.shift_lag (by omega) _, ?_, a, bound⟩, rfl⟩
  · refine ⟨⟨a.strict_shift hp hu spread, ?_, ?_⟩, ?_⟩
    · intro j
      rw [ClockData.shift_apply]
      apply add_pos_of_pos_of_nonneg (small _).1
      rcases j.1 with (i|i)
      · have hi : (0 : ℝ) ≤ f.turn i := by exact_mod_cast a.nonneg i
        exact mul_nonneg hi (le_trans (by norm_num) (half_le_log hp))
      · exact le_rfl
    · intro i j
      rw [ClockData.time_shift, ClockData.extend_inl]
      simp only [Fold.lag, a.low, Int.cast_zero, zero_mul, add_zero]
      exact tiny _
    · rintro ⟨i|i, j⟩
      · exact lt_sub_iff_add_lt.mp
          (((small _).2.trans_le (min_le_left ..)).trans (hε i))
      · rw [ClockData.shift_apply, ClockData.extend_inr, add_zero]
        exact (tiny _).trans_le hb
  · constructor
    · rw [ClockData.fold_shift]
      exact hu
    · rw [ClockData.fold_shift]
      exact spread

private lemma lag_le_of_rotate {g : Fold d.Leg} (hp : 1 < p)
    (h : f.Rotate g) (i) : f.lag p i ≤ g.lag p i := by
  obtain ⟨_, j, _, _, hj, hne⟩ := h
  have le : f.turn i ≤ g.turn i := by
    by_cases e : i = j
    · subst i; omega
    · exact (hne i e).symm.le
  have hp' : 0 ≤ Real.log p := le_trans (by norm_num) (half_le_log hp)
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr le) hp'

namespace Chart

private lemma to_base (hp : 1 < p) (hb : 1 / 2 ≤ B)
    (o : d.Chart c B p) (ho : o.fold = d.highFold 0)
    (hf : d.Alcove f) :
    ∀ x : d.Chart c B p, x.fold = f → Relation.EqvGen Edge o x := by
  refine Alcove.fold_induction (fun f ↦ ∀ x, x.fold = f → Relation.EqvGen Edge o x) ?_ ?_ ?_ hf
  · intro x hx
    exact .rel _ _ (Or.inl (ho.trans hx.symm))
  · rintro g _ hg _ hr ih x rfl
    let y : d.Chart c B p := {
      color := x.color
      fold := g
      range := x.range
      rat := x.rat
      chamber := (ClockData.chamber_rotate hr).mpr x.chamber
      alcove := hg
      bound := fun i ↦ lt_of_le_of_lt (lag_le_of_rotate hp hr i) (x.bound i) }
    exact .trans _ _ _ (ih y rfl) (.rel _ _ (Or.inr (Or.inr ⟨rfl, hr⟩)))
  · rintro g _ hg _ hw ih x rfl
    have hlag : g.lag p = x.fold.lag p := by funext i; simp only [Fold.lag, hw.1]
    obtain ⟨y, rfl⟩ := exists_fold c hp hb hg (fun i ↦ by rw [hlag]; exact x.bound i)
    exact .trans _ _ _ (ih y rfl) (.rel _ _ (Or.inr (Or.inl hw)))

/-- Any two charts are connected by a finite chain of elementary steps. -/
theorem connected (hp : 1 < p) (hb : 1 / 2 ≤ B)
    (x y : d.Chart c B p) : Relation.EqvGen Edge x y := by
  have a : d.Alcove (d.highFold 0) := alcove_highFold (fun _ ↦ le_rfl) monotone_const
  have bound (i) : (d.highFold 0).lag p i < B := by
    rw [lag_highFold, highLag_zero, Pi.zero_apply]
    exact lt_of_lt_of_le (by norm_num) hb
  obtain ⟨o, ho⟩ := exists_fold c hp hb a bound
  exact .trans _ _ _ (.symm _ _ (to_base hp hb o ho x.alcove x rfl))
    (to_base hp hb o ho y.alcove y rfl)

end Chart

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
