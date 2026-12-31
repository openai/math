module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bands of levels and strict-cut regularization

Local helpers, used for tame infinitary operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Edge
open Filter

/-- A strictly increasing schedule converging to t. -/
def tick (t : ℝ) (n : ℕ) := t - 1 / ((n:ℝ) + 1)
lemma tick_lt (t : ℝ) (n : ℕ) : tick t n < t := sub_lt_self _ (by positivity)
lemma tick_strict (t : ℝ) : StrictMono (tick t) :=
  fun _ _ h => sub_lt_sub_left
    (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)) _
lemma tick_go (t : ℝ) : Tendsto (tick t) atTop (nhds t) := by
  simpa only [sub_zero] using! tendsto_const_nhds (x := t) |>.sub
    tendsto_one_div_add_atTop_nhds_zero_nat
lemma tick_cofinal {s t} (h : s < t) : ∃ n, s < tick t n :=
  ((tick_go t).eventually (lt_mem_nhds h)).exists

variable {L : Type*} [CompleteLattice L] {d : ℝ → L} {t s : ℝ}

/-- Approach from the left. -/
def close (d : ℝ → L) (t : ℝ) := ⨅ s, ⨅ (_ : s < t), d s

lemma le_close_iff {x} : x ≤ close d t ↔ ∀ s < t, x ≤ d s := le_iInf₂_iff
lemma close_le (d : ℝ → L) (h : s < t) : close d t ≤ d s := le_close_iff.mp le_rfl s h

lemma close_anti (d : ℝ → L) : Antitone (close d) :=
  fun _ _ h => le_close_iff.mpr fun _ h' => close_le d (h'.trans_le h)

def Closed (d : ℝ → L) : Prop := ∀ t, d t = close d t

lemma closed_close (d : ℝ → L) : Closed (close d) := by
  intro t
  refine le_antisymm (le_close_iff.mpr fun _ h => close_anti d h.le)
    (le_close_iff.mpr fun s h => ?_)
  obtain ⟨y, h₁, h₂⟩ := exists_between h
  exact (close_le _ h₂).trans (close_le _ h₁)

lemma Closed.anti (h : Closed d) : Antitone d := fun _ _ hs => by
  rw [h, h _]; exact close_anti _ hs

lemma Closed.iff (h : Closed d) {x} : x ≤ d t ↔ ∀ s < t, x ≤ d s :=
  (show x ≤ d t ↔ x ≤ close d t by rw [h t]).trans le_close_iff

lemma close_tick (hd : Antitone d) (t : ℝ) : close d t = ⨅ n, d (tick t n) := by
  refine le_antisymm (le_iInf fun n => close_le d (tick_lt t n))
    (le_close_iff.mpr fun s h => ?_)
  obtain ⟨n, hn⟩ := tick_cofinal h
  exact iInf_le_of_le n (hd hn.le)

lemma Closed.tick_eq (hd : Closed d) (t : ℝ) : d t = ⨅ n, d (tick t n) :=
  (hd t).trans (close_tick hd.anti t)

/-- Approximate by a decreasing sequence of "good" levels populating every interval. -/
lemma close_seq (hd : Antitone d) (P : L → Prop)
    (H : ∀ s t, s < t → ∃ x, d t ≤ x ∧ x ≤ d s ∧ P x) (t : ℝ) :

    ∃ a : ℕ → L, Antitone a ∧ (∀ n, P (a n)) ∧ close d t = ⨅ n, a n := by
  choose a hi lo ha using fun n => H _ _ (tick_strict t (Nat.lt_succ_self n))
  refine ⟨a, antitone_nat_of_succ_le (fun n => (lo _).trans (hi _)), ha,
    le_antisymm (le_iInf fun n => (close_le d (tick_lt _ _)).trans (hi n)) ?_⟩
  rw [close_tick hd]
  exact iInf_mono lo

lemma closed_of_iff
    (h : ∀ t x, x ≤ d t ↔ ∀ s < t, x ≤ d s) : Closed d :=
  fun t => eq_of_forall_le_iff fun x => (h t x).trans le_close_iff.symm

lemma closed_test (x : L) (c : ℝ) : Closed (fun t => if t ≤ c then x else ⊥) := by
  intro t
  dsimp only
  rcases le_or_gt t c with h|h
  · rw [ite_eq_left h]
    refine le_antisymm (le_close_iff.mpr fun s hs => ?_) ?_
    · rw [ite_eq_left (hs.le.trans h)]
    · obtain ⟨s, hs⟩ := exists_lt t
      exact (close_le _ hs).trans (ite_eq_left (hs.le.trans h)).le
  · rw [ite_eq_right h.not_ge]
    obtain ⟨s, hs', hs⟩ := exists_between h
    exact (bot_unique ((close_le _ hs).trans (ite_eq_right hs'.not_ge).le)).symm

lemma closed_const (x : L) : Closed (fun _ => x) := by
  intro t
  obtain ⟨s,hs⟩ := exists_lt t
  exact le_antisymm (le_close_iff.mpr fun _ _ => le_rfl) (close_le _ hs)


lemma Closed.inf {e} (hd : Closed d) (he : Closed e) :
    Closed (fun t => d t ⊓ e t) := by
  refine closed_of_iff fun t x => ?_
  simp only [le_inf_iff, forall_and]
  exact and_congr hd.iff he.iff

lemma Closed.shift (hd : Closed d) (c : ℝ) :
    Closed (fun t => d (t - c)) := by
  refine closed_of_iff fun t x => ⟨fun hx s h => hd.iff.mp hx _ (sub_lt_sub_right h _), ?_⟩
  intro H
  refine hd.iff.mpr fun s h => ?_
  simpa only [add_sub_cancel_right] using H _ (lt_sub_iff_add_lt.mp h)

lemma Closed.div (hd : Closed d) {c : ℝ} (hc : 0 < c) :
    Closed (fun t => d (t / c)) := by
  refine closed_of_iff fun t x => ⟨fun hx s h => hd.iff.mp hx _
    ((div_lt_div_iff_of_pos_right hc).mpr h), ?_⟩
  intro H
  refine hd.iff.mpr fun s h => ?_
  simpa only [mul_div_cancel_right₀ _ hc.ne'] using H _ ((lt_div_iff₀ hc).mp h)

end Edge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
