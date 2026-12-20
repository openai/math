module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
namespace OAI.NumberTheory.BSD.C02.Backup

/-- Playing a game at a vertex yields a set of possible real scores.
We can tensor vertices (retaining each possible score), and grade
a vertex (replacing it with two positively weighted children).
Scores on the children can approximately be averaged at the parent.
There are also base vertices supplying backup scores via tensor.
See `Game.backup`.
-/
structure Game (V : Type*) where
  score : V → Set ℝ
  base : V → Prop
  join : V → V → V
  fork : V → V → V → ℝ → ℝ → Prop
  seed : ∃ t, base t ∧ (score t).Nonempty
  base_join {t v} : base t → base v → base (join t v)
  fork_join {t x y p q v} : fork t x y p q → fork (join t v) (join x v) (join y v) p q
  weights {t x y p q} : fork t x y p q → 0 < p ∧ 0 < q ∧ p + q = 1
  keepL t v : score t ⊆ score (join t v)
  keepR t v : score v ⊆ score (join t v)
  split {t x y p q r s} : fork t x y p q → r ∈ score x → s ∈ score y →
    ∀ ε : ℝ, 0 < ε → ∃ u ∈ score t, p * r + q * s - ε ≤ u

namespace Game
variable {V : Type*} (G : Game V)

/-- Descendant after `n` steps. -/
inductive Got : ℕ → V → Prop where
  | start {t} : G.base t → Got 0 t
  | fst {n t x y p q} : Got n t → G.fork t x y p q → Got (n+1) x
  | snd {n t x y p q} : Got n t → G.fork t x y p q → Got (n+1) y

lemma got_join {n : ℕ} {t v : V} (h : G.Got n t) (hv : G.base v) : G.Got n (G.join t v) := by
  induction h with
  | start ht => exact .start (G.base_join ht hv)
  | fst _ f ih => exact .fst ih (G.fork_join f)
  | snd _ f ih => exact .snd ih (G.fork_join f)

lemma split_le {t x y : V} {p q r s C : ℝ}
    (f : G.fork t x y p q) (hr : r ∈ G.score x) (hs : s ∈ G.score y)
    (h : ∀ u ∈ G.score t, u ≤ C) :
    p * r + q * s ≤ C := by
  by_contra! lt
  obtain ⟨u, hu, _⟩ := G.split f hr hs ((p * r + q * s - C) / 2) (by cash)
  cash [h u hu]

private lemma ext_step (S : Set ℝ) (C : ℝ) (h : IsLUB S C)
    {p q r : ℝ} (pq : 0 < p ∧ 0 < q ∧ p+q=1)
    (le : ∀ s ∈ S, p * r + q * s ≤ C) : r ≤ C := by
  have : C ≤ (C - p*r) / q := h.2 fun s hs => by cash [le s hs]
  cash

/-- Every common upper bound for scores at base vertices remains an upper
bound for all descendants. We work with the least upper bound. To pass the
bound from a parent to its child, tensor a backup. On the other child, take
a score from the backup approaching the bound, thus cancelling against the
parent bound in the weighted average inequality. -/
theorem backup {B : ℝ} (bound : ∀ t, G.base t → ∀ r ∈ G.score t, r ≤ B)
    {n : ℕ} {t : V} {r : ℝ} (ht : G.Got n t) (hr : r ∈ G.score t) :
    r ≤ B := by
  let S : Set ℝ := {y | ∃ v, G.base v ∧ y ∈ G.score v}
  have hn : S.Nonempty := by
    obtain ⟨v, hv, y, hy⟩ := G.seed
    exact ⟨y, v, hv, hy⟩
  have hb : B ∈ upperBounds S := by rintro y ⟨v, hv, hy⟩; exact bound v hv y hy
  let C := sSup S
  have h : IsLUB S C := isLUB_csSup hn ⟨_, hb⟩
  suffices H : ∀ v : V, G.Got n v → ∀ y ∈ G.score v, y ≤ C from
    le_trans (H _ ht _ hr) (h.2 hb)
  clear ht hr t r
  induction n with

  | zero =>
    intro v hv y hy
    cases hv with
    | start hv => exact h.1 ⟨_, hv, hy⟩
  | succ n ih =>
    intro v hv y hy
    cases hv with
    | fst ht f =>
      refine ext_step S C h (G.weights f) ?_
      rintro s ⟨w, hw, hs⟩
      exact G.split_le (G.fork_join f) (G.keepL _ _ hy) (G.keepR _ _ hs)
        (ih _ (G.got_join ht hw))
    | snd ht f =>
      obtain ⟨hp, hq, e⟩ := G.weights f
      refine ext_step S C h ⟨hq, hp, (add_comm ..).trans e⟩ ?_
      rintro s ⟨w, hw, hs⟩
      rw [add_comm]
      exact G.split_le (G.fork_join f) (G.keepR _ _ hs) (G.keepL _ _ hy)
        (ih _ (G.got_join ht hw))

end Game
end OAI.NumberTheory.BSD.C02.Backup
