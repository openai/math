module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Play
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Stair speed is constant, independent of point on the root disk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

private theorem radial {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X]
    {o : X} {R : Prism L o} {F : Score L} {s t : ℝ} {x y : X}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : R.Sends (F.scale s) x)
    (hy : R.Sends (F.scale t) y) :
    d₂ x y = |s-t| * F.d2 0 := by
  have a := hx.d₂_base
  have b := hy.d₂_base
  rw [← Score.zero_scale s, Score.d2_scale _ _ hs] at a
  rw [← Score.zero_scale t, Score.d2_scale _ _ ht] at b
  apply le_antisymm
  · exact (hx.d₂_le hy).trans_eq (Score.d2_scale_scale _ hs ht)
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), sub_mul, ← a, ← b]
    exact sub_le_iff_le_add.mpr (d₂_triangle _ _ _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), sub_mul, ← a, ← b, d₂_comm x y]
    exact sub_le_iff_le_add.mpr (d₂_triangle _ _ _)

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

variable [Digit.API] {s : Trip z p F} {v : AbovePrime (T.K k) p}

theorem Valid.speed (h : s.Valid) (hm : s.Matches v) :
    ∃ a : ℝ, 0 ≤ a ∧
      ∀ {y}, Thick s.q.b.δ y → ∀ t ∈ s.q.b.J, ∀ u ∈ s.q.b.J,
        s.geom.dSq (s.stair.shell y t) (s.stair.shell y u) = (|t-u| * a) ^ 2 := by
  obtain ⟨y, hy⟩ := h.task.origin
  obtain ⟨x, _, _, hx, _⟩ := h.pair 0 s.q.r.g
  have g {t} (ht : t ∈ s.q.b.J) :
      (z.d.frame.room v.val).prism.Sends (x.scale t) (s.key.pull v (s.stair.shell y t)) := by
    rcases ht.1.eq_or_lt with hz|hp
    · subst t
      rw [Score.scale_zero, s.stair.zero (hy _ ht).thick, s.key.pull_std]
      exact Prism.sends_zero _
    exact h.sends hm (hy _ ht) hp hx
  refine ⟨x.d2 0, Score.d2_nonneg _ _, fun {y'} hy' t ht u hu => ?_⟩
  have vt := (Touch.ok (s := s) (hy t ht)).valid
  have vu := (Touch.ok (s := s) (hy u hu)).valid
  exact (s.stair.distance hy' (hy t ht).thick ht hu).trans <|
    (s.key.pull_dist v vt vu).symm.trans <|
      congrArg (· ^ 2) (radial ht.1 hu.1 (g ht) (g hu))

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
