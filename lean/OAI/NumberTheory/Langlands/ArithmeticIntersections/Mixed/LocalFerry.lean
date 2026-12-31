module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FoldWin

/-!
# Aggregation of local windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}
  {v : ∀ i, (R i).Place} {w : S.Place}

/-- Window transport laws used for aggregation and spindle limits. -/
structure WinFerry {p : Passage U R S} (r : PlaceBridge p v w) (a b : ℝ) : Prop where
  top {X Y} (k : Bridge p X Y) : r.win k a b (fun _ => ⊤) = ⊤
  bot {X Y} (k : Bridge p X Y) : r.win k a b (fun _ => ⊥) = ⊥
  inf {X Y} (k : Bridge p X Y) (s t) :
    r.win k a b (fun i => s i ⊓ t i) = r.win k a b s ⊓ r.win k a b t
  sup {X Y} (k : Bridge p X Y) (s t) :
    r.win k a b (fun i => s i ⊔ t i) = r.win k a b s ⊔ r.win k a b t
  len {X Y} (k : Bridge p X Y) (s) :
    Tendsto (fun i => (v i).len (s i).obj) U.f (𝓝 (w.len (r.win k a b s).obj))

namespace Agg.Laws

variable {A : Agg U R S ι} {r : PlaceBridge A.p v w} {a b : ℝ}
variable (q : A.Ready) (l : A.Laws) (g : WinFerry r a b)

variable {X : Grid R ι}

include g

theorem loc_inf {s t s' t'} (hs : A.Loc r a b X s t) (hs' : A.Loc r a b X s' t') :
    A.Loc r a b X (fun i j => s i j ⊓ s' i j) (t ⊓ t') := by
  refine ⟨hs.good, hs.ui, ?_⟩
  conv_rhs => rw [← hs.eq, ← hs'.eq]
  simp only [win, Avg.win_inf, g.inf]

include q

theorem loc_len {s t} (hs : A.Loc r a b X s t) :
    Tendsto (fun i => avgReal (fun j => (v i).len (s i j).obj)) U.f (𝓝 (w.len t.obj)) := by
  rw [← hs.eq]
  exact (g.len _ _).congr fun i => (q.valid i).win_length ..

theorem loc_le {s t s' t'} (hs : A.Loc r a b X s t) (hs' : A.Loc r a b X s' t')
    (h : Most U.f fun i j => s i j ≤ s' i j) : t ≤ t' := by
  have := A.finite
  have := A.nonempty
  rw [← inf_eq_left]
  by_contra he
  have hp : w.len (t ⊓ t').obj < w.len t.obj := Win.strict _ _ _ (lt_of_le_of_ne inf_le_left he)
  have k := (loc_len q g hs).sub (loc_len q g (loc_inf g hs hs'))
  simp only [← avgReal.sub] at k
  obtain ⟨M,hM⟩ := hs.good.bounded

  refine (sub_pos.mpr hp).not_ge (Most.limit_le (M := width a b * M) ?_ ?_ k)
  · exact h.mono fun i j hij => by rw [inf_eq_left.mpr hij, sub_self]
  · filter_upwards [hM] with i hi
    intro j
    exact (sub_le_self _ (Win.nonneg _ _ _ _)).trans ((Win.le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (hi j) (le_max_right _ _)))

include l

theorem localLaws [HaveSpecWin] (hab : a ≤ b) : A.LocLaws r a b where
  top hX := ⟨hX, l.ui hX, by simp only [win, Avg.win_top, g.top]⟩
  bot hX := ⟨hX, l.ui hX, by simp only [win, Avg.win_bot, g.bot]⟩
  inf := loc_inf g
  sup hs ht := by
    refine ⟨hs.good, hs.ui, ?_⟩
    conv_rhs => rw [← hs.eq, ← ht.eq]
    simp only [win, Avg.win_sup, g.sup]
  le := loc_le q g
  len := loc_len q g
  sp := by
    intro m n _ _ _ _ eqn hc
    refine ⟨hc.good, hc.ui, ?_⟩
    conv_rhs => rw [← eqn _ hc.cut]
    unfold win
    congr 1
    funext i
    exact (A.avg i).win_sp _ _ _ _ (HaveSpecWin.laws _ (m i) hab) _

end Agg.Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
