module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Tight elements of a rank-expanding operation

An abstract lemma for Q. Suppose a map F preserves joins and expands rank,
with equality at the endpoints. Then equality ("tightness") defines a
sublattice on which F preserves meets too. If two such maps intertwine
a linear operation on pushes, the linear operation preserves tightness
on pushes AND pulls, moreover the maps intertwine pulls at tight cuts.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

variable {L M : Type*} [Lattice L] [Lattice M] [Ranked L] [Ranked M]
  [BoundedOrder L] [BoundedOrder M]

def ExactAt (s : ℝ) (F : L → M) (x : L) := rk (F x) = s * rk x

structure Expands (s : ℝ) (F : L → M) : Prop where
  bot : F ⊥ = ⊥
  top : F ⊤ = ⊤
  sup (x y) : F (x ⊔ y) = F x ⊔ F y
  exact_bot : ExactAt s F ⊥
  exact_top : ExactAt s F ⊤
  expand (x) : s * rk x ≤ rk (F x)

variable {s : ℝ} {F : L → M} {x y : L}

namespace Expands

theorem mono (h : Expands s F) : Monotone F :=
  fun _ _ hxy => sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr hxy])

theorem inf_le (h : Expands s F) (x y : L) : F (x ⊓ y) ≤ F x ⊓ F y :=
  le_inf (h.mono inf_le_left) (h.mono inf_le_right)


theorem gap_le (h : Expands s F) (hx : ExactAt s F x) (y : L) :
    gap (F x) (F y) ≤ s * gap x y := by
  rw [gap, gap, hx, mul_sub]
  exact sub_le_sub le_rfl ((h.expand _).trans (rk_mono (h.inf_le ..)))

theorem le_gap (h : Expands s F) (x : L) (hy : ExactAt s F y) :
    s * gap x y ≤ gap (F x) (F y) := by
  rw [gap_eq, gap_eq, hy, ← h.sup, mul_sub]
  exact sub_le_sub (h.expand _) le_rfl

theorem gap_eq (h : Expands s F) (hx : ExactAt s F x) (hy : ExactAt s F y) :
    gap (F x) (F y) = s * gap x y :=
  le_antisymm (h.gap_le hx _) (h.le_gap _ hy)

theorem exact_sup (h : Expands s F) (hx : ExactAt s F x) (hy : ExactAt s F y) :
    ExactAt s F (x ⊔ y) := by
  have e := h.gap_eq hx hy
  rw [_root_.OAI.NumberTheory.Langlands.gap_eq, _root_.OAI.NumberTheory.Langlands.gap_eq, hy, ← h.sup, mul_sub, sub_left_inj] at e
  exact e

theorem rk_inf (h : Expands s F) (hx : ExactAt s F x) (hy : ExactAt s F y) :
    rk (F x ⊓ F y) = s * rk (x ⊓ y) := by
  have e := h.gap_eq hx hy
  rw [gap, gap, hx, mul_sub, sub_right_inj] at e
  exact e

theorem inf (h : Expands s F) (hx : ExactAt s F x) (hy : ExactAt s F y) :
    F (x ⊓ y) = F x ⊓ F y :=
  eq_of_le_of_rk_ge (h.inf_le ..) ((h.rk_inf hx hy).le.trans (h.expand _))


theorem exact_inf (h : Expands s F) (hx : ExactAt s F x) (hy : ExactAt s F y) :
    ExactAt s F (x ⊓ y) := by
  rw [ExactAt, h.inf hx hy, h.rk_inf hx hy]

end Expands

variable {L' M' : Type*} [Lattice L'] [Lattice M'] [Ranked L'] [Ranked M']
  [BoundedOrder L'] [BoundedOrder M']

structure ExpandSquare (s : ℝ) (F : L → M) (F' : L' → M')
    (g : L → L') (g' : L' → L) (G : M → M') (G' : M' → M) : Prop where
  src : Expands s F
  tgt : Expands s F'
  adj (a b) : gap (g a) b = gap a (g' b)
  adj' (a b) : gap (G a) b = gap a (G' b)
  push (a) : F' (g a) = G (F a)

namespace ExpandSquare

variable {F' : L' → M'} {g : L → L'} {g' : L' → L} {G : M → M'} {G' : M' → M}

theorem le_pull (h : ExpandSquare s F F' g g' G G') (y : L') :
    F (g' y) ≤ G' (F' y) := by
  rw [← gap_eq_zero, ← h.adj', ← h.push, gap_eq_zero]
  apply h.tgt.mono
  rw [← gap_eq_zero, h.adj, gap_self]


variable {y : L'}

theorem gap_push (h : ExpandSquare s F F' g g' G G')
    (hx : ExactAt s F x) (hy : ExactAt s F' y) :
    gap (F' (g x)) (F' y) = s * gap (g x) y := by
  refine le_antisymm ?_ (h.tgt.le_gap _ hy)
  rw [h.push, h.adj', h.adj]
  exact (gap_anti_right (h.le_pull y) _).trans (h.src.gap_le hx _)

theorem push_tight (h : ExpandSquare s F F' g g' G G') (hx : ExactAt s F x) :
    ExactAt s F' (g x) := by
  have e := h.gap_push hx h.tgt.exact_bot
  rw [gap_eq, gap_eq, ← h.tgt.sup, sup_bot_eq, h.tgt.exact_bot, mul_sub, sub_left_inj] at e
  exact e

theorem rk_pull (h : ExpandSquare s F F' g g' G G') (hy : ExactAt s F' y) :
    rk (G' (F' y)) = s * rk (g' y) := by
  have e := h.gap_push h.src.exact_top hy
  rw [h.push, h.adj', h.adj, gap, gap, h.src.exact_top, h.src.top,
    top_inf_eq, top_inf_eq, mul_sub, sub_right_inj] at e
  exact e

theorem pull (h : ExpandSquare s F F' g g' G G') (hy : ExactAt s F' y) :
    F (g' y) = G' (F' y) :=
  eq_of_le_of_rk_ge (h.le_pull y) ((h.rk_pull hy).le.trans (h.src.expand _))

theorem pull_tight (h : ExpandSquare s F F' g g' G G') (hy : ExactAt s F' y) :
    ExactAt s F (g' y) := by rw [ExactAt, h.pull hy, h.rk_pull hy]

end ExpandSquare
end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
