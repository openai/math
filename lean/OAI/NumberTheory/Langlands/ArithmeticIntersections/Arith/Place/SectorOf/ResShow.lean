module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat

/-!
Rendering restricts to subsectors.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf

open Rendering
open scoped Ac
variable {R : Arith} [R.Grouping] {u v : R.Place} [u.Central] [v.Central]
  (h : v.SectorOf u)
include h

theorem resL_read (A B : R.Bundle) (f : Mor A.obj B.obj) :
    u.resL v (read u.atL A B f) = read v.atL A B f :=
  h.resL_map _

theorem opens {D : R.Twist} (d : Opens u.atL D) : Opens v.atL D :=
  ⟨d.nonneg, fun A => by
    rw [← h.resL_read]
    exact h.resLFun.map_isIso (d.iso A)⟩

theorem resL_showArrow {A B : R.Bundle} {f : Mor A.gen B.gen} (p : Can u.atL A B f) :
    u.resL v (showArrow u.atL A B f) = showArrow v.atL A B f := by
  obtain ⟨D, d, b⟩ := p
  apply ((h.opens d).iso B).cancel_right.mp
  rw [post_grow (h.opens d) b, ← h.resL_read, ← h.resL_seq, post_grow d b, h.resL_read]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf
