module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Base.Sector
import OAI.NumberTheory.Langlands.SectorAPI

/-! # Sector paste in a sky -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
open Arith EN

variable {K : LabelKit}

theorem eval_eq_of_res_eq {R : Arith} [GroupingEval R]
    (N : Sky K R) [N.Grouped]
    {u v : R.Place} (h : v.SectorOf u)
    {A} {x y : State (N.loc u) A} (hx : N.reg x) (hy : N.reg y)
    (he : N.res v x = N.res v y) {e : u.Eval} (hp : e.Picks v) :
    N.eval e x = N.eval e y := by
  have e' : e = (e.part v).expand u :=
    h.eval.over_iff.mp (h.eval.over_iff_part.mpr ⟨hp, rfl⟩)
  rw [← dist_eq_zero, e', ← (N.restricts h).eval _ hx hy, he, dist_self]

theorem paste {B : Base} [B.Regular] [Grouping B.R] [GroupingEval B.R]
    (N : Sky K B.R) [N.Grouped] (p : Nat.Primes) (L : LField)
    {A} (x : FinPlace L → State (N.loc (B.prime p)) A) (hx : ∀ v, N.reg (x v)) :
    ∃ y, N.reg y ∧ ∀ ω, N.eval ω y = N.eval ω (x (B.sector p ω L)) := by
  have hg := B.groups_prime L p
  obtain ⟨y, he⟩ := Grouped.exists_state hg (fun i => N.res _ (x i.val))
  have hy := Grouped.reg_of_parts hg y (fun i => by
    rw [he]
    exact (N.restricts (hg.sector i)).reg (hx _))
  refine ⟨y, hy, fun ω => ?_⟩
  exact N.eval_eq_of_res_eq (hg.sector ⟨_, B.p_sector p ω L⟩) hy (hx _) (he _)
    (B.picks_sector p ω L)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
