module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Restriction to a sector and evaluated lengths
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf

open scoped Ac

variable {R : Arith} {u v : R.Place}

private def lift (h : v.SectorOf u) (X : v.Tors) : u.Tors :=
  ⟨v.forget X, h.under.isLocal (v.forget_local X)⟩

private def liftMap (h : v.SectorOf u) {X Y : v.Tors} (f : Mor X Y) :
    Mor (lift h X) (lift h Y) := f

private theorem lift_length (h : v.SectorOf u) {e : u.Eval} {q : v.Eval}
    (hq : e.Over q) (X : v.Tors) :
    e.length (lift h X) = q.length X :=
  hq _ (v.forget_local X)

private theorem lift_rk (h : v.SectorOf u) {e : u.Eval} {q : v.Eval} (hq : e.Over q)
    {X Y : v.Tors} (f : Mor X Y) :
    e.length.rk (liftMap h f) = q.length.rk f := by
  have p : liftMap h f.factor ≫ₐ liftMap h f.range.incl = liftMap h f := f.factor_incl
  have ep : (liftMap h f.factor).Epic := f.factor_epic
  have mn : (liftMap h f.range.incl).Monic := f.range.incl_monic
  rw [← p, e.length.rk_epic_seq ep, e.length.rk_monic mn, lift_length h hq]
  rfl

variable [Grouping R] [u.Central] [v.Central] (h : v.SectorOf u)
variable {X Y : R.B}
include h

theorem rk_win_resF_of_over {e : u.Eval} {q : v.Eval} (hq : e.Over q)
    (d) (f : Mor (u.formalF X) (u.formalF Y)) :
    q.length.rk ((win d).map (u.resF v f)) =
      e.length.rk ((win d).map f) := by
  let p (Z : R.B) : Mor (win d (u.formalF Z)) (lift h (win d (v.formalF Z))) :=
    u.tailOut v d (R.obj Z)
  have ep (Z) : (p Z).Epic := h.tailOut_epic _ _
  have l : e.length.rk (p Y) = e.length (win d (u.formalF Y)) := by
    rw [e.length.rk_epic (ep Y), lift_length h hq]
    exact (q.len_reduce (-d) 0 (R.obj Y)).trans (e.len_reduce ..).symm
  have c : p X ≫ₐ liftMap h ((win d).map (u.resF v f)) = (win d).map f ≫ₐ p Y :=
    h.tailOut_resF d f
  rw [← lift_rk h hq, ← e.length.rk_epic_seq (ep X), c]
  refine (e.length.rk_seq_le_left _ _).antisymm ?_
  have a := e.length.le_rk_seq_add ((win d).map f) (p Y)
  rw [l] at a
  exact le_of_add_le_add_right a

theorem rk_win_resF [GroupingEval R] (q : v.Eval)
    (d) (f : Mor (u.formalF X) (u.formalF Y)) :
    q.length.rk ((win d).map (u.resF v f)) =
      (q.expand u).length.rk ((win d).map f) :=
  h.rk_win_resF_of_over (h.eval.over_iff.mpr rfl) d f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [Grouping R] [GroupingEval R]
variable {u : R.Place} [u.Central]

namespace SectorOf

variable {v : R.Place} [v.Central] (h : v.SectorOf u)

theorem rk_win_extendF_aid {e : u.Eval} (hp : e.Picks v)
    (d) (X : R.B) :
    e.length.rk ((win d).map (h.extendF (aid (v.formalF X)))) =
      width (-d) 0 * R.rk (R.obj X) := by
  have hq : e.Over (e.part v) := h.eval.over_iff_part.mpr ⟨hp,rfl⟩
  rw [← h.rk_win_resF_of_over hq, h.resF_extendF, AF.map_aid, Length.rk_aid]
  exact (e.part v).len_reduce _ _ (R.obj X)

theorem pos_unit_extendF {e : u.Eval} (hp : e.Picks v) :
    0 < e.length.rk ((win 1).map (h.extendF (aid (v.formalF (tUnit _))))) := by
  rw [rk_win_extendF_aid _ hp]
  change 0 < width (-1) 0 * R.rk (tUnit R.C)
  simp [width]

end SectorOf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
