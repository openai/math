module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GroupsSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-! The grouping API for evaluation and specialization. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {u v : R.Place}

/-- Compatibility of evaluations on a sector. -/
def Over (e : u.Eval) (d : v.Eval) : Prop :=
  ∀ X, v.IsLocal X → e.len X = d.len X

def expand (d : v.Eval) (u : R.Place) : u.Eval := Classical.epsilon (·.Over d)

def part (e : u.Eval) (v : R.Place) : v.Eval := Classical.epsilon e.Over

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory Place

variable {R : Arith}

/-- The eval API about one sector. -/
structure SectorEvalLaw (u v : R.Place) : Prop where
  clopen : IsClopen {e : u.Eval | e.Picks v}
  prob : u.law.real {e : u.Eval | e.Picks v} = v.weight / u.weight
  over_iff {e : u.Eval} {d : v.Eval} : e.Over d ↔ e = d.expand u
  over_iff_part {e : u.Eval} {d : v.Eval} : e.Over d ↔ e.Picks v ∧ d = e.part v
  expand_injective : Function.Injective (fun d : v.Eval => d.expand u)
  picks_expand (d : v.Eval) : (d.expand u).Picks v
  len_expand (d : v.Eval) {X} (hx : u.IsLocal X) :
    (d.expand u).len X = d.len (v.part X).obj
  len_eq_zero {e : u.Eval} (h : ¬ e.Picks v) {X} (hx : v.IsLocal X) : e.len X = 0
  continuous_expand : Continuous (fun d : v.Eval => d.expand u)
  continuousOn_part : ContinuousOn (fun e : u.Eval => e.part v) {e | e.Picks v}
  restrict_law :
    u.law.restrict {e | e.Picks v} =
    ENNReal.ofReal (v.weight / u.weight) • v.law.map (fun d => d.expand u)

class GroupingEval (R : Arith) : Prop where
  evalSector {u v : R.Place} : v.SectorOf u → SectorEvalLaw u v
  unique_pick {ι : Type} {u : R.Place} {v : ι → R.Place}
    (h : u.Groups v) (e : u.Eval) : ∃! i, e.Picks (v i)

namespace Place

namespace Groups
export GroupingEval (unique_pick)
end Groups

theorem SectorOf.eval [GroupingEval R] {u v : R.Place} (h : v.SectorOf u) : SectorEvalLaw u v :=
  GroupingEval.evalSector h

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Can group specializations of coprime places. -/
class GroupingSpec (R : Arith) : Prop where
  exists_spec {ι : Type} {u : R.Place} {v : ι → R.Place} (h : u.Groups v)
      (sv : ∀ i, Specialization (v i)) (gv : ∀ i, (sv i).Good) :
    ∃ su : Specialization u, su.Good ∧ su.Groups sv

namespace Place.Groups
export GroupingSpec (exists_spec)
end Place.Groups

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class GroupingKit (R : Arith) : Prop extends Grouping R, GroupingEval R, GroupingSpec R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
