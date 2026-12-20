module

public import OAI.NumberTheory.BSD.Central.Nearest.Exact
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink

/-!
# Source-cut defect on an interval

Generalizes `Link.defect_pre`.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C D : Stage} [D.Strict] {F : AddFun C D} [F.Exact]
variable {X Y : C.Obj} {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}
variable {q : X.Subquot Y} {q' : x.Subquot y}

/-- Defect of a pullback through a subquotient related to one over the source. -/
theorem relSubquot.defect_pull (h : l.relSubquot m q q') (v : y.Cut) :
    l.defect (q'.pull v) = m.defect v :=
  (h.incl.defect_of_injective q'.incl_injective _).trans
    (h.proj.defect_of_surjective q'.proj_surjective _)

theorem relSubquot.defect_part_le (h : l.relSubquot m q q') (u : x.Cut) :
    m.defect (q'.part u) ≤ l.defect u :=
  (h.proj.defect_map_le _).trans (h.incl.defect_comap_le _)

theorem defect_subquot_pull (l : F.Link X x) (m : F.Link Y y) (q : X.Subquot Y)
    (u : y.Cut) : l.defect ((l.subquot m q).pull u) = m.defect u :=
  (l.rel_subquot m q).defect_pull u

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
