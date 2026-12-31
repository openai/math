module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ShowsPP

/-!
# Predicate reading is graph-exact
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk
open EN Digit Meters

attribute [local instance] Block.pp
variable [First.Fire]
  {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} [Control G] [Split G]
  {M : OrdinaryModel o p G} (h : M.Valid 1)

private noncomputable def reader (h : M.Valid 1) :
    (lattices o p).Reader (predicates p G) where
  map {A} u := (h.emulates A.toReplica).em u.property.valid

private lemma grade {A X B : Block o p} (j : Jig A X B) (x : (lattices o p).P X) :
    (reader h).map ((lattices o p).sec j x) = (predicates p G).sec j ((reader h).map x) ∧
    (reader h).map ((lattices o p).proj j x) = (predicates p G).proj j ((reader h).map x) := by
  have g := h.grades j.flag
    (A.reps_hom X.toReplica j.add) (X.reps_hom B.toReplica j.trim)
    (.of_forall j.inj) (.of_forall j.exact) (.of_forall j.onto) x.property.valid
  exact ⟨Em.ext g.1.symm, Em.ext g.2.symm⟩

private lemma tests : (reader h).Tests where
  sub {A x y} e := ((h.emulates A.toReplica).em_le y.property.valid x.property.valid).mpr
    (Scale.gap_zero_of_le x.property.valid y.property.valid e)
  same {A x y} e := le_antisymm (α := Em G A.obj) e.2 e.1
  fee {A} x := ((h.laws A.toReplica).lon x.property.valid).trans (one_mul _)
  ref A t := by
    apply Em.ext
    change M.read A.toReplica (o.digitScale.rounded t (o.digit p A.toReplica).std) = _
    rw [((First.showsPP h).lattice A.toReplica).rounded Scale.valid_std t,(h.laws _).std]
    rfl
  shift {A} t x := Em.ext (((First.showsPP h).lattice A.toReplica).rounded x.property.valid t)
  box {A B} x y := h.em_direct A.toReplica B.toReplica x.property.valid y.property.valid
  sec j x := (grade h j x).1
  proj j x := (grade h j x).2

include h in
public theorem displays : Displays M :=
  ⟨_, (tests h).pass, fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk
