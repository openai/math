module

public import OAI.NumberTheory.Langlands.AG.SupCarries
public import OAI.NumberTheory.Langlands.AG.Op.Leads

/-!
# Operations on supported classes respect the grading
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable {X Y : Space k} {s : Set X.Pt} {i : Y ⟶ X}

lemma Carries.send_part (hi : Carries i s) (x : Op i) (d : ℤ) :
    hi.send (x.part d) = (hi.send x).part d :=
  (x.part_post hi.bequiv.proper (of_closed hi.closed).rep hi.map_incl d).symm

lemma SupOp.pull_part (hs : IsClosed s) (f : Y ⟶ X) {t} (e : ptMap f ⁻¹' s = t)
    (x : SupOp s) (d : ℤ) :
    pull f e (x.part d) = (pull f e x).part d :=
  x.part_base (Carries.of_closed hs).rep d (EO.change f e)

end OAI.NumberTheory.Langlands.AG
