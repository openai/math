module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Subquotient representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X : FRep k G) (S T : X.Subrep)

/-- Intersection S ∩ T viewed inside S. -/
@[instance_reducible]
def subInter : (X.sub S).Subrep where
  toSubmodule := T.toSubmodule.comap S.toSubmodule.subtype
  apply_mem_toSubmodule g _ h := T.apply_mem_toSubmodule g h

/-- Quotient of S by its intersection with T. -/
@[instance_reducible]
def subquot : FRep k G := (X.sub S).quot (X.subInter S T)

/-- Projection from S to the subquotient. -/
def mkSubquot : (X.sub S).Hom (X.subquot S T) :=
  ⟨(X.subInter S T).toSubmodule.mkQ, fun _ => LinearMap.ext fun _ => rfl⟩

theorem mkSubquot_surjective : Function.Surjective (X.mkSubquot S T) :=
  (X.subInter S T).toSubmodule.mkQ_surjective

theorem mkSubquot_eq_zero (x : X.sub S) : X.mkSubquot S T x = 0 ↔ x.1 ∈ T := by
  change (X.subInter S T).toSubmodule.mkQ x = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

theorem isSubquotient_subquot : (X.subquot S T).IsSubquotient X :=
  ⟨S, X.mkSubquot S T, X.mkSubquot_surjective S T⟩

end OAI.NumberTheory.Langlands.FRep
