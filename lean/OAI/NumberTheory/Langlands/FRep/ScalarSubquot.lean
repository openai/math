module

public import OAI.NumberTheory.Langlands.FRep.FRepSubquot
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
public import OAI.NumberTheory.Langlands.FieldSubmodule

/-!
# Base change on subrepresentations and quotients
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {σ : k →+* l}
  {G : Type*} [Group G]
  {X : FRep k G} {Y : FRep l G}
  (f : X →ₛₗ[σ] Y)
  (hf : IsBC f)
  (hc : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
  {S T : X.Subrep} {S' T' : Y.Subrep}

include hf hc

theorem map_sub_of_isBC (hS : spanMap f S.toSubmodule = S'.toSubmodule) :
    ((X.sub S).map σ).Iso (Y.sub S') :=
  iso_map_of_isBC _ (fun g x => Subtype.ext (hc g x.val)) (hf.restrict_field hS)

theorem map_quot_of_isBC (hS : spanMap f S.toSubmodule = S'.toSubmodule) :
    ((X.quot S).map σ).Iso (Y.quot S') :=
  iso_map_of_isBC _ (fun g y => by
    obtain ⟨x, rfl⟩ := S.toSubmodule.mkQ_surjective y
    exact congrArg S'.toSubmodule.mkQ (hc g x)) (hf.mapQ_of_eq hS)

theorem map_subquot_of_isBC (hS : spanMap f S.toSubmodule = S'.toSubmodule)
    (hT : spanMap f T.toSubmodule = T'.toSubmodule) :
    ((X.subquot S T).map σ).Iso (Y.subquot S' T') := by
  refine map_quot_of_isBC (X := X.sub S) (Y := Y.sub S') _ (hf.restrict_field hS)
    (fun g x => Subtype.ext (hc g x.val)) ?_
  have e := (hf.restrict_field hS).spanMap_comap_field hf
    (u := S.toSubmodule.subtype) (v := S'.toSubmodule.subtype) (fun _ => rfl) T.toSubmodule
  rw [hT] at e
  exact e

end OAI.NumberTheory.Langlands.FRep
