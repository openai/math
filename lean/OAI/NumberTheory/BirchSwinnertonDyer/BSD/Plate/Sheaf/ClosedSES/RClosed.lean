module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RLocal

/-!
# Closed SES gives strict short exact sequence on RΓ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf.ClosedSES

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : CMap Y X} {A B : Sheaf X} {C : Sheaf Y} {j k : ℤ}
open Function

section
variable {i : A.Hom B j} {p : B.Map f C k} (s : ClosedSES i p)

def factor : i.range.Quot.Map f C k :=
  i.range.liftQ p (fun y b => (s.exact y b).mpr)

lemma factor_compose : s.factor.composeRight i.range.mkQ = p := by
  ext y b
  exact i.range.liftQ_mkQ p (fun y b => (s.exact y b).mpr) y b

lemma bijective_factor : s.factor.Bijective := by
  rw [Map.bijective_iff, factor, Sub.liftQ_surjective, Sub.liftQ_injective]
  exact ⟨fun y b => (s.exact y b).mp, s.surj⟩

include s in
lemma quot_miss (x) (hx : x ∉ Set.range f) : Subsingleton (i.range.Quot.stalk x) := by
  constructor
  intro u v
  obtain ⟨b,rfl⟩ := i.range.surjective_mkQ x u
  obtain ⟨c,rfl⟩ := i.range.surjective_mkQ x v
  exact i.range.mkQ_eq.mpr (s.miss x hx (b-c))

include s

private lemma factor_bijective_RΓ : Bijective s.factor.RΓ :=
  s.bijective_factor.RΓ_of_closed s.closed s.quot_miss

lemma inj_RΓ : Injective i.RΓ := s.injective.RΓ

lemma exact_RΓ : Exact i.RΓ p.RΓ := by
  rw [← s.factor_compose, Map.RΓ_composeRight]
  have t : ExactHom i i.range.mkQ := fun _ _ => i.range.mkQ_eq_zero
  intro x
  exact (map_eq_zero_iff s.factor.RΓ s.factor_bijective_RΓ.1).trans (t.RΓ x)

lemma surj_RΓ : Surjective p.RΓ := by
  rw [← s.factor_compose, Map.RΓ_composeRight]
  exact s.factor_bijective_RΓ.2.comp i.range.surjective_mkQ.RΓ

lemma RΓ : DG.SES i.RΓ.fromRaise p.RΓ.toRaise :=
  ⟨s.inj_RΓ, s.exact_RΓ, s.surj_RΓ⟩

end

lemma RΓLeft {i : A.Hom B j} {p : B.Map f C} (s : ClosedSES i p) :
    DG.SES i.RΓ.fromRaise p.RΓ :=
  ⟨s.inj_RΓ, s.exact_RΓ, s.surj_RΓ⟩

lemma RΓRight {i : A.Hom B} {p : B.Map f C k} (s : ClosedSES i p) :
    DG.SES i.RΓ p.RΓ.toRaise :=
  ⟨s.inj_RΓ, s.exact_RΓ, s.surj_RΓ⟩

lemma RΓZero {i : A.Hom B} {p : B.Map f C} (s : ClosedSES i p) :
    DG.SES i.RΓ p.RΓ :=
  ⟨s.inj_RΓ, s.exact_RΓ, s.surj_RΓ⟩

end Sheaf.ClosedSES
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
