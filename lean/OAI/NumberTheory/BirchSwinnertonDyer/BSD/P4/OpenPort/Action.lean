module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action

/-!
# Operators of primary and geometric origin

Membership in the span of coefficient operators for
the complexified actions, including the action `entryProj`
of an endomorphism tensor of a split semiabelian variety.

`View`: compares cohomology for two systems naturally
on complex multiples of entry arrows. Thus also intertwines
all these actions, without requiring the realization itself
to be complex-linear.

E.g. for comparing the short and long recurrences.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open CategoryTheory BSD.Common Relative
open scoped TensorProduct

variable {S : Set Nat.Primes}
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
variable {D : Type*} [Category* D] [Preadditive D]
variable {H : C ⥤ D} [H.Additive]

section

variable (F : Entries S ⥤ C) [F.Additive]

lemma act_mem (X : Entries S) (b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj)) :
    act F X X b ∈ operators F X := by
  induction b with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul z f =>
    rw [act_tmul]
    exact Submodule.smul_mem _ _ (map_mem _ _)

variable {Y : GS ℚ} [Y.IsSplitSemiAV]

lemma entryAct_mem (hy : Entry S Y.primary) (b : ℂ ⊗[ℤ] (Y ⟶ Y)) :
    entryAct F hy hy b ∈ operators F _ :=
  act_mem F (present Y hy) (cofTensor b)

lemma entryProj_mem (hy : Entry S Y.primary) (b : ℂ ⊗[ℤ] End Y) :
    entryProj F hy b ∈ operators F _ :=
  entryAct_mem F hy (endAsHom b)

end

variable {F G : Entries S ⥤ C} [F.Additive] [G.Additive] (v : View H F G)

lemma View.act_natural (X Y : Entries S) (b : ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj)) :
    H.map (act F X Y b) ≫ (v.atObj Y).hom =
      (v.atObj X).hom ≫ H.map (act G X Y b) := by
  induction b with
  | add _ _ hx hy => simp only [map_add, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add, hx, hy]
  | tmul => rw [act_tmul, act_tmul]; exact v.natural _ _

variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]

lemma View.entryAct_natural (hy : Entry S Y.primary) (hz : Entry S Z.primary)
    (b : ℂ ⊗[ℤ] (Y ⟶ Z)) :
    H.map (entryAct F hy hz b) ≫ (v.atObj _).hom =
      (v.atObj _).hom ≫ H.map (entryAct G hy hz b) :=
  v.act_natural (present Y hy) (present Z hz) (cofTensor b)

lemma View.entryProj_natural (hy : Entry S Y.primary) (b : ℂ ⊗[ℤ] End Y) :
    H.map (entryProj F hy b) ≫ (v.atObj _).hom =
      (v.atObj _).hom ≫ H.map (entryProj G hy b) :=
  v.entryAct_natural hy hy (endAsHom b)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
