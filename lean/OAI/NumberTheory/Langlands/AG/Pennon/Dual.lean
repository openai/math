module

public import OAI.NumberTheory.Langlands.AG.PennonBasic
public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom
import OAI.NumberTheory.Langlands.Subline.SublineDual

/-!
# Comparing with quotient convention
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Pennon

variable (M : Bund X)

/-- Dual of the universal inclusion. -/
def restrict : (QC.pull (π M.obj)).obj (QC.dual M) ⟶ (flag M.obj).dual.sheaf :=
  QC.dualMap (flag M.obj).bund ((Bund.pull _).obj M) (incl M.obj)

lemma surjective_restrict : QC.Surjective (restrict M) :=
  fun _ x => x.2.surjective_restrict

def toProj : Pennon M.obj ⟶ ProjB (QC.dual M) :=
  Grass.lift (π M.obj) (QC.dual M) (flag M.obj).dual.isLine _ (surjective_restrict _)

lemma toProj_π :
    toProj M ≫ Grass.π _ _ = π M.obj := rfl

def toProjIso : (QC.pull (toProj M)).obj (Grass.Q _ _) ≅ (flag M.obj).dual.sheaf :=
  Grass.liftIso (π M.obj) (QC.dual M) (flag M.obj).dual.isLine _ (surjective_restrict _)

instance : IsIso (toProj M) := by
  rw [Space.isIso_iff_bijective]
  intro C
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    obtain rfl : x = y := congrArg Grass.Point.base e
    have h := eq_of_heq (Grass.Point.mk.inj e).2
    exact congrArg (Sigma.mk x) (v.unique_restriction (M.property x) u
      (le_of_eq (congrArg QuotientPoint.kernel h.symm)))
  · rintro ⟨x,u⟩
    obtain ⟨v,h⟩ := Subline.exists_restriction (M.property x) u.hasRank u.kernel.mkQ
      u.kernel.mkQ_surjective
    exact ⟨⟨x,v⟩,congrArg (Grass.Point.mk x) (QuotientPoint.ext
      (h.trans (Submodule.ker_mkQ u.kernel)))⟩

end OAI.NumberTheory.Langlands.AG.Pennon
