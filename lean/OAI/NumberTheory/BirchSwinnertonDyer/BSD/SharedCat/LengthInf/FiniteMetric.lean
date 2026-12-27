module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-!
# Metric compatibility for the finite-length subcategory

Also shows how to work with both rank metrics simultaneously.
-/

public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal RankMetric ERankMetric

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y : Fin C}

theorem edist_fin (S T : Subobject X) :
    edist S T = edist S.ambient T.ambient := by
  rw [edist_eq_edefect_add, edist_dist, dist_eq_dirDist_add,
    ENNReal.ofReal_add (dirDist_nonneg ..) (dirDist_nonneg ..),
    ofReal_dirDist, ofReal_dirDist]

theorem isometry_ambient : Isometry (fun S : Subobject X => S.ambient) :=
  fun S T => (edist_fin S T).symm

theorem edist_hom_fin (f g : X ⟶ Y) :
    edist f g = edist f.hom g.hom := by
  rw [edist_eq_erk, edist_dist, dist_eq_rk, ofReal_rk]
  rfl

theorem isometry_hom : Isometry (fun f : X ⟶ Y => f.hom) :=
  fun f g => (edist_hom_fin f g).symm

/-- The order isomorphism on subobjects as an isometry equivalence. -/
@[expose]
def ambientIsometryEquiv (X : Fin C) : Subobject X ≃ᵢ Subobject X.obj where
  toEquiv := (Subobject.ambientOrderIso X).toEquiv
  isometry_toFun := isometry_ambient

theorem complete_fin_iff : Length.Complete (Fin C) ↔
    ∀ X : C, elen X ≠ ∞ → CompleteSpace (Subobject X) := by
  constructor
  · intro h X hX
    exact (ambientIsometryEquiv ⟨X, hX⟩).completeSpace_iff.mp (h.completeSpace _)
  · intro h
    apply Length.Complete.of_completeSpace
    intro X
    exact (ambientIsometryEquiv X).completeSpace_iff.mpr (h _ X.property)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf
