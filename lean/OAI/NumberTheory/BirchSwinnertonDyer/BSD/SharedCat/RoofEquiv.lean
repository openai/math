module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-!
# Roofs as objects of the finite-length category

Moving between ambient cuts and subobjects in the finite-length category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal

universe v u

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {X Y Z : C}

namespace Roof

variable (R : Roof X)

/-- Bundled finite object corresponding to a roof. -/
def obj : LengthInf.Fin C := ⟨R.cut,R.finite⟩

abbrev arrow : R.obj.obj ⟶ X := R.cut.arrow

instance : Mono R.arrow := inferInstanceAs (Mono R.cut.arrow)

lemma push_arrow_le (T : Subobject R.obj.obj) : push R.arrow T ≤ R.cut :=
  (push_mono _ le_top).trans_eq (push_arrow_top _)

lemma push_pull_arrow (T : Subobject X) : push R.arrow (pull R.arrow T) = R.cut ⊓ T := by
  rw [push_pull,← push_top,show push R.arrow ⊤ = R.cut from push_arrow_top _]

lemma len_obj : len R.obj = rsize R.cut := rfl

section
variable [SubobjectComplete C]

def inRoof : Subobject R.obj.obj ≃o UnderRoof R where
  toFun T := ⟨_,R.push_arrow_le T⟩
  invFun U := pull R.arrow U.cut
  left_inv _ := pull_push_of_mono _ _
  right_inv U := UnderRoof.ext ((R.push_pull_arrow U.cut).trans (inf_eq_right.mpr U.below))
  map_rel_iff' := by
    intro T S
    change push R.arrow T ≤ push R.arrow S ↔ _
    rw [push_le_iff_le_pull,pull_push_of_mono]

/-- Order equivalence from ambient cuts below the roof to finite-category subobjects. -/
def equiv : UnderRoof R ≃o Subobject R.obj :=
  ((ambientOrderIso _).trans R.inRoof).symm

lemma cut_equiv_symm (T : Subobject R.obj) :
    (R.equiv.symm T).cut = push R.arrow T.ambient := rfl

lemma ambient_equiv (U : UnderRoof R) :
    (R.equiv U).ambient = pull R.arrow U.cut :=
  (ambientOrderIso _).apply_symm_apply _

@[simp] lemma size_equiv_symm (T : Subobject R.obj) : size (R.equiv.symm T) = size T := by
  rw [UnderRoof.size_eq,cut_equiv_symm,rsize_push_of_mono,LengthInf.size_fin]; rfl

@[simp] lemma size_equiv (U : UnderRoof R) : size (R.equiv U) = size U := by
  rw [← size_equiv_symm,R.equiv.symm_apply_apply]

def isometryEquiv : IsometryEquiv (UnderRoof R) (Subobject R.obj) where
  toEquiv := R.equiv.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun U V ↦ by
    change dist (R.equiv U) (R.equiv V) = _
    rw [LengthLattice.dist_eq,← map_sup,← map_inf,size_equiv,size_equiv,
      LengthLattice.dist_eq]

instance [Length.Complete (LengthInf.Fin C)] : CompleteSpace (UnderRoof R) :=
  R.isometryEquiv.completeSpace_iff.mpr inferInstance

end

variable (S : Roof Y) (T : Roof Z) {f : X ⟶ Y} {g : Y ⟶ Z} (h : MapsTo f R.cut S.cut)

def restrict (h : MapsTo f R.cut S.cut) : R.obj ⟶ S.obj := ⟨h.restrict⟩

lemma restrict_arrow : (R.restrict S h).hom ≫ S.arrow = R.arrow ≫ f :=
  h.restrict_arrow

lemma restrict_comp (k : MapsTo g S.cut T.cut) :
    R.restrict T (h.comp k) = R.restrict S h ≫ S.restrict T k := by
  ext
  exact h.restrict_comp k

variable [SubobjectComplete C]

lemma cut_push (U : Subobject R.obj) :
    (S.equiv.symm (push (R.restrict S h) U)).cut = push f (R.equiv.symm U).cut := by
  rw [cut_equiv_symm,ambient_push,← push_comp,restrict_arrow,push_comp,cut_equiv_symm]

lemma cut_pull (V : Subobject S.obj) :
    (R.equiv.symm (pull (R.restrict S h) V)).cut = R.cut ⊓ pull f (S.equiv.symm V).cut := by
  rw [← push_pull_arrow,← pull_comp,← R.restrict_arrow S h,pull_comp,
    cut_equiv_symm,cut_equiv_symm,ambient_pull,pull_push_of_mono]

@[simp] lemma dirDist_equiv (U V : UnderRoof R) :
    dirDist (R.equiv U) (R.equiv V) = dirDist U V := by
  simp [dirDist,← map_inf]

end Roof

namespace UnderRoof

variable [SubobjectComplete C] {R : Roof X}

lemma ofReal_dirDist (U V : UnderRoof R) :
    ENNReal.ofReal (dirDist U V) = edefect U.cut V.cut := by
  rw [← R.dirDist_equiv,LengthInf.ofReal_dirDist,← edefect_push_of_mono R.arrow,
    ← Roof.cut_equiv_symm,← Roof.cut_equiv_symm,
    R.equiv.symm_apply_apply,R.equiv.symm_apply_apply]

end UnderRoof

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
