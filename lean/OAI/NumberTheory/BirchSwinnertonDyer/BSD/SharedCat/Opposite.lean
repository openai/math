module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Opposite
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Length on the opposite
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : C} {X' Y' : Cᵒᵖ}

namespace Len

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len C M)

/-- Opposite length. -/
def opp : Len Cᵒᵖ M where
  toFun X' := L X'.unop
  zero' h := L.len_of_isZero h.unop
  nonneg' X' := L.len_nonneg X'.unop
  iso' e := (L.len_iso e.unop).symm
  exact' h := (L.len_shortExact h.unop).trans (add_comm ..)

@[simp] lemma opp_apply (X' : Cᵒᵖ) : L.opp X' = L X'.unop := rfl

lemma faithful_opp (h : L.Faithful) : L.opp.Faithful :=
  fun _ h' => (h h').op

lemma size_opp (S : Subobject X) : L.opp.size S.opp = L S.quot :=
  (L.opp.len_iso S.isoOpp).symm

lemma size_unopp (S : Subobject X') : L.size S.unopp = L.opp S.quot :=
  (L.len_iso S.isoUnopp).symm

lemma size_add_size_opp (S : Subobject X) : L.size S + L.opp.size S.opp = L X := by
  rw [size_opp, size_add_len_quot]

lemma size_add_size_unopp (S : Subobject X') :
    L.opp.size S + L.size S.unopp = L.opp X' := by
  rw [size_unopp, size_add_len_quot]

lemma rk_op (f : X ⟶ Y) : L.opp.rk f.op = L.rk f := by
  rw [L.rk_eq_len_image]
  conv_lhs => rw [← image.fac f]
  rw [op_comp, rk_epi_comp, rk_of_mono, opp_apply, unop_op]

lemma rk_unop (f : X' ⟶ Y') : L.rk f.unop = L.opp.rk f :=
  (L.rk_op f.unop).symm

lemma defect_opp (S T : Subobject X) : L.opp.defect S.opp T.opp = L.defect T S := by
  rw [L.defect_eq_rk, ← L.rk_op, op_comp, rk_comp_eq_defect, S.opp_as_image]
  rfl

lemma defect_unopp (S T : Subobject X') : L.defect S.unopp T.unopp = L.opp.defect T S := by
  rw [← defect_opp, Subobject.opp_unopp, Subobject.opp_unopp]

/-- Opposite length, other direction. -/
def unopp (L' : Len Cᵒᵖ M) : Len C M where
  toFun X := L' (op X)
  zero' h := L'.len_of_isZero h.op
  nonneg' X := L'.len_nonneg (op X)
  iso' e := (L'.len_iso e.op).symm
  exact' h := (L'.len_shortExact h.op).trans (add_comm ..)

@[simp] lemma unopp_apply (L' : Len Cᵒᵖ M) (X : C) : L'.unopp X = L' (op X) := rfl

@[simp] lemma unopp_opp : L.opp.unopp = L := rfl

@[simp] lemma opp_unopp (L' : Len Cᵒᵖ M) : L'.unopp.opp = L' := rfl

lemma faithful_unopp (L' : Len Cᵒᵖ M) (h : L'.Faithful) : L'.unopp.Faithful :=
  fun _ h' => (h h').unop

end Len

instance [Length C] : Length Cᵒᵖ :=
  .ofLen (Length.std C).opp ((Length.std C).faithful_opp Length.faithful)

instance [LengthInf C] : LengthInf Cᵒᵖ :=
  ⟨(LengthInf.std C).opp, (LengthInf.std C).faithful_opp LengthInf.faithful⟩

section

variable [LengthInf C]

@[simp] lemma elen_op (X : C) : elen (op X) = elen X := rfl

@[simp] lemma elen_unop (X' : Cᵒᵖ) : elen X'.unop = elen X' := rfl

lemma esize_opp (S : Subobject X) : esize S.opp = elen S.quot :=
  (LengthInf.std C).size_opp S

lemma esize_unopp (S : Subobject X') : esize S.unopp = elen S.quot :=
  (LengthInf.std C).size_unopp S

lemma esize_add_esize_opp (S : Subobject X) : esize S + esize S.opp = elen X :=
  (LengthInf.std C).size_add_size_opp S

lemma esize_add_esize_unopp (S : Subobject X') : esize S + esize S.unopp = elen X' :=
  (LengthInf.std C).size_add_size_unopp S

@[simp] lemma erk_op (f : X ⟶ Y) : erk f.op = erk f :=
  (LengthInf.std C).rk_op f

@[simp] lemma erk_unop (f : X' ⟶ Y') : erk f.unop = erk f :=
  (LengthInf.std C).rk_unop f

@[simp] lemma edefect_opp (S T : Subobject X) : edefect S.opp T.opp = edefect T S :=
  (LengthInf.std C).defect_opp S T

@[simp] lemma edefect_unopp (S T : Subobject X') : edefect S.unopp T.unopp = edefect T S :=
  (LengthInf.std C).defect_unopp S T

end

section

variable [Length C]

@[simp] lemma len_op (X : C) : len (op X) = len X := rfl

@[simp] lemma len_unop (X' : Cᵒᵖ) : len X'.unop = len X' := rfl

lemma size_opp (S : Subobject X) : size S.opp = len S.quot :=
  (Length.std C).size_opp S

lemma size_unopp (S : Subobject X') : size S.unopp = len S.quot :=
  (Length.std C).size_unopp S

lemma size_add_size_opp (S : Subobject X) : size S + size S.opp = len X :=
  (Length.std C).size_add_size_opp S

lemma size_add_size_unopp (S : Subobject X') : size S + size S.unopp = len X' :=
  (Length.std C).size_add_size_unopp S

@[simp] lemma rk_op (f : X ⟶ Y) : rk f.op = rk f :=
  (Length.std C).rk_op f

@[simp] lemma rk_unop (f : X' ⟶ Y') : rk f.unop = rk f :=
  (Length.std C).rk_unop f

@[simp] lemma dirDist_opp (S T : Subobject X) : dirDist S.opp T.opp = dirDist T S := by
  rw [dirDist_eq_defect, dirDist_eq_defect]
  exact (Length.std C).defect_opp S T

@[simp] lemma dirDist_unopp (S T : Subobject X') :
    dirDist S.unopp T.unopp = dirDist T S := by
  rw [dirDist_eq_defect, dirDist_eq_defect]
  exact (Length.std C).defect_unopp S T

@[simp] lemma dist_opp (S T : Subobject X) : dist S.opp T.opp = dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, dirDist_opp, dirDist_opp, add_comm]

@[simp] lemma dist_unopp (S T : Subobject X') : dist S.unopp T.unopp = dist S T := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, dirDist_unopp, dirDist_unopp, add_comm]

lemma isometry_opp : Isometry (Subobject.opp (X := X)) := Isometry.of_dist_eq dist_opp

lemma isometry_unopp : Isometry (Subobject.unopp (X' := X')) := Isometry.of_dist_eq dist_unopp

/-- Duality isometry. -/
def oppIsometryEquiv (X : C) : Subobject X ≃ᵢ Subobject (op X) where
  toEquiv := (Subobject.oppOrderIso X).toEquiv
  isometry_toFun := isometry_opp

instance [Length.Complete C] : Length.Complete Cᵒᵖ :=
  .of_completeSpace fun X' =>
    (oppIsometryEquiv X'.unop).completeSpace_iff.mp inferInstance

instance [MonoidalCategory C] [Length.Multiplicative C] : Length.Multiplicative Cᵒᵖ where
  len_tensor X' Y' := Length.Multiplicative.len_tensor X'.unop Y'.unop
  len_unit := Length.Multiplicative.len_unit (C := C)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
