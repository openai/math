module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.APIImpl

/-!
# Low alphabet operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4

namespace Coeff

variable {A B : Coeff}

lemma IsLow.of_iso (h : A.IsLow) (e : A ≅ B) : B.IsLow := by
  exact LowImpl.of_iso h e

lemma IsLow.sum (h : A.IsLow) (k : B.IsLow) : (A.sum B).IsLow := by
  exact LowImpl.sum h k

lemma IsLow.cartier (h : A.IsLow) : A.cartier.IsLow := by
  exact LowImpl.cartier h

lemma isLow_triv (ι : Shape) : (triv ι).IsLow := by
  exact LowImpl.triv ι

lemma isLow_unit : unit.IsLow := isLow_triv _

lemma isLow_tate : tate.IsLow := by
  exact LowImpl.tate

end Coeff

namespace Primary

variable {A B : Primary}

lemma low_triv (ι : Shape) : (triv ι).Low := Coeff.isLow_triv _

lemma low_unit : unit.Low := low_triv _

lemma low_tate : tate.Low := Coeff.isLow_tate

@[simp] lemma height_triv (ι : Shape) : (triv ι).height = 1 :=
  (low_triv _).height

@[simp] lemma height_unit : unit.height = 1 := low_unit.height

@[simp] lemma height_tate : tate.height = 1 := low_tate.height

lemma height_eq (e : A.obj ≅ B.obj) : A.height = B.height :=
  le_antisymm (A.height_le B.one_le_height (B.height_spec.of_iso e.symm))
    (B.height_le A.one_le_height (A.height_spec.of_iso e))

lemma height_sum_le (A B : Primary) :
    (A.sum B).height ≤ max A.height B.height :=
  (A.sum B).height_le (le_max_of_le_left A.one_le_height)
    ((A.height_spec.mono le_rfl (Int.ofNat_le.mpr (le_max_left ..))).sum
      (B.height_spec.mono le_rfl (Int.ofNat_le.mpr (le_max_right ..))))

namespace Low

lemma of_iso (h : A.Low) (e : A.obj ≅ B.obj) : B.Low := h.isLow.of_iso e

lemma sum (h : A.Low) (k : B.Low) : (A.sum B).Low := h.isLow.sum k

/-- The Cartier dual of a low primary. -/
@[instance_reducible] def cartier (h : A.Low) : Primary :=
  ⟨_, h.isLow.cartier.isPrimary⟩

@[simp] lemma cartier_obj (h : A.Low) : h.cartier.obj = A.obj.cartier := rfl

lemma low_cartier (h : A.Low) : h.cartier.Low := h.isLow.cartier

lemma cartier_cartier (h : A.Low) : h.low_cartier.cartier = A :=
  ObjectProperty.FullSubcategory.ext A.obj.cartier_cartier

end BSD.P4.Primary.Low

end OAI.NumberTheory.BirchSwinnertonDyer
