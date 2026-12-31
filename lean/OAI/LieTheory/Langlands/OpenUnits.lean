module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# GL open in matrix space

If R has open units (e.g., a Hausdorff topological field), so does Mat R.
-/

public section

namespace OAI.LieTheory.Langlands

open Topology Matrix

variable {R ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R]
variable [DecidableEq ι] [Fintype ι]

instance : IsOpenUnits (Matrix ι ι R) where
  isOpenEmbedding_unitsVal := by
    let S := {A : Matrix ι ι R | IsUnit A}
    have hopen : IsOpen S := by
      have h := (IsOpenUnits.isOpenEmbedding_unitsVal (M := R)).isOpen_range
      convert h.preimage (continuous_id (X := Matrix ι ι R)).matrix_det using 1
      ext A
      exact Matrix.isUnit_iff_isUnit_det _
    let i (A : S) : GL ι R := A.prop.unit
    have hd : Continuous (fun A : S => GeneralLinearGroup.det (i A)) :=
      IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr
        continuous_subtype_val.matrix_det
    have eq (A : S) :
        ((i A)⁻¹).val = ((GeneralLinearGroup.det (i A))⁻¹).val • A.1.adjugate := by
      let B := ((GeneralLinearGroup.det (i A))⁻¹).val • A.1.adjugate
      have : (i A).val * B = 1 := by
        dsimp only [B]
        change A.1 * _ = _
        rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul]
        change (_ * (GeneralLinearGroup.det (i A)).val) • _ = _
        rw [Units.inv_mul, one_smul]
      exact left_inv_eq_right_inv (i A).inv_mul this
    have hi : Continuous i := by
      refine Units.continuous_iff.mpr ⟨continuous_subtype_val, ?_⟩
      simp only [eq]
      exact (Units.continuous_val.comp hd.inv).smul continuous_subtype_val.matrix_adjugate
    let e : (Matrix ι ι R)ˣ ≃ₜ S :=
      { toFun := fun x => ⟨x, x.isUnit⟩
        invFun := i
        left_inv := fun _ => Units.ext rfl
        right_inv := fun _ => rfl
        continuous_toFun := Units.continuous_val.subtype_mk _
        continuous_invFun := hi }
    exact hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end OAI.LieTheory.Langlands
