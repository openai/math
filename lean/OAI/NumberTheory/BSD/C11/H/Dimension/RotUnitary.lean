module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Multi
public import OAI.NumberTheory.BSD.C08.Split.IsUnitary
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The rotation group is a full unitary group

For applying the splitting theorem to multiplicity coordinates.
Use the commutant of the right quaternionic action, a real C-star-algebra.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11.Rot

private abbrev E (a : ℕ) := Multi a →L[ℝ] Multi a

private def right (a : ℕ) (q : ℍ) : E a :=
  (Multi.action.flip q).toContinuousLinearMap

private def A (a : ℕ) : StarSubalgebra ℝ (E a) :=
  StarSubalgebra.centralizer ℝ (Set.range (right a))

variable {a : ℕ}

private theorem finite : FiniteDimensional ℝ (A a) := by
  change FiniteDimensional ℝ (A a).toSubalgebra.toSubmodule
  infer_instance

private theorem op_unitary (r : Rot a) : r.op ∈ unitary (E a) :=
  (Unitary.linearIsometryEquiv.symm r.iso).property

private theorem star_op (r : Rot a) : star r.op = r⁻¹.op := by
  have h := Unitary.linearIsometryEquiv.symm.map_inv r.iso
  exact (congrArg Subtype.val h).symm

private theorem comm_right (r : Rot a) (q : ℍ) : Commute (right a q) r.op :=
  DFunLike.ext _ _ fun x => (r.apply_rsmul x q).symm

private theorem op_mem (r : Rot a) : r.op ∈ A a := by
  apply (StarSubalgebra.mem_centralizer_iff ℝ).mpr
  rintro _ ⟨q,rfl⟩
  refine ⟨(comm_right r q).eq, Commute.star_left ?_⟩
  rw [star_op]
  exact comm_right ..

private def into : Rot a →* unitary (A a) where
  toFun r :=
    ⟨⟨r.op, op_mem r⟩, Subtype.ext (op_unitary r).1, Subtype.ext (op_unitary r).2⟩
  map_mul' _ _ := Subtype.ext <| Subtype.ext rfl
  map_one' := Subtype.ext <| Subtype.ext rfl

private theorem isometry_into : Isometry (into (a := a)) :=
  fun r s => op_isometry r s

private theorem surjective_into : Function.Surjective (into (a := a)) := by
  rintro ⟨⟨f,hf⟩,hunit⟩
  have hu : f ∈ unitary (E a) :=
    ⟨congrArg Subtype.val hunit.1, congrArg Subtype.val hunit.2⟩
  have hr : f ∈ Set.range op := by
    rw [range_op]
    refine ⟨ContinuousLinearMap.norm_map_of_mem_unitary hu, fun x q => ?_⟩
    have hc := (StarSubalgebra.mem_centralizer_iff ℝ).mp hf _ ⟨q,rfl⟩
    exact DFunLike.congr_fun hc.1.symm x
  obtain ⟨r,rfl⟩ := hr
  exact ⟨r,rfl⟩

public theorem isUnitary (a : ℕ) : C08.Split.IsUnitary (Rot a) :=
  ⟨A a, inferInstance, inferInstance, inferInstance, inferInstance, finite,
    MulEquiv.ofBijective into ⟨isometry_into.injective, surjective_into⟩, isometry_into⟩

end OAI.NumberTheory.BSD.C11.Rot
