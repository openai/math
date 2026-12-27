module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Generator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
# Unit eligibility and rationality of geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

namespace Rzn

theorem Obj.Geometric.rationalF' {A : Obj} (h : A.Geometric) : A.X.RationalF := by
  obtain ⟨X,i,rfl⟩ := h.exists
  exact X.realizeN_rationalF _ i

theorem unit_eligible' : unit.Eligible := by
  let X := QP.trivial Qbar
  let b := RingHom.id Qbar
  let S := (X.pt (arch b))
  let f : ℚ →ₗ[ℚ] (Betti S ℚ).slice 0 :=
    (Betti S ℚ).sliceProjLinear ℚ 0 ∘ₗ LinearMap.toSpanSingleton ℚ _ (bOne S ℚ)
  have hf : unit.Hom (X.realizeN b 0) f :=
    (X.hom_sliceProj b 0).comp (X.hom_unit_seat b).of_seat
  have hy : (X.realizeN b 0).Eligible :=
    .of_geometric (geometric_generator X 0)
  apply hy.piece (hf.piece_inj ?_)
  let x : S := ()
  suffices LeftInverse (fun y => bAtPt x y.val) f from this.injective
  intro q
  change bAtPt x ((Betti S ℚ).part 0 (q • bOne S ℚ)) = _
  rw [DG.part_smul, (deg_bOne ..).eq, map_rat_smul,bAtPt_bOne,smul_eq_mul,mul_one]

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
