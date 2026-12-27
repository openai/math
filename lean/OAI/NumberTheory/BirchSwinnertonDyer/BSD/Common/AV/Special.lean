module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Smooth proper models and mod n reduction
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry IsLocalRing

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

theorem AV.special_link (A : AV F) (M : GroupModel (LocalInt F) A.toGS)
    [IsIso M.generic] [M.scheme.IsSmooth] [hp : IsProper M.scheme.scheme.hom] :
    Function.Bijective M.points ∧
      (M.scheme.bc (residue _)).dim = A.dim ∧
      ((M.scheme.bc (residue _)).IsAV → A.Good) ∧
    ∀ (n : ℕ), (n : LocalRes F) ≠ 0 →
      ∃ e : A.ShortMW n ≃ₗ[ZMod n] Modn n (M.scheme.pt (residue _)),
        ∀ x, e (Modn.mk n (M.points x)) = Modn.mk n (M.scheme.map (residue _) rfl x) := by
  have h := M.isNeron_of_proper
  let i := A.localNeron_spec.mapIso h (.refl _)
  let j : A.special ≅ M.scheme.bc (residue _) := (GS.baseChange (residue _)).mapIso i
  refine ⟨h.bijective_points, (GS.dim_iso j).symm.trans A.dim_special, fun _ =>
    ⟨GS.IsAV.of_iso j, ?_⟩, fun n hn => ?_⟩
  · exact (Sch.prop_model_iff @IsProper (GS.modelOfIso i M.scheme.model)
      A.localNeron.scheme.model).mp hp
  · let f := LinearEquiv.ofBijective _ (Modn.map_bijective n _ h.bijective_points).1
    let g := LinearEquiv.ofBijective _ (M.scheme.short_residue n hn).1
    refine ⟨f.symm.trans g, fun x => ?_⟩
    change g (f.symm (f (Modn.mk n x))) = _
    rw [f.symm_apply_apply]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
