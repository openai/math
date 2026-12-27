module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves.EvalLift

/-!
# Taylor coefficients and functoriality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CostCat C] [CostCat D] [Linear ℂ C] [Linear ℂ D] [CostLinear ℂ C] [CostLinear ℂ D]
  {P : C ⥤ D} [P.Additive] [P.Linear ℂ]
  (hp : (weightSys.{0} C).Preserves (weightSys D) P id)
  {X Y : EntCat C}

theorem specimen_map (z : ℂ) (l : ℕ) (W : X ⟶ Y) :
    specimen z l (hp.pentire.lift.map W) = hp.lift.map (specimen z l W) := by
  refine (MatSystem.hom_ext (Mat.ext fun i j => ?_)).symm
  have a := Mat.hasSum_iff.mp (W.entireEntries.hasSum_center z 1 l) i j
  have b := Mat.hasSum_iff.mp
    ((hp.pentire.lift.map W).entireEntries.hasSum_center z 1 l) i j
  refine (a.map P.mapAddHom (hp.continuous _ _)).unique ?_
  exact b.congr_fun (fun _ => P.map_smul _ _)

theorem voucher_map (T B : ℝ) (z : ℂ) (l : ℕ) (W : X ⟶ Y) :
    voucher T B z l (hp.pentire.lift.map W) = hp.lift.map (voucher T B z l W) := by
  rw [voucher,voucher,hp.lift.map_smul,specimen_map]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
