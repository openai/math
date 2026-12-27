module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weave


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory

namespace Ribbon

/-- Remove a branch (meaningful in the fitting and valid case). -/
noncomputable def remove (C : Context) (X Y : Ribbon) (b : Branch) :
    X.wide C ⟶ Y.wide C := by
  exact b.removal C X Y

end Ribbon
namespace Branch
open Ribbon

variable {C : Context} {b c : Branch} {X Y Z W : Ribbon}

/-- Fee bound. -/
theorem Fits.remove (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (Ribbon.remove C X Y b).Fits (b.fee X Y) := by
  exact h.fits_removal hx hy

/-- Commuting removals when both branches can be removed in either order. -/
theorem Square.comm (h : Square b c X Y Z W)
    (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C) (hw : W.Valid C) :
    remove C X Y b ≫ remove C Y W c = remove C X Z c ≫ remove C Z W b := by
  exact h.comm_removal hx hy hz hw

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
