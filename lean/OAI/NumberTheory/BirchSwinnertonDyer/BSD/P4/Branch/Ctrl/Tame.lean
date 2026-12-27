module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Pocket.Pocket

/-!
# Tame estimate for branch removal
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch

variable {I : Type} {u : I → ℝ} {b : I → Branch} {X Y : I → Ribbon} {C : Context}

theorem Ctrl.remove_tame (h : Ctrl u b X) (hx : Ribbon.Ctrl C u X) (hy : Ribbon.Ctrl C u Y)
    (hf : ∀ i, (b i).Fits (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => Ribbon.remove C (X i) (Y i) (b i)) := by
  exact Pocket.tame h hx hy hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch
