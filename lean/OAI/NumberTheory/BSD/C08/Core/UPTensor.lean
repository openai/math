module

public import OAI.NumberTheory.BSD.C08.Core.UP
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C08.Core.RLimRect

/-! The tensor rectangle on generic-cut ultrapowers. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} [A.Tensor] (B D : A.Bundle)

def upRect : Rect B.UP D.UP (B ⊗ᵦ D).UP :=
  B.upLim.rect D.upLim (B ⊗ᵦ D).upLim (fun _ => B.fiber.rect D.fiber) (by simp)

theorem up_tens (X : ℝ → B.Cut) (Y : ℝ → D.Cut) :
    (B ⊗ᵦ D).up (fun n => X n ⊗ₛ Y n) = (B.upRect D).box (B.up X) (D.up Y) := by
  rw [upRect, up, up, up, RLim.rect_box]
  rfl

theorem up_cross (X : ℝ → B.Cut) (Y : ℝ → D.Cut) :
    (B ⊗ᵦ D).up (fun n => (X n).cross (Y n)) = (B.upRect D).cross (B.up X) (D.up Y) := by
  rw [upRect, up, up, up, RLim.rect_cross]
  rfl

theorem up_tens_top (X : ℝ → B.Cut) :
    (B ⊗ᵦ D).up (fun n => X n ⊗ₛ ⊤) = (B.upRect D).left (B.up X) := by
  simpa only [D.up_top, Rect.box_top_right] using B.up_tens D X (fun _ => ⊤)

theorem up_top_tens (Y : ℝ → D.Cut) :
    (B ⊗ᵦ D).up (fun n => ⊤ ⊗ₛ Y n) = (B.upRect D).right (D.up Y) := by
  simpa only [B.up_top, Rect.box_top_left] using B.up_tens D (fun _ => ⊤) Y

theorem fix_tens (X : B.Cut) (Y : D.Cut) :
    (B ⊗ᵦ D).fix (X ⊗ₛ Y) = (B.upRect D).box (B.fix X) (D.fix Y) :=
  B.up_tens D (fun _ => X) (fun _ => Y)

theorem fix_cross (X : B.Cut) (Y : D.Cut) :
    (B ⊗ᵦ D).fix (X.cross Y) = (B.upRect D).cross (B.fix X) (D.fix Y) :=
  B.up_cross D (fun _ => X) (fun _ => Y)

theorem fix_tens_top (X : B.Cut) :
    (B ⊗ᵦ D).fix (X ⊗ₛ ⊤) = (B.upRect D).left (B.fix X) :=
  B.up_tens_top D (fun _ => X)

theorem fix_top_tens (Y : D.Cut) :
    (B ⊗ᵦ D).fix (⊤ ⊗ₛ Y) = (B.upRect D).right (D.fix Y) :=
  B.up_top_tens D (fun _ => Y)

end OAI.NumberTheory.BSD.AC.Bundle
