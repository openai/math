module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tunnel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortImpl

/-!
# Port V
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

open SharedCat

universe v
variable {p : Cfg} {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E]
  (X : Raw p C) (Y : Raw p D) (Z : Raw p E)

variable {X Y Z} (x : Valid X) (y : Valid Y) (z : Valid Z)

namespace Valid

/-- Positive port. -/
noncomputable def V [fl : Flooring p] (_x : Valid X) : Finset ℝ ⥤ PIP C := by exact _x.vImpl

variable [fl : Flooring p]
noncomputable def vmap (F : Tunnel C D) (f : X.post F.base ⟶ Y) :
    x.V ⋙ F.pip ⟶ y.V := by exact Between.vImpl (show Between x y from ⟨F, f⟩)

abbrev vhom {Y : Raw p C} (y : Valid Y) (f : X ⟶ Y) :
    x.V ⟶ y.V := x.vmap y (Tunnel.id C) f

end Valid
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
