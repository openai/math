module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shadow

/-!
# Rectangle restriction at finite coefficients

For ordinary pole systems, at any nonzero finite modulus:
* By restriction of saturated arrows, or more generally arrows
  across matching, to rectangle twists, no information is lost.
  This is true even comparing arrows across different exact
  realizations.
* Conversely every saturated operation on the rectangle sections
  admits extension to all twists.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits Log SharedCat P3

variable (R : Realization) [R.World] {D : Type*} [Category* D] [Abelian D]
  {I : Type} [Finite I] (m : ℕ) [NeZero m] (B : AxBlock ℝ I)

theorem rect_faithful_mod (L L' : Obj (RawOver (R.paletteMod m B.s)) ⥤ D)
    [PreservesFiniteLimits L] [PreservesFiniteLimits L'] :
    RectFaithful (P2.Γ ((R.framem m).mat B) ⋙ L) (P2.Γ ((R.framem m).mat B) ⋙ L') := by
  intro J u v; exact RectBridge.rect_faithful_mod R m B L L'

theorem rect_bijective_mod (d : I → Pole) :
    Function.Bijective (Sat.rect (F := P2.Γ ((R.framem m).mat B))
      (G := P2.Γ ((R.framem m).mat B)) (d := d)) := by
  exact RectBridge.rect_bijective_mod R m B d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
