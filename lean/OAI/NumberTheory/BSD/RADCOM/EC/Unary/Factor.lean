module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Points

/-! Splitting of the pullback of a point by multiplication. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory

class UnaryFactor : Prop where
  factor {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {n : ℤ} (hn : (n : F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Function.Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧
      (n • 𝟙 (E.X F)).comap (E.zAt a.toProj) = u * ∏ i, E.zAt (x i).toProj

end OAI.NumberTheory.BSD.RADCOM
