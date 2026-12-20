module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Second

/-! Ample atlas of the curve. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

theorem ampleCover : (E.theta A).AmpleCover := by
  refine .mk (fun b : Bool => if b then E.finiteSub A else E.secondSub A) ?_ ?_ ?_
  · intro R P
    rcases P.x_or_z with h|h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro (_|_)
    · exact E.secondSub_isAffine A
    · exact E.finiteSub_isAffine A
  · rintro (_|_)
    · exact ⟨2, by decide, _, E.sx_mem A, rfl⟩
    · exact Line.opens_D _ (E.sz_mem A)

instance : (E.X A).Admissible := (E.ampleCover A).admissible

end OAI.NumberTheory.BSD.RADCOM.Curve
