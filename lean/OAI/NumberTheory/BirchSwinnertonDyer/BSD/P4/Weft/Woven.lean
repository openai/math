module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Crossing


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open P5.Delta

universe v u

/-- The winding deformation of the omission band, comparing it to
a two-term model on a crystalline object. -/
noncomputable def woven (s : Setting) (b : Soundings) (h : brisk s b) :
    Bundle s b h := by
  exact (lighthouse s).weave h

/-- This is a quasi-isomorphism through any additive functor into
an abelian category, with the variable specialized to any natural
endomorphism of the functor. -/
theorem woven_flows (s : Setting) (b : Soundings) (h : brisk s b) :
    (woven s b h).w.Flows.{v,u} := by
  unfold woven; exact weave_flows s b h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
