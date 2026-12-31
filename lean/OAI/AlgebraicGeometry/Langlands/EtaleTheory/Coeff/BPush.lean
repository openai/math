module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.Cartesian
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.CohomPush

/-! # Pushforward as a cartesian step -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory Function

lemma evalPush_cartesian {X Y : Spc} (A : Coeff X) (f : X ⟶ Y) :
    (Step.mk (A := A.push f) f (A.evalPush f)).Cartesian := by
  intro V W g v w sq i
  convert A.pushRes_bijective f sq.flip i using 1
  exact funext fun x => A.pushRes_res f g sq.w w (𝟙 _) rfl i x

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
