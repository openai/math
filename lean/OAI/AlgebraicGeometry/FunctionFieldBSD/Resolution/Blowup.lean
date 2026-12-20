module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
public import OAI.AlgebraicGeometry.Blowup.ReesModel
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Projectivity of the blowup used in supported resolution -/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.Scheme IdealSheafData

/-- A Rees blowup of a projective variety is projective over that variety. -/
public theorem projective_of_blowup {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    {I : X.IdealSheafData} {f : Y ⟶ X} (hf : OAI.AlgebraicGeometry.IsBlowup I f)
    {S : Scheme} [IsAffine S] (s : X ⟶ S) [IsProjective s] : IsProjective f := by
  have h := OAI.AlgebraicGeometry.Blowup.hasUniversalProperty_iff_isBlowup.mpr hf
  have isCartier_iff {Z : Scheme.{0}} (J : Z.IdealSheafData) :
      J.IsCartier ↔ OAI.AlgebraicGeometry.IdealSheaf.IsCartier J := by
    rw [IdealSheafData.isCartier_iff, OAI.AlgebraicGeometry.IdealSheaf.IsCartier]
    simp only [exists_prop]
  have hBlowup : I.IsBlowup f :=
    ⟨(isCartier_iff _).mpr h.isCartier, fun g hg => h.universal g ((isCartier_iff _).mp hg)⟩
  have hfg : I.FG := fun U =>
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    IsNoetherian.noetherian _
  have := IsProjective.isQuasiProjective s
  exact hBlowup.isProjective hfg s

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
