module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.GeoEnd.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SmallCounts.Tors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common BSDSpec.P8.VII CategoryTheory Polynomial

/-- Every geometric endomorphism is an integer. -/
theorem J.end_integer (φ : End (J.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ)))) :
    ∃ n : ℤ, φ = n • 𝟙 _ := by
  exact GeoEnd.integral φ

/-- No Tamagawa factors, including both places of bad reduction. -/
theorem J.tamagawa_eq_one (v : FPlace ℚ) : J.tamagawa v = 1 := by
  -- As in Good.localTamagawa_eq_one, now using geometric connectedness everywhere.
  let A := J.locAV v
  have : A.localNeron.scheme.GeomConnected := Wind.model_connected v
  have : A.special.GeomConnected := by unfold AV.special; infer_instance
  change (A.special.neutralι.app (.id _)).range.index = 1
  rw [AddSubgroup.index_eq_one, AddMonoidHom.range_eq_top]
  exact (GS.isoPt (asIso A.special.neutralι) _).surjective

/-- No torsion over any finite multiquadratic field. -/
theorem J.torsionFree {F : Type} [Field F] [NumberField F] [Algebra ℚ F]
    (h : IsGalois ℚ F ∧ ∀ g : Gal(F/ℚ), g ^ 2 = 1) :
    IsAddTorsionFree (J.pts F) := by
  exact SmallCounts.torsion_free h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
