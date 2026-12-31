module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.SkyExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResolverClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Selectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyFinish

/-!
# Spectral energy theorem: closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

universe u

theorem modesTheory : ModesTheory.{u} := by
  constructor
  intro G _ _ _ _ _ _ _ _ E S h he
  let := signedTheory
  obtain ⟨s⟩ := he.sky
  have eq := s.exact_energy
  have hw : s.Heavy := s.heavy
  obtain ⟨central,pairs,residual⟩ := eq.finish hw
  have hM : modeMeasure S h = s.M :=
    funext fun X => (pairs X).eq_spectralMeasure.symm
  refine ⟨?_, by rw [hM]; exact eq⟩
  let := resolverTheory.{u}
  obtain ⟨resolvent,nz⟩ := ResolverTheory.resolve he (by rw [hM]; exact eq)
    s.scalar (by rw [hM]; exact pairs) (by rw [hM]; exact s.reflect)
  exact
    { sparse := he.sparse
      scalar := s.scalar
      prob := he.prob
      central := central
      pair X := by rw [hM]; exact pairs X
      ne_zero := nz
      mass X t := by
        rw [hM]
        exact fun hx => hw.mass X t (hw.support X hx)
      mass_zero X a := by
        rw [hM]
        exact fun hx => hw.mass_zero X a (hw.support X hx)
      reflection X Y c := by rw [hM]; exact s.reflect X Y c
      residual := residual
      resolvent := resolvent }

end OAI.NumberTheory.Langlands.ArithmeticIntersections
