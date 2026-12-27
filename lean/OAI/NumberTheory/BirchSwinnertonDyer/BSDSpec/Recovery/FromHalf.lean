module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Reveal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.PrimeAPI

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

public theorem ellipticRecovery_of_reporter [Contour.Reporter] : EllipticRecovery := by
    have r : Ell.Decode.Registry := by
      refine ⟨primeTest, fun {T _} c => T.level_bound c.1 c.2, ?_⟩
      intro T U N M c d h
      exact Nat.cast_injective (U.level_unique ((T.level_congr U h _).mp c.2) d.2)
    refine ⟨?_, ?_, Ell.Decode.bit r⟩
    · intro T g
      obtain ⟨N,h⟩ := T.exists_level g
      exact ⟨N,⟨g,h⟩,T.level_bound g h,fun _ hx => T.level_unique hx h⟩
    · intro Y B k β obs T U N M _
      exact Ell.Decode.unique r

public theorem ellipticRecovery_of_halfPlane [BSD.Common.EC.HalfPlane] : EllipticRecovery :=
  @ellipticRecovery_of_reporter Contour.reporter_of_halfPlane

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
