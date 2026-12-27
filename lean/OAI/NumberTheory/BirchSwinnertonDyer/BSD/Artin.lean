module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.ArtinImpl.ArtinImpl


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open BSDSpec.Abelian

theorem P8.Packet.twistValues : TwistValues := by
  exact P8.Packet.ArtinImpl.twistValues

namespace Common.AV

theorem twistValue_ne_zero_of_surjective {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (A : AV K)
    {π : Galois K →* Gal(L/K)} (hπ : BSDSpec.P8.Restriction π)
    {χ : Gal(L/K) →* ℂ} (hχ : χ ≠ 1)
    (hsurj : Function.Surjective (A.extend K L)) :
    A.spec.TwistOk (χ.comp π) ∧ A.spec.twistValue (χ.comp π) ≠ 0 := by
  exact P8.Packet.ArtinImpl.ne_zero A hπ hχ hsurj

end Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
