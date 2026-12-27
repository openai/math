module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine.Comparator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.Independence

/-!
# Positive leading coefficient
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine

open BSD BSD.Common Abelian

open BSD.P8.Affine (overAV)

variable {K F : Type} [Field K] [NumberField K]
variable [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable (A : AV K)
variable {k : Type} [Field k] [Finite k] (e : Gal(F/K) ≃* Γ k)

lemma positive : Positive A.spec e := by
  let := Places.canonical K
  let := Places.canonical (M e)
  let := Places.canonical (N e)
  intro χ T hχ h
  rw [(isTwist_iff ..).mp h]
  let Y := overAV (D e) A
  change (ofCovariant (eul A e χ)).HasLeading (Y.rank - A.rank)
    (Complex.ofReal (Y.spec.B / _))
  let : Places (BSD.P8.Affine.M e) := inferInstanceAs (Places (M e))
  let : Places (BSD.P8.Affine.N e) := inferInstanceAs (Places (N e))
  obtain ⟨hl, _, hp⟩ := BSD.P8.Affine.positive_phase A e IsAlgClosed.lift χ hχ
  have hl' : A.rank ≤ Y.rank := hl
  rw [AV.spec_B, AV.spec_B, leading_iff, Nat.cast_sub hl']
  exact hp

public theorem absolute : Absolute := by
  intro K F _ _ _ _ _ _ k _ _ A e hA
  exact positive hA.av e

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Affine
