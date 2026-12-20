module

public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.C03.Sat

set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Masks

variable [GenericAPI] [InterpolationAPI] [StableAPI] [DiagTheory] [MasksKernel] [TrivialAPI]

private theorem kerMass_unique_pos
    {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X Y : RDiag A pr} (hx : X.Pre V) (hy : Y.Pre V)
    (B : Box) (w : ℝ) (h : 0 < X.rho) :
    X.kerMass B w * Y.rho = Y.kerMass B w * X.rho := by
  obtain ⟨M, hm⟩ := hx.exists_masks
  obtain ⟨N, hn⟩ := hy.exists_masks
  have mx := hm.price h
  have ny := hn.priceOf (hm.kernel h)
  have hr := mx.regular_box h B
  have px := mx.price_tapeKer w hr
  have py := ny.price_tapeKer w hr
  rw [hm.tape.tapeKer_box, AC.Bundle.price_def, AC.Bundle.Hom.sat_ker] at px
  rw [hn.tape.tapeKer_box, AC.Bundle.price_def, AC.Bundle.Hom.sat_ker] at py
  change X.kerMass B w = _ at px
  change Y.kerMass B w = _ at py
  rw [px, py]
  ring

public theorem rfUnique : RFUnique where
  kerMass {A} _ _ {pr} {V} {X} {Y} hx hy B w := by
    rcases lt_or_eq_of_le X.rho_nonneg with h | h
    · exact kerMass_unique_pos hx hy B w h
    rcases lt_or_eq_of_le Y.rho_nonneg with h' | h'
    · exact (kerMass_unique_pos hy hx B w h').symm
    · rw [← h, ← h', mul_zero, mul_zero]

end OAI.NumberTheory.BSD
