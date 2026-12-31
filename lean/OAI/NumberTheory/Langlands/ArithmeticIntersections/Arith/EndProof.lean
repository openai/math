module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MosaicChart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link.LinkedRadix
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.Base.Good

/-!
# Richness: attaching radices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S : Arith}

theorem radixBase [OC.PathAPI] (B : Base) [B.Valid] : Nonempty B.R.Radix := by
  obtain ⟨p,q,h⟩ := exists_pair_ne Nat.Primes
  obtain ⟨L⟩ : Nonempty ((B.prime q).Link (B.prime p)) := B.ordinary.link _ _
  exact ⟨L.radix (B.coprime_prime h) (B.weight_prime _) (B.weight_prime _)⟩

theorem richProof [OC.PathAPI] [PlaceBridgeAPI]
    [SeparationTransport] [DiagonalSquareAPI] [LimitsAPI] [DiagonalAPI]
    [Transverse.BaseStrongAPI] [NeutralEchoAPI] [ECRetAPI] [LimitRetAPI] :
    RichAPI :=
  richAPI radixBase
    (by intro _ _ _ _ _ _ m _ r; exact (r.along m).some)
    (fun _ _ _ c r => (r.acrossScale c).choose)
    (fun _ _ _ r => r.enter)
    (fun p r => (Radix.star p r).some.s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
