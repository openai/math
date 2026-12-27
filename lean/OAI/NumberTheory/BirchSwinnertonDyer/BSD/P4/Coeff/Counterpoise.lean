module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Counterpoise.CounterpoiseImpl

/-!
# Reading a loop exponent by a dual strict column

For a positive rank-one coefficient on which conjugation acts trivially,
at an odd prime. In `counterpoise` the loop exponent is the valuation of a
local pairing. Pair the Bloch–Kato exponential of the de Rham basis
with the localization at `p` of the dual strict cocycle, then take the
local invariant of the cup product.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common Hodge Module Function

variable {p : Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "r₀" => Ref.canon ℚ
local notation "v₀" => Place.finite (ratPlace p)

/-- `hw` says the dual column would be a basis of magnitude zero provided
nonzero, and `hval` specifies the pairing of the column with the rational
exponential. -/
theorem counterpoise {S : Finset Nat.Primes} {V : Coeff} [Unique V.ι]
    (hp : p ∈ S) (ho : p.val ≠ 2) (clean : V.Clean) (hc : V.conj = 1)
    (hs : V.Small S p)
    {N T : CRep R (GalS ℚ S)}
    [IsModuleTopology R N] [Module.Finite R N] [IsTorsionFree R N]
    [IsModuleTopology R T] [Module.Finite R T] [IsTorsionFree R T]
    (P : CRep.Pair (V.repS hs) N T)
    (ht : T.absGal.IsCyclP)
    (e : Bijective P.map)
    (rk : finrank R N = 1)
    (w : N.Pr)
    (hw : w ≠ 0 → N.PrOK ∧ alog p (N.Pr ⧸ Submodule.span R {w}) = N.shortfall)
    (inv : ((T.loc r₀ v₀).H 2) ≃ₗ[R] R)
    (b : Basis V.ι K (DR (base p) (V.localRep p).V))
    (c : K) (hne : c ≠ 0)
    (hval : ∀ (a : K) (x : (V.localRep p).toCRep.H1),
      V.dropExp p (b default) = a • (V.localRep p).zInc.H1 x →
      c = a * inv ((P.loc r₀ v₀).cup x (N.locH1 r₀ v₀ (.mk ⟨_, w.property.1⟩))))
    (d : Nat.Primes → ℚ) :
    V.Full p ∧ LinearIndependent K (fun _ : V.ι => (Symbol.loop V (fun _ => 1)).z p) ∧
    V.drop d S p (fun (_ : V.ι) => (Symbol.loop V (fun _ => 1)).z p) b = c.valuation := by
  exact Counterpoise.conclusion hp ho clean hc hs P ht e rk w hw inv b c hne hval d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
