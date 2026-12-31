module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Credential
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Claim

/-!
# Era receipt at the booking seat

The threshold in the high column of the usual `claim` is the appointment's threshold;
even higher columns can be used via `claimTo`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Cuisine Tide Stereo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat
variable (P : Seat W X U)
  (O : Office (fun _ => X) (W.o p e) l a U V)
  (u : Tune l a) (j : ℚ)

abbrev sheets :=
  Recipe U (P.years.lamp P.m) (Anchor.Plaque S)

abbrev claimTo (σ τ : Strait u.pair) (fee : PIT.Qty → ℝ) (r : P.sheets) :=
  Claim (P.series u.pair) P.buttons (dim S) σ τ fee
    (O.bill u j) (O.meeting u j) r

abbrev claimAt (σ : Strait u.pair) := P.claimTo O u j σ (u.high j)

abbrev claim := P.claimAt O u j (u.strait j)
abbrev claimHigh := P.claimAt O u j (u.high j)

end Seat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
