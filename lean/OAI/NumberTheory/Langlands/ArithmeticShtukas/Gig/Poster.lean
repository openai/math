module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder

/-!
# Clip insert for sampling horizontal performances

For sampling we do not replay an entire appointment: deck data
and the palette need not maintain their ambient identification.
Nor do we replay an entire forecast. We hold placement wires,
actual terrain, and scale fixed under the frame sampler.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open Stereo Choreo

variable {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Fix placement office wires and weather while leaving the
forecast and choice of run to the market. -/
abbrev fixedOffice (U : UFrame I)
    (q : ℝ) (T : I → Terrain l (fun _ => a))
    (k : WireSys.Fuze (fun _ : I => X) (fun _ : I => (W.o p e).sys))
    (t : Terrain l (fun _ => a))
    (run : Mission.Run (fun _ : I => X) (W.o p e) l (fun _ => a)) :
    Office (fun _ => X) (W.o p e) l a U U :=
  ⟨t,q,run,.id U,T,k⟩

namespace Seat

variable (P : Seat W X U)

abbrev rescore (f : J → I) (d : Deck V) (g : Face)
    (A : ((W.bg.script S X).theme J).Patch)
    (s : J → Schedule S.clock) :
    Seat W X V :=
  ⟨P.dress,d,P.m.pull f,g,A,s⟩

/-- An era receipt sponsorable at this placement. -/
def Poster (D : Daylight S) (q : ℝ) (T : I → Terrain l (fun _ => a))
    (k : WireSys.Fuze (fun _ : I => X) (fun _ : I => (W.o p e).sys))
    (u : Tune l a) (j : ℚ) (fee : PIT.Qty → ℝ)
    (wide : PIT.Qty → Prop) (x : (P.series u.pair).Draft) : Prop :=
  ∃ t run, let O := fixedOffice U q T k t run
    P.Backs O ∧ P.Patron O D u j fee ∧
    (P.series u.pair).Resonates (O.meeting u j) wide (O.bill u j) x

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
