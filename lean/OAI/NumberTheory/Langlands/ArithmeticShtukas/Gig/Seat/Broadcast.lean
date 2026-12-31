module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Credential
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Admissions

/-!
# Episode for a horizontal booking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Rush Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)
    (O : Office (fun _ => X) (W.o p e) l a U V)
    (w : J → ℝ)

abbrev ep : Episode l a V :=
  ⟨⊤,P.f,O.T,O.t,w⟩

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

/-!
# On-air credential
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Oasis Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)
    (O : Office (fun _ => X) (W.o p e) l a U V)

open Rush
variable {P O} {w : J → ℝ} {D : Daylight S} {u : Tune l a}

lemma Hosts.onAir (h : P.Hosts O w) (cred : P.Credential O D u) :
    (P.ep O w).OnAir D u where
  sky := (cred.at_route h.opens.live).sky
  ci := h.performance.finale.active.ci
  time := h.performance.finale.active.time
  valid := by
    obtain ⟨_,δ,s⟩ := h.performance.finale.active.rows.exists
    exact δ.valid s.time
  good := goodStage h.performance.fitting
  unbounded := h.performance.wide

lemma Hosts.open_ticket (h : P.Hosts O w) (cred : P.Credential O D u)
    {n} (k : P.Admits O w n) :
    (P.ep O w).Open (flick W e l) u (P.arrived O) n :=
  h.performance.here h.seated k cred.covers

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
