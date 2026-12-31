module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.DrivePact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall.Triangle

/-!
# Replay along a landfall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

open Stereo WireSys

variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)
variable (τ : Hall.Fold W.T r.Axis)
variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))
variable (t' : AlleyTerrain (W.scope a.d hq))
variable {wind : J → r.Packet → TimeGroup W.T.K}
variable {c : County g W.T.K J} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock J}
variable {a x b k r}

lemma Landfall.pact
    (n : Landfall a x b k wind c y) (f : Face) :
    Pact f b ((τ.flight (W.lock S) wind).drop b)
      (a.book W S r τ hq x b k t).run
      ((a.shadow k).book W hq V y t').run := by
  change Pact f b _ (driveRun b (W.probe S r τ a.d hq _)
    (probeTerrain (W.scope a.d hq) x b k)) _
  rw [n.terrain]
  exact drive_pact f b _ (fun _ => W.visitEmb a.d hq) _ (n.triangle W S τ hq) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
