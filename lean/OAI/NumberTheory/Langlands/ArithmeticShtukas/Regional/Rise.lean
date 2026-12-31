module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Parallels
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat

/-!
# Replay across terrain growth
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
open Stereo

namespace Pass

variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))

variable {x} {U : UFrame I} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

lemma encore (t' : AlleyTerrain (W.scope p.v.d hq)) (e : Ramp.LE U.f x y) :
    Encore x.shape U (p.book W hq U x t).run (p.book W hq U y t').run := by
  filter_upwards [base_growth e (W.scope _ hq) p.v] with i h
  refine ⟨UFrame.Reindex.id _, Eventually.of_forall fun _ => ?_,
    fun _ _ _ h => h⟩
  exact ⟨h.1, h.2.2, fun c _ => congrFun h.2.1 c⟩

end Pass

namespace Glade
variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)
variable (τ : Hall.Fold W.T r.Axis)
variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))

variable {x} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

lemma encore (t' : AlleyTerrain (W.scope a.d hq)) (e : Ramp.LE U.f x y) :
    Encore x.shape U (a.book W S r τ hq x b k t).run (a.book W S r τ hq y b k t').run := by
  filter_upwards [b.eventually_iff.mp (probe_growth e (W.scope _ hq) b k)] with i h
  refine ⟨UFrame.Reindex.id _, h.mono fun _ h => ?_, fun _ _ _ h => h⟩
  exact ⟨h.1, h.2.2, fun c _ => congrFun h.2.1 c⟩

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
