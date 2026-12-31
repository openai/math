module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-!
# Year specialization on which to build the JD kernel

A ticket records license at the KH layer. It stays low:
e.g., doesn't include the slot apertures, docket or awake evidence.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace


open LatticeModifications Supply PIT Emission Cuisine Tide Stereo
open Podium Galley DG _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

/-- Recipe type at a room. Definitionally also on any other layout. -/
abbrev Jacquard (a : Room K r) (M : Type) := Recipe a.U (a.raw.lamp a.recd) M

abbrev station (a : Room K r) (F : Face) := a.recd.station a.U F

structure Ticket (e : Link a o) {t : Twin} (σ : Strait t)
    (left : Jacquard a M) (right : Jacquard o M) : Prop where
  readyLeft : ∃ s, Tide.Ready (x := a.raw) a.U a.btn s t a.recd
  readyRight : ∃ s, Tide.Ready (x := o.raw) o.U o.btn s t o.recd
  sound : σ.Sound
  liveLeft : Live (station a t.face) left σ.Wide
  liveRight : Live (station o t.face) right σ.Wide
  leftX : left.Bountiful (station a t.face) (a.raw.viewer a.recd)
    σ.Wide (station a t.fx)
  leftY : left.Bountiful (station a t.face) (a.raw.viewer a.recd)
    σ.Wide (station a t.fy)
  rightX : right.Bountiful (station o t.face) (o.raw.viewer o.recd)
    σ.Wide (station o t.fx)
  rightY : right.Bountiful (station o t.face) (o.raw.viewer o.recd)
    σ.Wide (station o t.fy)
  cross (h : (e.k.calendar.harbor t.face a.recd o.recd).Plugged) :
    Cross h σ.Wide left right

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
