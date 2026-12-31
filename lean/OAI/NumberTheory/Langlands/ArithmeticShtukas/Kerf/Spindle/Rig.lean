module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Clutch
public import OAI.NumberTheory.Langlands.Reservoir.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Squeeze

/-!
## Width witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

abbrev barge : d.R.Boat where
  grades i := d.x.gear i (d.m i)

abbrev peg : d.seedsX.Obj := (⟨_,d.grownX⟩,0)

abbrev apron (w : Win) : d.seedsX.Rep (d.X w).Obj :=
  Stand.gen (d.perch w).ex d.U d.F d.m

abbrev castX (h w : Win) : d.apron w ⟶ (d.apron h).post (d.widenX h w).h :=
  Widen.pin _ _

abbrev castY (h w : Win) : d.pole w ⟶ (d.pole h).post (d.widenY h w).h :=
  Widen.pin _ _

abbrev trim (h w : Win) (a : d.wr) : d.sk w a ⟶ (d.widenY h w).h.obj (d.sk h a) :=
  (d.castY h w).app (d.loaded a)

abbrev trimX (h w : Win) : d.seedX w ⟶ d.shortX h w :=
  (d.castX h w).app d.peg

abbrev rel (h w : Win) := (h : ℝ) / w

structure Rig (h w : Win) : Prop where
  le : h ≤ w
  x : Nonempty d.hedgeX.Oar
  y : Nonempty d.hedgeY.Oar
  xr : Rivet (d.apron w)
  yr : Rivet (d.pole w)
  xp : Pier (b := d.barge) (C := (d.X w).triCat) (d.apron w)
    w h d.peg (d.trimX h w)
  yp (a) : Pier (b := d.barge) (C := (d.Y w).triCat) (d.pole w)
    w h (d.loaded a) (d.trim h w a)
  steady : Breakwater (b := d.barge) (C := (d.X w).triCat) (d.apron w) w
  shows : (d.widenY h w).Shows (d.price h) (d.price w) (rel h w)

variable (l : d.Stock) (h w : Win)

abbrev shadow : Row M (d.Y w).Obj := (l h).row.map (d.widenY h w).h

abbrev splice : (l w).row.src ⟶ (d.shadow l h w).src :=
  (l w).rent.hom ≫ d.trim h w d.box ≫ (d.widenY h w).h.map (l h).rent.inv

def Lights : Prop :=
  ∃ s : Scanner (d.Y w), s.Good ∧
    Lit s d.Ω (rel h w) (l w).row (d.shadow l h w) (d.splice l h w)

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
