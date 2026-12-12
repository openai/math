module

public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalDefs
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Line
public import OAI.AlgebraicGeometry.ZilberPink.AG.ChartDeriv
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-!
# Étale coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X ι : Type} [Var X] [Finite ι]

/-- Smooth point. -/
def SmoothPt (x : X) : Prop := (model X).π.SmoothAt (supp x)

lemma smoothPt [Smooth (model X).π] (x : X) : SmoothPt x :=
  (model X).π.smoothAt _

structure EtaleCoord (z : X → ι → ℂ) (x : X) : Prop where
  smoothPt : SmoothPt x
  morphAt : MorphAt z x
  holIsoAt : HolIsoAt z x

end OAI.AlgebraicGeometry.ZilberPink.AG
