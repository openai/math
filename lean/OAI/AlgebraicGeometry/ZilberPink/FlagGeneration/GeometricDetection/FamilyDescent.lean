module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.RationalExpansion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Restriction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFlatness

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Families of frames with coefficients over a subfield
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

section
variable {n : FI} (Y : HodgeEstimate n.α)

abbrev frameDerivative (y : Y.hall.Mark) (j : Y.ι) :=
  value y (diff j (sheet Y.g))

abbrev connectionEntry (y : Y.hall.Mark) (i : Y.ι) :=
  value y (form Y.V i)

abbrev connectionDerivative (y : Y.hall.Mark) (i j : Y.ι) :=
  value y (diff j (form Y.V i))

structure FrameDepth (d : ℕ) : Prop where
  g (r c) : sheet Y.g r c ∈ level Y.B d
  ω (i r c) : form Y.V i r c ∈ level Y.B d

end

variable [M : World] {n : Ix} (Y : EstimateFamily n)

abbrev frameGradient (i : Ax Y) (y : Y.Mark) := asMat ℂ n.E n.E ✧(frameDerivative Y y i)
abbrev formAt (i : Ax Y) (y : Y.Mark) := asMat ℂ n.E n.E ✧(connectionEntry Y y i)
abbrev formGradient (i j : Ax Y) (y : Y.Mark) := asMat ℂ n.E n.E ✧(connectionDerivative Y y i j)

abbrev Labels [Arith M] (e : n.E → ℤ) :=
  (fun r => (e r : ★ℤ)) = asVec ℤ n.E ✧Y.e

abbrev RegularCenter (y : Y.Mark) := ☆(IsUnit (Y.frame y))

variable [Arith M] [AutWorld M] [Finite n.E] [Finite (Ax Y)]

structure CompatibleFrame (S : Scale) (y : Y.Mark) extends CenterCoordinates S Y y where
  fresh : RegularCenter Y y
  e : n.E → ℤ
  labels : Labels Y e
  g : Sq n.E S.K
  ω : Ax Y → Sq n.E S.K
  g_home : g.map S.K.subtype = Y.frame y
  ω_home (i) : (ω i).map S.K.subtype = formAt Y i y
  g_color : toCenterCoordinates.arcCoordinates.MatrixExpansion Y.frame (frameGradient Y)
  ω_color (i) : toCenterCoordinates.arcCoordinates.MatrixExpansion (formAt Y i) (formGradient Y i)
  legal (z : Y.Mark) : RegularCenter Y z → FlatFrame e (Y.frame z) (frameGradient Y · z) (formAt Y · z)
    (fun i j => formGradient Y i j z)

variable {Y} {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)

def CompatibleFrame.restrictedCoordinates := r.arcCoordinates.cut (RegularCenter Y) r.fresh

def CompatibleFrame.frameFamily : FrameFamily r.restrictedCoordinates n.E where
  e := r.e
  g z := Y.frame z.val
  dg i z := frameGradient Y i z.val
  ω i z := formAt Y i z.val
  dω i j z := formGradient Y i j z.val
  g₀ := r.g
  ω₀ := r.ω
  g_color := r.g_color.cut
  ω_color i := (r.ω_color i).cut
  legal z := r.legal _ z.prop
  g_home := r.g_home
  ω_home := r.ω_home
