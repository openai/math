module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SeedClosure
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramBounds
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonGrading
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Width
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Transversality

/-!
# ThermalInput symbols

A symbol relates a realization over the Laurent field
and Betti-side flags to the smooth pure samples at the accuracy
governed by the cusp depth. Weight-zero powered symbols are the
generators fed into specialization in availability.

Credits as elsewhere (in particular the Zilber–Pink manuscript's raw generators
and symbols, and the *Arithmetic estimates* release on measurement).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]

open scoped LaurentSeries

variable (S : Scale)

abbrev breeze := sExp (S.k ^ S.γ)
abbrev Soft := Poly S.breeze
abbrev dust := Subpower S.k

abbrev starboard := sExp (S.C * S.k)
abbrev Error := Cost S.starboard (-1/4)

variable {S}

/-- Sector and turn determined by phase. -/
abbrev Phase.turn {β} (x : S.Phase β) : ★ℤ :=
  ☆(⌊(⬡(x.τ)).re⌋)
abbrev Phase.sector {β} (x : S.Phase β) : ★ℂ :=
  ☆(⬡(x.τ) - (⬡(x.turn) : ℂ))

variable (S)
variable {i : Type} [Fintype i] [DecidableEq i]

def Admissible (D : S.Pick → GL i (★ℝ)) : Prop :=
  ∃ d : ℕ, ∀ p, Both (Cost S.k d) (D p)

variable [AutWorld M]

abbrev Pool (p : S.Pick) := SmallDisc S.Soft (S.twist p)

variable [TwoAdic M]

structure Solid (X : ComparisonFamily S.diagram i) (D : S.Pick → GL i (★ℝ)) : Prop where
  admissible : S.Admissible D
  sound : X.Sound S.Soft (Poly S.k) Limited

structure HorizontalData (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i)
    (D : S.Pick → GL i (★ℝ)) : Prop extends S.Solid X D where
  good : F.Good
  horizontal : F.Griff (cov dsLaurent 0)
  reel (p : S.Pick) (l : S.Pool p) : l.d.DescendsToFractionField F

/-- Active sample flag. -/
def focusHead (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i)
    (v : S.Visitor) (l : S.Pool v.p) (h : InSmallDisc S.Soft v.phase.s) : ModuleFlag (★ℂ) i :=
  push (X.spin v.p v.phase.sector).val (push (X.P v.p).val (l.view F h))

variable [FrameIx i]

abbrev sailFlag (x : Sm (ixOf i)) := asFlt ℂ i ✧x.F
abbrev sailMove (x : Sm (ixOf i)) := asGL ℚ_[2] i ✧x.m
abbrev sailPair (x : Sm (ixOf i)) := asGL ℂ i ✧x.B.isUnit.unit

abbrev pairHeight {n} (x : Sm n) : ★ℕ := ☆x.B.L

abbrev carriesFrame (x : Sm (ixOf i)) (g : iGL ℂ i) : Prop :=
  ☆(∃ q, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F q g.val)

structure PolarizedFrame (x : Sm (ixOf i)) (w : ★ℤ) (D : GL i (★ℝ)) : Prop where
  anti : ☆(x.B.Antipodal w x.F)
  polar : Both Limited (sailPair (i := i) x)
  frame : ∃ g : iGL ℂ i, carriesFrame x g ∧ GaugeClose S.dust (cxGL D) (asGL ℂ i g)

structure Symbol (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i)
    (D : S.Pick → GL i (★ℝ)) (w : ★ℤ) (x : S.PhaseSection (ixOf i)) : Prop
    extends S.HorizontalData X F D where
  painted (p) : X.GradingCompatibility p F.sp
  bound : ∃ b : ℕ, ∀ v, pairHeight (x v) ≤ b
  gloss (v) : S.PolarizedFrame (x v) w (D v.p)
  move (v) : X.move v.p v.phase.turn = sailMove (x v)
  blur (v) (l : S.Pool v.p) (h : InSmallDisc S.Soft v.phase.s) :
    NearFlags S.Error (S.focusHead X F v l h) (sailFlag (x v))

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
