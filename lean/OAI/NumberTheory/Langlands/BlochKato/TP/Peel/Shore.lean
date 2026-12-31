module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Drift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Postage

/-!
# AV Peel: two-axis fees

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
/-- One site for finite peeling: two axes, rectangular gauge and coefficients. -/
structure Shore where
  D : Cadre K
  dye : D.Pigment
  m : ℕ
  [nz : NeZero m]
  x : ℕ
  y : ℕ
  d : ℕ →₀ Pole K

attribute [instance] Shore.nz

namespace Shore

variable (s : Shore K)

abbrev u := Coef.pair s.m
abbrev A := s.D.M s.u
abbrev X := s.D.X s.u
abbrev film : Film K s.D.E s.A (ℕ →₀ Pole K) := (s.D.rect s.u).film s.x s.y
abbrev low := s.dye.low s.m

abbrev width := boxWidth (K := K) s.D.b
abbrev High := BoxHigh (K := K) s.D.b
abbrev vol := boxVol (K := K) s.D.b

structure Warm : Prop where
  ne : s.x ≠ s.y
  high : s.High s.d

/-- Relative to the origin d, charge at the real place of each axis. -/
def atFee (f g : ℝ) : ℕ →₀ Pole K :=
  s.d + Finsupp.single s.x (ink K f) + Finsupp.single s.y (ink K g)

/-- Box t has given fees; otherwise differs from d only on x, y. -/
def Placed (f g : ℝ) (t : ℕ →₀ Pole K) : Prop :=
  ∃ a b, Stamp a f ∧ Stamp b g ∧
    t = s.d + Finsupp.single s.x a + Finsupp.single s.y b

/-- Sections stabilized by widening away from the real place. -/
def W (f g : ℝ) := s.film.wAway sky (s.atFee f g)

/-- Likewise seam kernel. -/
def Z (f g : ℝ) (F : Profile K) := s.film.zAway sky F (s.atFee f g)

/-- Agreement through absolute depth h jointly with F. Charging f means
the x-read has length h+f. -/
def J (f h : ℝ) (F : Profile K) := s.Z f 0 F ⊔ s.W (-h) 0

/-- Low in some (nonnegative-width) box with fees f, 0. -/
def Cheap (f r : ℝ) (v : s.A) : Prop :=
  ∃ t, s.Placed f 0 t ∧ s.High t ∧ v ∈ s.low t r

end Shore

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
