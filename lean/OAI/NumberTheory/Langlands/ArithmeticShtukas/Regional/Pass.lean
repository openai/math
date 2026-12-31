module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hosts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order

/-!
# Sponsoring a horizontal movement in regular rooms

Geographical inputs for year-placement arguments. The slots
making up the twin occupy part of the larger campaign palette.
A pass identifies a donor sponsoring activation. It is paid for
using a price that may vary with the donor and the compact domain of
colors. A primary sponsorship pays this amount at the low threshold;
a secondary sponsorship only pays it at the high threshold. Additional
geometric conditions for full weather are separated into `Red`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

/-- A pair of axes and distinguished hubs. -/
structure Sign where
  pair : Stereo.Twin
  left : pair.fx
  right : pair.fy

def Sign.tablet (s : Sign) (fc : Col → g.clock.Color) : Tablet g :=
  ⟨s.left,s.right,fc⟩

section
variable (g K I)

/-- Prices are set before the visits. -/
abbrev Price := Donor K → Domain g.clock → ℝ

structure Pass where
  v : LongVisit g K I
  d : g.d.Leg → ℝ
  D : Domain g.clock
  card : TariffCard
  hi : ℝ

end

namespace Pass

def Primary (p : Pass g K I) : Prop := p.hi = p.card.g

def fold (p : Pass g K I) (fc : Col → g.clock.Color) : Col → g.clock.Color :=
  g.clock.shift p.d ∘ fc

def hub (p : Pass g K I) (s : Sign) (fc : Col → g.clock.Color) : g.clock.Color :=
  p.fold fc s.left

structure Hot (p : Pass g K I) (Pr : Price g K) (U : UFrame I)
    (c : County g K I) (x : Ramp g.clock I) (s : Sign)
    (fc : Col → g.clock.Color) : Prop where
  shot : Shot U c x (s.tablet fc) p.v p.d
  range : ∀ a ∈ x.shape, g.d.Range g.clock p.v.d.P (p.fold fc a)
  pair : s.pair.Good
  subset : s.pair.face ⊆ x.shape
  strict : p.D.Strict p.v.d.p g.d.order
  mild : Mild p.D s.pair.face (p.fold fc)
  ordered : Ordered p.D p.card
  cost : Pr p.v.d p.D ≤ p.hi
  lo : (p.card.g : ℝ) ≤ p.hi

structure Red (p : Pass g K I) (U : UFrame I) (x : Ramp g.clock I) (s : Sign)
    (fc : Col → g.clock.Color) (X : s.pair.fx → ℚ) (Y : s.pair.fy → ℚ) : Prop where
  copies : ∃ e : s.pair.fx ≃ s.pair.fy, (∀ a, X a = Y (e a)) ∧
    ∀ᶠ i in U.f, ∀ a, x.colors i (a : s.pair.fx) = x.colors i (e a)
  left : Lush p.D s.pair.fx (p.fold fc) X
  right : Lush p.D s.pair.fy (p.fold fc) Y

end Pass

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
