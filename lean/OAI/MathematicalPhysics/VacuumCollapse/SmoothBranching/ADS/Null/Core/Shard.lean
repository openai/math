module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Profile

/-!
# Shards of core profiles

A decomposition of a profile into pieces tagged by lines and points.
The tags describe localization: the piece comes from restricting
the Fourier transform of a field negligible outside this tube/box.
Line pieces should in addition be spectrally concentrated in wave caps.

`Spread`: conditions on the distribution of mass among the tags.
`Issued`: profile has such a decomposition with bounded energy
for every subsum, and optionally spread.
The spread assumption is for profiles coming from inputs which
meet dispersion and crossing conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM Years Action MeasureTheory
open scoped Real Matrix

/-- A line with velocity `v` (chart coordinates), or a point at time
`t` on the line. -/
structure Tag where
  q : V 3
  v : V 3
  t : ℝ
  line : Bool

def Tag.atTime (a : Tag) (s : ℝ) : V 3 := a.q + s • a.v

def Tag.sound (a : Tag) : Prop := rad a.v ≤ 1 / 2

def Tag.gap (a : Tag) (x : V 4) : ℝ :=
  dist (a.atTime (x 0)) (space x) + (if a.line then 0 else |x 0 - a.t|)

def Line (a : Hy Tag) : Prop := Ev (a.line = true)

/-- Coordinates relative to the cell center and radius. -/
def Cell.offset [Period] (C : Cell) (y : V 4) : V 4 :=
  C.R⁻¹ • (intoCube y - C.chart.focus C.c)

structure Shards where
  ι : Type
  inh : Inhabited ι
  ids : Finset ι
  tag : ι → Tag
  mass : ι → ℝ
  clip : ι → Clip

def Shards.massOn (S : Shards) (s : Finset S.ι) : ℝ := ∑ i ∈ s, S.mass i

def Shards.batch (S : Shards) (s : Finset S.ι) : Clip := ∑ i ∈ s, S.clip i

abbrev Shards.Idx (S : Hy Shards) := [UIdx] → S.ι
abbrev Shards.Portion (S : Hy Shards) := [UIdx] → Finset S.ι

variable [Request] [Design] [Scene]

structure Follows (a : Hy Tag) (x : Hy (V 4)) : Prop where
  near : ‖x‖ ≲ 1 → a.gap x ≺ pitch
  limited : Line a → ‖x‖ ≲ 1
  time : Line a → ∃ t : ℝ, t < 0.0001 ∧ Ev (|x 0| ≤ t)

structure Usable (f : Hy Film) : Prop where
  per : Ev (TPer f)
  meas : Ev (Measurable f)
  poly (y : Hy (V 4)) : ‖f y‖ ≲[coarse] 1

/-- A small piece with the localization specified by its tag. -/
structure Pin (C : Hy Cell) (p : Hy ℝ) (a : Hy Tag) (x : Hy Clip) : Prop where
  sound : Ev a.sound
  fare_bound : fare C.R p x ≲[faint] 1
  loc : ∃ f : Hy Film, Usable f ∧ Ev (tape p f = x) ∧
    ∀ y : Hy (V 4), ¬ ‖f y‖ ≺[coarse] 1 → Follows a (C.offset y)
  cap : Line a → Cap p x a.v

structure Painted (C : Hy Cell) (p : Hy ℝ) (x : Hy Clip) (S : Hy Shards) : Prop where
  card : ↑S.ids.card ≲[coarse] 1
  total : Ev (x = S.batch S.ids)
  nonneg : Ev (∀ i ∈ S.ids, 0 ≤ S.mass i)
  mass : S.massOn S.ids ≲[faint] 1
  price (s : Shards.Portion S) (hs : Ev (s ⊆ S.ids)) :
    fare C.R p (S.batch s) ≲[faint] √(S.massOn s)
  pin (i : Shards.Idx S) (hi : Ev (i ∈ S.ids)) : Pin C p (S.tag i) (S.clip i)

section
variable [Moment] [Period]

/-- Near a test line (or a point piece). -/
def Crowds (δ : ℝ) (test a : Tag) : Prop :=
  a.line = true →
    ∃ t : ℝ, |t| ≤ 0.00011 ∧ dist (test.atTime t) (a.atTime t) ≤ N ^ (-2 * δ)

/-- Wider viewport. -/
def OnPath (C : Cell) (q : ℝ → S3) (y : ESU) : Prop :=
  dist y C.c ≤ 0.0003 * C.R ∧
    dist y.2 (q y.1) ≤ (3 / 4) * C.R * N ^ (-cross₂)

def Tracks (C : Cell) (q : ℝ → S3) (a : Tag) : Prop :=
  a.line = true →
    ∃ y : ESU, OnPath C q y ∧ a.gap (C.offset (C.chart.focus y)) ≤ pitch

end

structure Spread (C : Hy Cell) (S : Hy Shards) : Prop where
  line (δ : ℝ) (hδ : δ = cross₁ ∨ δ = cross₂) (test : Hy Tag) (ht : Ev test.sound)
    (s : Shards.Portion S) (hs : Ev (s ⊆ S.ids ∧ ∀ i ∈ s, Crowds δ test (S.tag i))) :
    S.massOn s ≲[faint] N ^ (-δ / 10^9)
  path (q : Hy (ℝ → S3)) (hq : Admits C q)
    (s : Shards.Portion S) (hs : Ev (s ⊆ S.ids ∧ ∀ i ∈ s, Tracks C q (S.tag i))) :
    S.massOn s ≲[faint] N ^ (-cross₂ / 10^9)

def Issued (C : Hy Cell) (p : Hy ℝ) (x : Hy Clip) (gain : Prop) : Prop :=
  ∃ S : Hy Shards, Painted C p x S ∧ (gain → Spread C S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
