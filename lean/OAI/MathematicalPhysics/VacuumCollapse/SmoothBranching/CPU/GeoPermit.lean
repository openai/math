module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkStyle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt

/-!
# Pin licenses for packets

See Cj1–3 and Ck6. Licenses attach to arbitrary spacetime beams.
They witness access via a kicked trajectory (`Travels` with the
actual global geometry) through a pin, with control of the accuracy
as well as an accounting of the voltage there. In particular
they are defined without picking the boundaries of a calendar
window. One can change the window in force while transporting licenses.

As a variant of the manuscript qualification of pins, we have
a badge at each link copy certifying that we can pin there
(pertains to defocus in Vd), and require an additional link
encounter before and one after the pin to clear edge effects.

The final definition `imprint` is an **internal** test relative
to the actual markers and badges, with enough slack on thresholds to
both guarantee licenses and rule out some expensive packets if the
test fails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Code Param Set

local notation "ly" => Budget.level YY

class Badges where
  /-- Pin eligibility at copies. -/
  eligible : Hy (Link → ℤ → Prop)
  /-- Reference horizon beam as a function of spacetime point. -/
  red : Hy (V 4 → Beam)

/-- Close (position and projective covector) to horizon. -/
def Horizon [Badges] (b : Hy Beam) : Prop :=
  Ev (b.k ≠ 0) ∧ b.gap (Badges.red b.x) ≺[ly] 1

/-- Close to a model beam, nonzero. -/
def OnBeam [Scale] (a : Hy ℝ) (b model : Hy Beam) : Prop :=
  Ev (b.k ≠ 0) ∧ b.gap model ≲[sub] hh ^ a

section
variable [Scale] [Clock] [Drum]

/-- Microlocal connection, accuracy `a`. -/
def RayRel (a : Hy ℝ) (b b' : Hy Beam) : Prop :=
  ∃ (s t : Hy ℝ) (f : Hy Track),
    Travels g₀ s t f ∧ FastBeat g₀ a s t f ∧
    OnBeam a b (f.beam g₀ s) ∧ OnBeam a b' (f.beam g₀ t)

/-- Admits a very large frequency drop in the future.
Requires accurate kicks when at high frequency. -/
def Seen (b : Hy Beam) : Prop :=
  ∃ (s t : Hy ℝ) (f : Hy Track),
    Travels g₀ s t f ∧ OnBeam 0.15 b (f.beam g₀ s) ∧
    hh ^ (-0.998 : ℝ) ≲[sub] f.freq s ∧ f.freq t ≲[sub] hh ^ (-0.01 : ℝ) ∧
    ∀ u v : Hy ℝ, Ev (u ∈ Icc s t) → Ev (v ∈ Icc s t) → v - u ≲[ly] 1 →
      hh ^ (-0.50 : ℝ) ≲[sub] f.freq u →
      f.err g₀ u v ≲[sub] hh ^ (0.2 : ℝ)

end

/-- Link copy. -/
structure Spark where
  link : Link
  echo : ℤ
  deriving Inhabited

namespace Spark

variable [UIdx] [Ribbons] [Built] [Badges] [Clock] [Drum]

def face (p : Spark) := Ribbons.cut (.link p.link .stable) p.echo
def time (p : Spark) := p.face.center 0

def voltsHere (p : Spark) := layout.after volts p.link.src
def Valid (p : Spark) := p.link ∈ circuit.links
def Eligible (p : Spark) := Badges.eligible p.link p.echo

def gap (p : Spark) (f : Track) := (f.beam g₀ p.time).gap p.face.stamp
def read (p : Spark) (f : Track) := p.face.phase (f.x p.time)

end Spark

variable [Ribbons] [Built] [Badges] [Clock] [Drum]

def Hits (f : Hy Track) (p : Hy Spark) : Prop :=
  Ev p.Valid ∧ p.gap f ≺[ly] 1

section
variable [Scale]

/-- Pinned traversal past voltage `v`, accuracy `a`. -/
def Fired (a v s t : Hy ℝ) (f : Hy Track) : Prop :=
  Travels g₀ s t f ∧ FastBeat g₀ a s t f ∧
  ∃ l p r : Hy Spark,
    Huge YY (l.time - s) ∧ Huge YY (p.time - l.time) ∧
    Huge YY (r.time - p.time) ∧ Huge YY (t - r.time) ∧
    Hits f l ∧ Hits f p ∧ Hits f r ∧
    Ev (p.Eligible ∧ p.voltsHere = v) ∧ p.read f ≲[sub] hh ^ (0.70 * σpin)

/-- Forward license. -/
def Fire (a v : Hy ℝ) (b : Hy Beam) : Prop :=
  ∃ (s t : Hy ℝ) (f : Hy Track), Fired a v s t f ∧ OnBeam a b (f.beam g₀ t)

/-- Backward license. -/
def Catch (a v : Hy ℝ) (b : Hy Beam) : Prop :=
  ∃ (s t : Hy ℝ) (f : Hy Track), Fired a v s t f ∧ OnBeam a b (f.beam g₀ s)

end

/-- Test assigning high packets potentially accessing pins. -/
def imprint : Hy (Beam → Beam → Prop) := fun b b' =>
  let h := hc b.time
  let η := h ^ (0.31 : ℝ)
  let w := Real.sqrt (Real.log h⁻¹)
  b.k ≠ 0 ∧ b'.k ≠ 0 ∧ h ^ (-1 + 20 / Λ) ≤ b'.freq ∧
  ∃ (s t : ℝ) (f : Track), s ≤ t ∧ (∀ u ∈ Icc s t, f.Ok u) ∧
    (∀ u ∈ Icc s t, ∀ v ∈ Icc s t, |v - u| ≤ 1 → f.err g₀ u v ≤ η) ∧
    b.gap (f.beam g₀ s) ≤ η ∧ b'.gap (f.beam g₀ t) ≤ η ∧
    let hit := fun p : Spark => p.Valid ∧ p.gap f ≤ h ^ (0.5 * σpin * ι)
    ∃ l p r : Spark, w ≤ l.time - s ∧ w ≤ p.time - l.time ∧
      w ≤ r.time - p.time ∧ w ≤ t - r.time ∧
      hit l ∧ hit p ∧ hit r ∧ p.Eligible ∧ |p.read f| ≤ h ^ (0.90 * σpin)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
