module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Dipper
public import OAI.NumberTheory.Langlands.BlochKato.SR.Booked
public import OAI.NumberTheory.Langlands.BlochKato.SR.Quiet

/-!
# Hidden-register pressure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Screen
variable (T : Screen B S) (i : T.I)

abbrev pot := T.plain i (T.rig i)
abbrev Path := ∀ i, T.DeskState i (T.Y i)

end Screen

namespace Venue
variable (A : Venue T) (i : T.I)

/-- Hidden stake gauge over straightened meter. -/
abbrev budJ (o) := A.gauge o (A.seed i o)

/-- Stake total at specified radii. -/
abbrev nectar (o) := A.hum o (fun _ => A.seed i o)

/-- Hidden pressure: permanent degrees plus stakes, minus longitude. -/
def pressure (x) (r : ℕ → ℝ) :=
  (T.pot i).mix 1 1 x + (∑ o, A.nectar i o x r) - lon x

end Venue

/-- A near-maximizing path at a booked venue. -/
structure Root (A : Venue T) where
  booked : A.Booked
  y : T.Path
  mem i : y i ∈ (T.pot i).dom
  upper i x : x ∈ (T.pot i).dom →
    A.pressure i x radii ≤ A.pressure i (y i) radii + T.dust i

namespace Root
variable {A : Venue T} (r : Root A)

theorem good (r : Root A) : A.Good := r.booked.toGood

def seat (i) (a) : T.W i a := r.y i ⊗ₑ T.chart i a 1

def level (o i) := (T.pot i).side o (r.y i)

def base (o i) := r.level o i + A.nectar i o (r.y i) radii

end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
