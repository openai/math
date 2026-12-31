module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loop
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes

/-!
# Straightened meters and gauges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen
variable (T : Screen B S) (i : T.I)

abbrev DeskState (X : ALab finiteKit) := State (T.E i).X X.lab
abbrev Rig (X : ALab finiteKit) := (T.E i).remote.Refs X.lab
abbrev Vial (X : ALab finiteKit) := T.Label i → (X →+ T.tile i)
abbrev Ruler := T.DeskState i (T.tile i)

/-- The permanent rig degrees (before stakes). -/
abbrev plain {Y : Lab finiteKit} (q : (T.E i).remote.Refs Y) := T.held false i q

abbrev metKit (o) := centerKit n T.top o 1

/-- Meter calibration. -/
abbrev tempCell (o : Bool) (r : ℝ) : T.Ruler i :=
  T.chart i (T.metKit o) (ballQ r)

/-- Straighten meter (use heat) to work with joint concavity in
state and radius even wordwise. -/
def rule (o) (r : ℝ) := warm (T.tempCell i o 0) (-r)

def Primed : Prop := ∀ o, T.tempCell i o 0 ∈ ((T.E i).free _).dom

end Screen

namespace Screen.Vial
variable {i : T.I} {X : ALab finiteKit} (v : T.Vial i X)

def pour (l : T.Label i) : (X.prod (T.tile i)) →+ T.tile i :=
  combine (fun x => x.2 + v l x.1)
    (fun x y => by
      change x.2+y.2 + v l (x.1+y.1) = _
      rw [map_add, add_add_add_comm])

theorem onto (l) : Function.Surjective (v.pour l) :=
  fun z => ⟨(0,z), show z + v l 0 = z by rw [map_zero, add_zero]⟩

end Screen.Vial

namespace Venue
variable (A : Venue T)

def seed (i) (o : Bool) : T.Vial i (T.Y i) :=
  fun g => combine (A.stripe o i g) (A.stripe_add o i g)

def honey (i a) (o : Bool) : T.Vial i (T.reg i a) :=
  fun g => combine (A.seed i o g ∘ Prod.fst) (fun x y => map_add (A.seed i o g) x.1 y.1)

variable {i : T.I} {X : ALab finiteKit}

def dose (v : T.Vial i X) (l : T.Label i) : Tone (X.prod (T.tile i)).lab :=
  Tone.single (v.pour l) A.s.d

variable (o : Bool)

def probe (v : T.Vial i X) (x : T.DeskState i X) (z : T.Ruler i) :=
  A.axis o i (A.dose v) (x ⊗ₑ z) / A.s.d

theorem stakeJ_eq (x : T.W i a) (r) :
    A.stakeJ o i x r = A.probe o (A.honey i a o) x (T.tempCell i o r) := rfl

def gauge (v : T.Vial i X) (x : T.DeskState i X) (r) :=
  A.probe o v x (T.rule i o r)

def hum (v : ℕ → T.Vial i X) (x : T.DeskState i X) (r : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (A.s.K+1), stakeW A.s.C j * A.gauge o (v j) x (r j)

end Venue

def radii (j : ℕ) : ℝ := 5 * j

end OAI.NumberTheory.Langlands.BlochKato.SR
