module

public import OAI.NumberTheory.Langlands.BlochKato.Script
public import OAI.NumberTheory.Langlands.BlochKato.Shape

/-!
# Active tilts

Choices of thermal tilt at one prime, including which corners are active.
Inactive portions needn't even carry tilt-admissible ordinary beam profiles.
Across primes these sum up along a finite fan to give a transverse energy test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN _root_.MeasureTheory

/-- Thermal tilt data at one prime (range: the active region). -/
structure Bend (G : Type) (M : Mesh) (p : Nat.Primes) (A : Lab finiteKit) where
  active : Set (PhasePair G p)
  target : M.Index → PhasePair G p → Tone A
  twice : PhasePair G p → ℝ

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit}

/-- Beam tone as seen by the corner. -/
def Script.beam (s : Script B.D A) (z : PhasePair G p) : Beam → Tone A
  | .h => s.axis false p z.1
  | .v => s.axis true p z.2
  | .leg n => s.rel (phaseLeg (B.phi p) n z)

/-- Contact multiplier on a ray. -/
def Surface.contact (B : Surface G) (z : PhasePair G p) : Beam → ℝ → ℝ
  | .h, _ => 1
  | .v, r => r
  | .leg n, r => min 1 (r * Age.u (phaseLeg (B.phi p) n z))

def Surface.factors (B : Surface G) (M : Mesh) (z : PhasePair G p) : Tilt.Factors M :=
  fun b j => B.contact z b j.val

namespace Bend

variable {M : Mesh}

def bill (t : Bend G M p A) : ℝ :=
  ∫ z in t.active, t.twice z ∂legMeasure G p

/-- Eligibility against a given ordinary script and rate.
There are no tilt conditions outside `active`. -/
structure Valid (t : Bend G M p A) (rate : Lab finiteKit → ℝ)
    (s : Script B.D A) : Prop where
  active : MeasurableSet t.active
  meas (j) : Measurable (t.target j)
  bounded : ∃ C, ∀ j z a b, |t.target j z a b| ≤ C
  meas_twice : Measurable t.twice
  bounded_twice : ∃ C, ∀ z, |t.twice z| ≤ C
  can (z) : z ∈ t.active →
    CanTilt rate (s.beam z) (B.factors M z) (fun j => t.target j z) (t.twice z)

instance : Zero (Bend G M p A) := ⟨⟨∅,0,0⟩⟩

lemma Valid.zero (rate) (s : Script B.D A) : (0 : Bend G M p A).Valid rate s where
  active := MeasurableSet.empty
  meas _ := measurable_const
  bounded := ⟨0, fun _ _ _ _ => (abs_zero).le⟩
  meas_twice := measurable_const
  bounded_twice := ⟨0, fun _ => (abs_zero).le⟩
  can _ h := h.elim

end Bend
end OAI.NumberTheory.Langlands.BlochKato
