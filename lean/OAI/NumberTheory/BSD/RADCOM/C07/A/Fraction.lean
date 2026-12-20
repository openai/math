module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Syntax
public import Mathlib.Probability.ProductMeasure

/-!
# Event fractions

Independent coordinates, conditional on log-frequency and age.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

open MeasureTheory Set

def intervalLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure intervalLaw :=
  ⟨by simp [intervalLaw]⟩

def noise : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ => intervalLaw)

instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

def Event.region (e : Event) (h : ℕ → ℝ) (x : ℝ × ℝ) : Set (ℕ → ℝ) :=
  {u | e.Holds x (fun i => u i * h i)}

def Event.share (e : Event) (h : ℕ → ℝ) (x : ℝ × ℝ) : ℝ :=
  noise.real (e.region h x)

/-- Expected length fraction. Usually take `h` to be `sh.cap p`. -/
def Event.frac (e : Event) (h : ℕ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  e.share (fun i => h i x.1) x

end OAI.NumberTheory.BSD.RADCOM.Cones
