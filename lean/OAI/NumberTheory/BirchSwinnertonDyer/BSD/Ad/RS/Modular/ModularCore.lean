module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Exists

/-! # Modular arena core

We fix the level-six modular group `group` and arena
`arena` upstairs on the upper half-plane.
The reference measure is Mathlib's `volume : Measure ℍ`, hyperbolic area.
-/
public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular

open scoped UpperHalfPlane MatrixGroups
open MeasureTheory

def arena : Arena ℍ group := exists_arena.choose
def frame : arena.Cusp → SL(2, ℤ) := exists_arena.choose_spec.choose
lemma law : Law arena frame := exists_arena.choose_spec.choose_spec

@[expose] def d2measure {M : Type*} [MetricSpace M] (f g : ℍ → M) : Measure ℍ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (dist (f z) (g z) ^ 2))

/-- Integral of squared distance, with the same total convention as
`arena.energy`. -/
@[expose] def d2sq {M : Type*} [MetricSpace M] (f g : ℍ → M) : ℝ :=
  (arena.total (d2measure f g)).toReal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular
