module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Change of frequency and reading units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- To read a configuration on a tape with different units: multiply ages by `a`,
window depths by `d`, shift log-frequency by `log d - log a`. -/
structure Glass where
  a : ℝ
  d : ℝ
  age_pos : 0 < a
  depth_pos : 0 < d

namespace Glass

variable (g : Glass)

def shift := Real.log g.d - Real.log g.a

/-- Zoom glass: to construct a width w tape from one of width w/t, with t = exp c. -/
def zoom (c : ℝ) : Glass := ⟨Real.exp (-c), 1, Real.exp_pos _, one_pos⟩

/-- Reading an old tape to produce one in an arithmetic rescaled by c. -/
def scale (c : {x : ℝ // 0 < x}) : Glass := ⟨1, (c : ℝ)⁻¹, one_pos, inv_pos.mpr c.2⟩

open Multiplicative

def age : NNReal := ⟨g.a,g.age_pos.le⟩

def read {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (f : Profile G) : Profile G :=
  g.age • f.left (ofAdd g.shift, 1)

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
