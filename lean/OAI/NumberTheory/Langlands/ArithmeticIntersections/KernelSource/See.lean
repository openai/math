module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Eye

/-!
# Asymptotically perfect vision

As width tends to infinity, observation dimensions recover χ up to o(1).
-/

@[expose]
public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable (k : KernelSource R G) (F : Filter (Profile G))

/-- License for manipulating observations at all positive widths. -/
structure Vision : Prop where
  law {w : ℝ} (hw : 0 < w) : k.EyeLaws F w
  rank {w : ℝ} (hw : 0 < w) : R.rk (k.T w).obj = k.mult * w

structure Sees {X : R.C} (S : Sb X) : Prop where
  ambient : NeutralObj X
  tendsto : Tendsto (fun w ↦ R.rk (k.eye F w S).obj - k.mult * R.chi w S.obj) atTop (𝓝 0)

structure SeesVia {X : R.C} (S : Sb X) (U : ∀ w : ℝ, Sb ((k.T w).obj ⊗ₒ X)) : Prop where
  eventually : ∀ᶠ w in atTop, k.Obs F w S (U w)
  tendsto : Tendsto (fun w ↦ R.rk (U w).obj - k.mult * R.chi w S.obj) atTop (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
