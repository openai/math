module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market

/-!
# Rank tail scalars
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable (N : Profile G → ℝ → ℝ → ℝ)

/-- Region of positive codimension. -/
def Wide (f : Profile G) (d e : ℝ) : Prop :=
  0 < d ∧ 0 < e ∧ N f d e < d * e

/-- Excess over the elementary bound in the large-width regime. -/
def excess (f : Profile G) (d e : ℝ) : ℝ :=
  N f d e - d * f.mass - f.moment * (e - f.mass)

def intercept (f : Profile G) : ℝ≥0∞ :=
  ⨆ (d : ℝ) (_ : f.moment < d) (e : ℝ) (_ : f.mass < e),
    ENNReal.ofReal (excess N f d e)

/-- The two statements of decreasing differences and width independence. -/
structure Tail : Prop where
  decreasing {f : Profile G} (hf : f.Jordan) {d d' e e' : ℝ}
    (hw : Wide N f d e) (hd : d ≤ d') (he : e ≤ e') :
    N f d' e' - N f d e' ≤ N f d' e - N f d e
  limit {f : Profile G} (hf : f.Jordan) {b d : ℝ} (hb : f.moment < b) (hd : b < d) :
    Tendsto (fun e => excess N f d e - excess N f b e) atTop (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
