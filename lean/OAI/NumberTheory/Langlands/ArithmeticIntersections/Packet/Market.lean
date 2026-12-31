module

public import OAI.NumberTheory.Langlands.Profile.Zoom
public import Mathlib.Analysis.Convex.Function

/-!
# Scalar triangle ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Laws of triangle ranks, as a function of profile and residual widths.
Negative widths treated as zero. -/
structure Market (N : Profile G → ℝ → ℝ → ℝ) : Prop where
  nonneg (f : Profile G) (d e : ℝ) : 0 ≤ N f d e
  upper (f : Profile G) (d e : ℝ) : N f d e ≤ max d 0 * max e 0
  zero (d e : ℝ) : N 0 d e = 0
  mono {f g : Profile G} (h : f ≤ g) (d e : ℝ) : N f d e ≤ N g d e
  mono_left (f : Profile G) {d d' : ℝ} (h : d ≤ d') (e : ℝ) : N f d e ≤ N f d' e
  mono_right (f : Profile G) {e e' : ℝ} (h : e ≤ e') (d : ℝ) : N f d e ≤ N f d e'
  lip_left (f : Profile G) {d d' : ℝ} (h : d ≤ d') (e : ℝ) :
    N f d' e - N f d e ≤ (d' - d) * max e 0
  lip_right (f : Profile G) {e e' : ℝ} (h : e ≤ e') (d : ℝ) :
    N f d e' - N f d e ≤ (e' - e) * max d 0
  dual (f : Profile G) (d e : ℝ) : N f.dual d e = N f e d
  zoom (f : Profile G) (z : TimeGroup G) (d e : ℝ) :
    N (f.zoom z) d (e / scale z) = N f d e / scale z
  right (f : Profile G) (z : TimeGroup G) (d e : ℝ) :
    N (f.right z⁻¹) (d / scale z) e = N f d e / scale z
  smul (f : Profile G) (c : ℝ≥0) (d e : ℝ) :
    N (c • f) (c * d) (c * e) = (c:ℝ) ^ 2 * N f d e
  lower {f : Profile G} (hf : f.Jordan) (d e : ℝ) :
    max d 0 * max e 0 - max (d - f.moment) 0 * max (e - f.mass) 0 ≤ N f d e
  congr {f g : Profile G} (hf : f.Jordan) (hg : g.Jordan) (h : dist f g = 0) (d e : ℝ) :
    N f d e = N g d e
  concave_left {f : Profile G} (hf : f.Jordan) (e : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun d => N f d e)
  concave_right {f : Profile G} (hf : f.Jordan) (d : ℝ) :
    ConcaveOn ℝ (Ici 0) (N f d)
  growth {f : Profile G} (hf : f.Jordan) (ε : ℝ) (hε : 0 < ε) :
    ∃ C, ∀ d e : ℝ, 0 ≤ d → 0 ≤ e → C ≤ d + e →
      |N f d e - min (d*e) (d*f.mass + e*f.moment)| ≤ ε * (d+e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
