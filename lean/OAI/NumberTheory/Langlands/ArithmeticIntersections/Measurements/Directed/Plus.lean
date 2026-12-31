module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Quantitative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary

/-!
# Pricing kernel-plus theorem: quantitative curvature.

Enrichment of the pricing kernel, at the pre-specialization stage:
general rational gate curvature and quantitative star rigidity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open scoped Ac

open ProbabilityTheory Curvature Pricing
open scoped NNReal RealInnerProductSpace
open Pricing.Prism

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- The powered rational gate has centered Gaussian singular law of variance v. -/
def Deck.Motion (b : Deck I C H) (t : Timer I) {ι : Type} {s : Shape}
    (e : s.pos ≃ ι) (d : ι → Letter) (f : RatGate (fun j => (d j).sym))
    (x : ι → H) (v : ℝ≥0) : Prop :=
  let A := shelf t s (d ∘ e) (x ∘ e)
  b.call A A (fun i => showOn t e d x C i (powers f)) = callPayoff (gaussianReal 0 v)

def Deck.StarMotion (b : Deck I C H) (t : Timer I) (x y : H) (v : ℝ≥0) : Prop :=
  b.call (t.starRack x y) (t.starRack x y)
      (fun i => (t.starBit i).mat C (t.starBit i) (t.starMatrix i)) =
        callPayoff (gaussianReal 0 v)

/-- Curvature at issuance. -/
structure Quantitative (t : Timer I) (g : Gap H)
    (b : Deck I C H) (p : Price C H) : Prop where
  curve {ι : Type} [Finite ι] [Nonempty ι] {s : Shape} (e : s.pos ≃ ι) (d : ι → Letter)
      {f : RatGate (fun j => (d j).sym)} (hf : involution f) {x : ι → H} {v}
      (motion : b.Motion t e d f x v) :
    Curved p.score.ordinary f (fun h j => (x j,h)) v
  rigidity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Set E} {put : E → H} (cone : Eucone g.d S put)
      {x y} (hx : x ∈ S) (hy : y ∈ S) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
      {θ} (h : θ ∈ Set.Icc 0 Real.pi) (ip : ⟪x,y⟫ = Real.cos θ)
      {v} (motion : b.StarMotion t (put x) (put y) v) :
    (v : ℝ) ≤ 2 * Real.log 2 * (1 - (Real.pi - θ - Real.sin θ) / (4 * Real.pi))

class KernelPlusAPI : Prop where
  issue {I H : Type} [Zero H] (t : Timer I) (g : Gap H) :
    ∃ R : Ledger I H, R.Certified t ∧
      ∀ {C : Ac.{0}} [Tensor C] [QLinear C] {k : Kit C} {b : Deck I C H},
        b.Law t k → b.WireLaw t k g.d → HasDuels t k b.obs →
        ∃ p, Issued R t g k b p ∧ Quantitative t g b p

theorem KernelPlusAPI.basic (plus : KernelPlusAPI) : KernelAPI where
  issue t g := by
    obtain ⟨R,c,r⟩ := plus.issue t g
    refine ⟨R,c,?_⟩
    intro C _ _ k b law wire duels
    obtain ⟨p,h,_⟩ := r law wire duels
    exact ⟨p,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
