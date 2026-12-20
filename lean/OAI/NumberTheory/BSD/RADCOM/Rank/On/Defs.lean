module

public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs

/-!
Valuations valid on an interval, for e.g. local cuts in a possibly larger
non-complete, non-metrized lattice. Unbundled.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter
open scoped Topology

variable {α β : Type*} [Lattice α] [Lattice β]

/-- Directed gap modulo second argument. -/
def rankGap (r : α → ℝ) (x y : α) : ℝ :=
  r x - r (x ⊓ y)

def rankDist (r : α → ℝ) (x y : α) : ℝ :=
  r (x ⊔ y) - r (x ⊓ y)

/-- Nondecreasing valuation. Not necessarily shifted to start at zero. -/
structure IsValOn (a b : α) (r : α → ℝ) : Prop where
  le : a ≤ b
  mono : MonotoneOn r (Icc a b)
  val {x y} : x ∈ Icc a b → y ∈ Icc a b →
    r (x ⊓ y) + r (x ⊔ y) = r x + r y

/-- Increasing valuation. -/
structure IsStrictOn (a b : α) (r : α → ℝ) : Prop extends IsValOn a b r where
  strict : StrictMonoOn r (Icc a b)

/-- Order completeness with totalized operators. -/
structure HasBoundsOn [SupSet α] [InfSet α] (a b : α) : Prop where
  lub {s : Set α} : s.Nonempty → s ⊆ Icc a b → IsLUB s (sSup s)
  glb {s : Set α} : s.Nonempty → s ⊆ Icc a b → IsGLB s (sInf s)

/-- Metric-complete increasing valuation with totalized sup/inf. -/
structure IsRankOn [SupSet α] [InfSet α] (a b : α) (r : α → ℝ) : Prop
    extends IsStrictOn a b r, HasBoundsOn a b where
  complete {f : ℕ → α} : (∀ n, f n ∈ Icc a b) →
    (∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, rankDist r (f m) (f n) < ε) →
    ∃ x ∈ Icc a b, Tendsto (fun n => rankDist r (f n) x) atTop (𝓝 0)

/-- Lattice hom on the interval. -/
structure LatMapOn (a b : α) (c d : β) (f : α → β) : Prop where
  lo : f a = c
  hi : f b = d
  inf {x y} : x ∈ Icc a b → y ∈ Icc a b → f (x ⊓ y) = f x ⊓ f y
  sup {x y} : x ∈ Icc a b → y ∈ Icc a b → f (x ⊔ y) = f x ⊔ f y

/-- Scale map; multiplies lengths by k. -/
structure ScaleOn (a b : α) (r : α → ℝ) (c d : β) (s : β → ℝ)
    (f : α → β) (k : ℝ) : Prop extends LatMapOn a b c d f where
  nonneg : 0 ≤ k
  scale {x} : x ∈ Icc a b → s (f x) - s c = k * (r x - r a)

end OAI.NumberTheory.BSD.RADCOM
