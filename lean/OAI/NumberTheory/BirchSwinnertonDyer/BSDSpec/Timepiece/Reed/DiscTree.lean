module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Literal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Reed: reading the rooted disc tree

One-marker intersection co-lengths for an arbitrary finite family as
specified (thresholds within the duration, balls at rational depths) are
given by integrating the profile below. Already at a single positive
threshold, singles and pairs recover depths and shared path lengths.
“Points” use all presentations, so containment expresses containment of
projective balls, with the root treated as the whole line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSDSpec.Timepiece.Reed

variable {K : Type} [NormedField K]
variable {M I : Type} [Fintype I] [Nonempty I]

/-- Worst remaining positive deficit. -/
def objective (d : I → ℝ) (c : I → I → ℝ) (x : ℝ) (t : I → ℝ) :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun i => d i - x * ∑ j, c i j * t j))

def simplexWeights (I : Type) [Fintype I] : Set (I → ℝ) :=
  { t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 }

/-- Optimize the proportions on the simplex. -/
def profile (d : I → ℝ) (c : I → I → ℝ) (x : ℝ) :=
  sInf (objective d c x '' simplexWeights I)

def triangle (L d h : ℝ) := (∫ x in 0..L, max 0 (d - x * h)) / L

variable {C : Type 1} [SmallCategory C] [Abelian C]
  {p : Nat.Primes} {L : Levels} {len : C → ℝ} {W : Windows p len L}

/-- Co-length normalized to duration units (m positive). -/
def ticket (W : Windows p len L) (i : L.Index) (A : Subobject (W.V i)) :=
  colen len A / (W.weight * i.m)

/-- Tree conclusions, for positive coefficient level. -/
structure DiscTree (S : Stack K M W) (μ : M) (i : L.Index) : Prop where
  many (I : Type) [Fintype I] [Nonempty I]
      (b : I → Ball K) (d : I → ℝ)
      (hb : ∀ j, (b j).Rational)
      (hd : ∀ j, 0 ≤ d j ∧ d j ≤ i.dur) :
      let c := fun j k => contact p (b j) (b k)
      (∀ x, IsLeast (objective d c x '' simplexWeights I) (profile d c x)) ∧
      Continuous (profile d c) ∧
      ticket W i (Finset.univ.inf (fun j => S.cut i (oneTest μ (b j) (d j)))) =
        (∫ x in 0..S.width μ, profile d c x) / S.width μ
  decreasing (d) (hd : 0 < d) : StrictAntiOn (triangle (S.width μ) d) (Set.Ici 0)
  one (a : Ball K) (ha : a.Rational) (d) (hd : 0 ≤ d) (hi : d ≤ i.dur) :
    ticket W i (S.cut i (oneTest μ a d)) = triangle (S.width μ) d a.depth
  two (a b : Ball K) (ha : a.Rational) (hb : b.Rational) (d)
      (hd : 0 < d) (hi : d ≤ i.dur) :
    let A := S.cut i (oneTest μ a d)
    let B := S.cut i (oneTest μ b d)
    (A ≤ B ↔ b.points p ⊆ a.points p) ∧
    ∃ h ≥ 0, ticket W i (A ⊓ B) = triangle (S.width μ) d h ∧
      contact p a b = h - Real.sqrt ((a.depth - h) * (b.depth - h))

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
