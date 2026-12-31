module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PathAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Action
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceGeo
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull

/-!
# Segments and arc action: statements

Manuscript labels `price:foundations:segment`, `price:arcs:main`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Arcs

open scoped Ac

variable {k : Type} [NormedField k] [IsUltrametricDist k]

def ends {I : Type} (a b : I) (i : Bool) : I := cond i b a

/-- x at fraction t of the way from a to b. -/
structure Spot {I : Type} (p : Profile k I) (a b x : I) (t : ℝ) : Prop where
  mem : t ∈ Set.Icc 0 1
  left : p.dist a x = t * p.dist a b
  right : p.dist x b = (1 - t) * p.dist a b

/-- Segment corollary (even allowing zero length), also
the Busemann inequality. -/
structure SegmentLaw (k : Type) [NormedField k] [IsUltrametricDist k] : Prop where
  tuple {I J L : Type} {S : Set I} {T : Set J}
      {p : Profile k I} {q : Profile k J} (hp : p.Space S) (hq : q.Space T)
      (a b : S) (c d : T) (edge : p.pull (ends a.val b.val) = q.pull (ends c.val d.val))
      (t : L → ℝ) (x : L → S) (y : L → T)
      (hx : ∀ i, Spot p a b (x i) (t i))
      (hy : ∀ i, Spot q c d (y i) (t i)) :
    p.pull (fun i => (x i).val) = q.pull (fun i => (y i).val)
  distance {I : Type} {S : Set I} {p : Profile k I} (hp : p.Space S)
      (a b x y : S) {u t : ℝ} (le : u ≤ t)
      (hx : Spot p a b x u) (hy : Spot p a b y t) :
    p.dist x y = (t - u) * p.dist a b
  width {I : Type} {S : Set I} {p : Profile k I} (hp : p.Space S) (a b : S)
      {F : Finset I} (hf : Active S F)
      (all_spots : ∀ x ∈ F, ∃ t, Spot p a b x t) :
    (∃ x ∈ F, ∃ y ∈ F, p.width F = p.dist x y) ∧
    (∀ x ∈ F, ∀ y ∈ F, p.dist x y ≤ p.width F)
  convexity {I : Type} {S : Set I} {p : Profile k I} (hp : p.Space S)
      (a b c d x y : S) {t : ℝ} (hx : Spot p a b x t) (hy : Spot p c d y t) :
    p.dist x y ≤ (1 - t) * p.dist a c + t * p.dist b d

/-- φ an ordered pair phase of distance s > 0. 0 = input, 1 = output. -/
structure BasePhase (φ : Profile k ℝ) (s : ℝ) : Prop where
  phase : φ.Phase {0, 1}
  dist : φ.dist 0 1 = s
  pos : 0 < s

abbrev knotsAll : Set ℝ := Set.Icc 0 1

/-- Segment, indexed by fractions. -/
structure Piece (φ : Profile k ℝ) (s : ℝ) (T : Set ℝ) (p : Profile k ℝ) : Prop where
  space : p.Space T
  endpoints : p.cut {0, 1} = φ
  dist {i j : ℝ} (hi : i ∈ T) (hj : j ∈ T) (h : i < j) :
    p.dist i j = s * (j - i)

abbrev Segment (φ : Profile k ℝ) (s : ℝ) := Piece φ s knotsAll

/-- Action on one subinterval. -/
structure Subarc {C : Venue (o k)} (r : Rank C)
    (p : Profile k ℝ) (s i j : ℝ) : Prop where
  phase : (p.cut {i, j}).Phase {i, j}
  occurs : (r.trim i j).Occurs i j (s * (j - i)) (p.cut {i, j})
  dim : (r.trim i j).dim = r.dim
  bounds {X Y : C} (f : Mor X Y) :
    (r.trim i j).val f ≤ r.val f ∧
    r.val f ≤ r.dim X ^ i * (r.trim i j).val f ^ (j - i) * r.dim Y ^ (1 - j)
  common (L : Type) (V : L → Venue (o k)) (v : ∀ l, Rank (V l))
      (hv : ∀ l, (v l).Occurs i j (s * (j - i)) (p.cut {i, j})) :
    ∃ (D : Venue (o k)) (d : Rank D), d.Pays (s * (j - i)) ∧
      (∃ F : TFun C D, VLinear F ∧ (r.trim i j).Keeps d F) ∧
      ∀ l, ∃ F : TFun (V l) D, VLinear F ∧ (v l).Keeps d F

/-- Which rank prescriptions are compatible? -/
structure Prescriptions {C : Venue (o k)} (r : Rank C)
    (p : Profile k ℝ) (s : ℝ) (T : Set ℝ)
    (v : ℝ → ℝ → Rank C) : Prop where
  iff_trim :
    (∃ D : Room k T, D.Hosts C v s) ↔
    ∀ i ∈ T, ∀ j ∈ T, i < j → v i j = r.trim i j
  chosen (h : ∀ i ∈ T, ∀ j ∈ T, i < j → v i j = r.trim i j) :
    ∃ D : Room k T, D.Hosts C v s ∧ D.Perfect ∧ D.profile = p.cut T

/-- Arc action for (C,r) occurring at the base phase.
`D.Hosts` encodes compatible realization. We even allow
prescriptions without scalar law (the realizable ones have it
by `subarc` and `prescriptions`). -/
structure Action {C : Venue (o k)} (r : Rank C) (p : Profile k ℝ) (s : ℝ) : Prop where
  whole : r.trim 0 1 = r
  subarc {i j} : Trim.Cut i j → Subarc r p s i j
  realize {T} (hT : Knots T) :
    ∃ D : Room k T, D.Hosts C r.trim s ∧ D.Perfect ∧ D.profile = p.cut T
  prescriptions {T} (hT : Knots T) (v : ℝ → ℝ → Rank C)
      (long : v 0 1 = r)
      (dims : ∀ i ∈ T, ∀ j ∈ T, i < j → (v i j).dim = r.dim) :
    Prescriptions r p s T v

/-- Arc action theorem. Use with `SegmentLaw`. -/
structure ArcLaw (k : Type) [NormedField k] [IsUltrametricDist k] : Prop where
  segment {φ : Profile k ℝ} {s} (base : BasePhase φ s) : ∃! p, Segment φ s p
  /-- Intermediate positions in any space read off the segment's tuple phases. -/
  prescribed {φ : Profile k ℝ} {s} (base : BasePhase φ s)
      {p} (seg : Segment φ s p)
      {I L : Type} {S : Set I} {q : Profile k I} (hq : q.Space S)
      (a b : S) (edge : q.pull (ends a.val b.val) = φ.pull (ends 0 1))
      (t : L → ℝ) (x : L → S) (hx : ∀ i, Spot q a b (x i) (t i)) :
    q.pull (fun i => (x i).val) = p.pull t
  action {φ : Profile k ℝ} {s} (base : BasePhase φ s)
      {p} (seg : Segment φ s p)
      {C : Venue (o k)} (r : Rank C) (occ : r.Occurs 0 1 s φ) :
    Action r p s

end Arcs
end OAI.NumberTheory.Langlands.BlochKato.Price
