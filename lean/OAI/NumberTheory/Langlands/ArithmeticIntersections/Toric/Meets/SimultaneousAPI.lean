module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.Grid.Cogrid
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Meets through score pairing

Tool for "Finite intersections". Consider a cone of paired
scores, flat on the first side, as for simplex scores in a jet frame
(and positive combinations, maxima, etc.). Then ranks of all finite
intersections of supports transfer. Moreover when the first-side cost
is Lipschitz and modular in this frame, upper bounds on costs transfer
too (i.e. lower bounds on degrees).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

structure Flat (p : ScorePair L M) (S : Set (Score L)) : Prop where
  nonneg {x} : x ∈ S → 0 ≤ x
  sup {x y} : x ∈ S → y ∈ S → x ⊔ y ∈ S
  add {x y} : x ∈ S → y ∈ S → x + y ∈ S
  scale {x} : x ∈ S → ∀ a, x.scale a ∈ S
  joint : Grid.Cogrid (fun x : S => x.val)
  mates {x} : x ∈ S → ∃ y, p.rel x y

/-- Subframe of Lipschitz modularity, containing superlevels. -/
structure Frame (S : Set (Score L)) (d : L → EReal) (U : Set L) : Prop where
  bot : ⊥ ∈ U
  inf {a b} : a ∈ U → b ∈ U → a ⊓ b ∈ U
  sup {a b} : a ∈ U → b ∈ U → a ⊔ b ∈ U
  finite {a} : a ∈ U → d a ≠ ⊥
  ip {a b} : a ∈ U → b ∈ U → d a + d b = d (a ⊔ b) + d (a ⊓ b)
  lip : ∃ K : ℝ, ∀ a ∈ U, ∀ b ∈ U, (d a).toReal ≤ (d b).toReal + K * rdist a b
  levels {x} : x ∈ S → ∀ t : ℝ, 0 ≤ t → x.gt t ∈ U

/-- A pair of supports from the frame. -/
def Hit (p : ScorePair L M) (S : Set (Score L)) (a : L) (b : M) : Prop :=
  ∃ x ∈ S, ∃ y, p.rel x y ∧ x.gt 0 = a ∧ y.gt 0 = b

/-- Allow finite meets of hit pairs; this needn't mean they are themselves paired. -/
inductive HitInf (p : ScorePair L M) (S : Set (Score L)) : L → M → Prop
  | hit {a b} : Hit p S a b → HitInf p S a b
  | inf {a b c d} : HitInf p S a b → HitInf p S c d → HitInf p S (a ⊓ c) (b ⊓ d)

structure Conclusion (p : ScorePair L M) (S : Set (Score L)) (a : L) (b : M) : Prop where
  rank : rk b = p.ratio * rk a
  cost (d : Degree L) (e : Degree M) {U} :
    p.Costs d e → Frame S d U → p.ratio * d a ≤ e b

def Theorem : Prop :=
  ∀ {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {p : ScorePair L M} {S a b}, Flat p S → HitInf p S a b → Conclusion p S a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
