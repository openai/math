import OAI.Algebra.Graded.KoszulDuality.HochschildComplex
import OAI.CategoryTheory.BigradedDG.Morita.Representability

/-!
Through strands and cup-cap diagrams specify the objects and dot insertions used to test duality and
a secondary trace class.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
namespace MeridianTrace.CupCap
open OAI.Algebra.Graded.KoszulDuality OAI.Algebra.Graded.KoszulDuality.Hochschild

inductive Multiplicity where
  | zero | one | two

inductive Diagram where
  | through | cupCap

open Diagram

abbrev succ : Multiplicity → Multiplicity
  | .zero => .one
  | _ => .two

abbrev prepend : Diagram → Multiplicity → Multiplicity
  | .through => fun z => z
  | .cupCap => succ

abbrev multiplicity (a : Diagram) := prepend a .zero

abbrev pairMultiplicity (a b : Diagram) := prepend a (multiplicity b)

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita
variable {S : Morita.BundledCategory} (x : Multiplicity → S)

abbrev diagramObj (a : Diagram) := x (multiplicity a)

structure TensorLaw where
  tensor (a a' b b' : Diagram) :
    S.cohomology (diagramObj x a) (diagramObj x a') →ₗ[ℂ] S.cohomology (diagramObj x b) (diagramObj x b') →ₗ[ℂ]
    S.cohomology (x (pairMultiplicity a b)) (x (pairMultiplicity a' b'))
  graded {a a' b b' : Diagram} {g h} {u : S.cohomology (diagramObj x a) (diagramObj x a')} {v : S.cohomology (diagramObj x b) (diagramObj x b')} :
    Morita.Homogeneous g u → Morita.Homogeneous h v → Morita.Homogeneous (g+h) (tensor a a' b b' u v)
  tensor_comp {a a' a'' b b' b'' : Diagram}
      (u : S.cohomology (diagramObj x a) (diagramObj x a')) (u' : S.cohomology (diagramObj x a') (diagramObj x a''))
      (v : S.cohomology (diagramObj x b) (diagramObj x b')) (v' : S.cohomology (diagramObj x b') (diagramObj x b'')) :
    tensor a a'' b b'' (u' ⋄ u) (v' ⋄ v) = tensor a' a'' b' b'' u' v' ⋄ tensor a a' b b' u v
  tensor_id (a b) : tensor a a b b (S.one (diagramObj x a)) (S.one (diagramObj x b)) = S.one _
  left_unit {a b} (u : S.cohomology (diagramObj x a) (diagramObj x b)) : tensor through through a b (S.one (diagramObj x through)) u = u
  right_unit {a b} (u : S.cohomology (diagramObj x a) (diagramObj x b)) : tensor a b through through u (S.one (diagramObj x through)) = u

variable {x}

abbrev TensorLaw.leftAction (m : TensorLaw x) (a) (d : S.cohomology (diagramObj x through)
      (diagramObj x through)) :
    S.cohomology (diagramObj x a) (diagramObj x a) :=
  m.tensor through through a a d (S.one (diagramObj x a))

abbrev TensorLaw.rightAction (m : TensorLaw x) (a) (d : S.cohomology (diagramObj x through)
      (diagramObj x through)) :
    S.cohomology (diagramObj x a) (diagramObj x a) :=
  m.tensor a a through through (S.one (diagramObj x a)) d

structure Balanced (m : TensorLaw x) : Prop where
  coevaluation (d : S.cohomology (diagramObj x through) (diagramObj x through)) (u : S.cohomology (x .zero) (x .two)) :
    m.tensor cupCap cupCap cupCap cupCap (m.leftAction cupCap d) (S.one (diagramObj x cupCap)) ⋄ u =
      m.tensor cupCap cupCap cupCap cupCap (S.one (diagramObj x cupCap)) (m.rightAction cupCap d) ⋄ u
  evaluation (d : S.cohomology (diagramObj x through) (diagramObj x through)) (u : S.cohomology (x .two) (x .zero)) :
    u ⋄ m.tensor cupCap cupCap cupCap cupCap (m.leftAction cupCap d) (S.one (diagramObj x cupCap)) =
      u ⋄ m.tensor cupCap cupCap cupCap cupCap (S.one (diagramObj x cupCap)) (m.rightAction cupCap d)

section
variable {K : Type} {A : PositiveCategory K}

def insertDot (dot : ∀ i, A.A i i) : {i j : K} → Path A i j → Coefficients (Path A i j)
  | _, _, .nil => ⌜.cons (dot _) .nil⌝
  | _, _, .cons a p => ⌜.cons (dot _) (.cons a p)⌝ -
      (⨍ₘ r ← insertDot dot p, ⌜.cons a r⌝)

def cyclicInsertDot (dot : ∀ i, A.A i i) : CyclicBasis A.delta → Coefficients (CyclicBasis A.delta)
  | .w a p => ⨍ₘ r ← insertDot dot p, ⌜.w a r⌝

def HasNonzeroSecondaryClass (dot : ∀ i, A.A i i) : Prop :=
  ∃ y t : Coefficients (CyclicBasis A.delta),
    (bar _).IsHomogeneous (-1, 2) y ∧ extend y d = 0 ∧
    (bar _).IsHomogeneous (-3, 4) t ∧ extend t d = extend y (cyclicInsertDot dot) ∧
    ∀ l, extend t (cyclicInsertDot dot) ≠ extend l d

/-- Linear attachment of arrow basis to H. -/
structure HomBasis (A : PositiveCategory K) (a b : K) (X : Cochain) where
  realize : Coefficients (A.A a b) →ₗ[ℂ] Morita.Cohomology X
  bijective : Function.Bijective realize
  homogeneous (u) : Morita.Homogeneous (0, A.q u) (realize ⌜u⌝)

end

structure DualityBases (m : TensorLaw x) where
  arrows : PositiveCategory Diagram

  reversed (a b) : HomBasis arrows a b (S.homComplex (diagramObj x b) (diagramObj x a))
  forward (a b) : HomBasis arrows a b (S.homComplex (diagramObj x a) (diagramObj x b))

  coevaluation (a b) : HomBasis arrows a b (S.homComplex (x .zero) (x (pairMultiplicity a b)))
  evaluation (a b) : HomBasis arrows a b (S.homComplex (x (pairMultiplicity a b)) (x .zero))

  reversed_comp (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (reversed a c).realize (arrows.comp u v) =
      (reversed a b).realize ⌜u⌝ ⋄ (reversed b c).realize ⌜v⌝
  forward_comp (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (forward a c).realize (arrows.comp u v) =
      (forward b c).realize ⌜v⌝ ⋄ (forward a b).realize ⌜u⌝
  reversed_id (a) : (reversed a a).realize ⌜arrows.one a⌝ = S.one _
  forward_id (a) : (forward a a).realize ⌜arrows.one a⌝ = S.one _

  coevaluation_left (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (coevaluation a c).realize (arrows.comp u v) =
      m.tensor b a c c ((reversed a b).realize ⌜u⌝) (S.one _) ⋄ (coevaluation b c).realize ⌜v⌝
  coevaluation_right (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (coevaluation a c).realize (arrows.comp u v) =
      m.tensor a a b c (S.one _) ((forward b c).realize ⌜v⌝) ⋄ (coevaluation a b).realize ⌜u⌝
  evaluation_left (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (evaluation a c).realize (arrows.comp u v) =
      (evaluation b c).realize ⌜v⌝ ⋄ m.tensor a b c c ((forward a b).realize ⌜u⌝) (S.one _)
  evaluation_right (a b c) (u : arrows.A a b) (v : arrows.A b c) :
    (evaluation a c).realize (arrows.comp u v) =
      (evaluation a b).realize ⌜u⌝ ⋄ m.tensor a a c b (S.one _) ((reversed b c).realize ⌜v⌝)

  dot (a) : arrows.A a a
  dot_degree (a) : arrows.q (dot a) = 2
  dot_left (a) :
    (reversed a a).realize ⌜dot a⌝ = m.leftAction a ((reversed through through).realize ⌜dot through⌝)
  dot_right (a) :
    (forward a a).realize ⌜dot a⌝ = m.rightAction a ((reversed through through).realize ⌜dot through⌝)

  nonzeroSecondaryClass : HasNonzeroSecondaryClass dot

structure HasDualityBases (x : Multiplicity → S) : Prop where
  concentrated (a b g) (u : S.cohomology (x a) (x b)) : Morita.Homogeneous g u → u ≠ 0 → g.1 = 0
  exists_bases (m : TensorLaw x) : CupCap.Balanced m → Nonempty (DualityBases m)

end MeridianTrace.CupCap

end

end OAI.Geometry.ExoticSphere
