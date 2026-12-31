module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import OAI.NumberTheory.Langlands.Tensor.OnStamp

/-!
# Sourcing baths in arithmetic bundles

Interface predicate for the directed synchronization theorem of Paper 1 in the
arithmetic setting. Read a kit and its observations using the arithmetic bundle
category; all bundle arrows are free there, and strictly factored arrows see the
full rank of the intermediate image even at atom zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Arith

variable {R : Arith}

/-- Strict quotient then strict inclusion (both bundle-level and HN). -/
structure Strict [Coherent R] (A J B : R.Bundle)
    (p : Mor A.obj J.obj) (i : Mor J.obj B.obj) : Prop where
  boundedA : A.BoundedSlopes
  boundedJ : J.BoundedSlopes
  boundedB : B.BoundedSlopes
  epic : p.Epic
  satMono : i.SatMono
  push (t) : (A.map J p).push (A.hn.ge t) = J.hn.ge t
  pull (t) : (J.map B i).pull (B.hn.ge t) = J.hn.ge t

set_option backward.isDefEq.respectTransparency.types false in
/-- Bundle map into the kit. -/
structure Anchor (R : Arith) (C : Tensor.OnStamp (Tensor.stamp R.B)) (k : Kit C.cat) where
  map {X Y : R.B} : Mor X Y → Mor (C := C.cat) X Y
  map_id (X : R.B) : map (aid X) = aid _
  map_add {X Y} (f g : Mor X Y) : map (f+g) = map f + map g
  map_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) : map (f ≫ₐ g) = map f ≫ₐ map g
  map_tensor {X Y Z W} (f : Mor X Y) (g : Mor Z W) : map (f ⊗ₐ g) = map f ⊗ₐ map g
  map_assoc (X Y Z) : map (tAssoc X Y Z).hom = (tAssoc _ _ _).hom
  map_braid (X Y) : map (tBraid X Y).hom = (tBraid _ _).hom
  rank (X : R.Bundle) : k.rank X = X.rank
  fits (X : R.Bundle) (s : ℝ) (hs : 0 ≤ s) : k.fits X s ↔ X.SlopesIn (-s) s
  free {X Y} (f : Mor X Y) : k.Free (map f)

def Anchor.Reads [Coherent R] {C : Tensor.OnStamp (Tensor.stamp R.B)} {k : Kit C.cat}
    (a : Anchor R C k) (s : Scroll C.cat) : Prop :=
  ∀ (A J B : R.Bundle) p i, Strict A J B p i → ∀ c,
    J.rank ≤ (s.law (.leaf A c) (.leaf B c) (a.map (p ≫ₐ i))).real {0}

def Source (R : Arith) [Coherent R] (C : Tensor.OnStamp (Tensor.stamp R.B))
    (k : Kit C.cat) {I : Type} (o : Observation I C.cat) : Prop :=
  ∃ a : Anchor R C k, ∀ j, a.Reads (o.read j)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
