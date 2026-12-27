module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Call
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tilt

/-!
# Decorated extension theorem, input
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

/-- Uniform bound on the change of a degree. -/
structure Degree.CostLe {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
    [LengthLattice L] (d e : Degree L) (c : ℝ) : Prop where
  rat (a : L) : d.Rat a ↔ e.Rat a
  bound {a b : L} (le : a ≤ b) (ha : d.Rat a) (hb : d.Rat b) :
    |(d.val b - d.val a) - (e.val b - e.val a)| ≤ c * (size b - size a)

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    (s : Scheme D F)

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable [MonoidalCategory G] [F.LaxMonoidal]

/-- Input for the decorated extension theorem.

Besides (ordinary, un-tilted) degree identities, it has two main ingredients:
* **Stabilization under extra axes**, formulated for call functions with
  arbitrary tilts. A neutral base mark for each extra axis suffices.
* **Bounded variation** as marks change, uniformly in inserting extra
  spectator axes.

Conclusions (in the extension): full stabilization, with tilted call
functions satisfying convolution on the nose.
-/
structure Ready where
  -- more closure of structural isomorphisms
  mul_left {H X Y} (h : D.Mark H) {x : D.Mark X} {y : D.Mark Y} {i : X ≅ Y} :
    D.Structural x y i → D.Structural (D.mul h x) (D.mul h y) (whiskerLeftIso H i)
  distrib_left {H X Y} (h : D.Mark H) (x : D.Mark X) (y : D.Mark Y) :
    D.Structural (D.mul h (D.add x y)) (D.add (D.mul h x) (D.mul h y))
      ((tensorLeft H).mapBiprod X Y)

  -- neutral base symbol for each label
  base (X : R) : D.Mark X
  base_top (X : R) : s.degree (base X) ⊤ = 0
  base_nonpos (X : R) (a) : s.degree (base X) a ≤ 0

  -- rational cuts
  rat_iff {X} (x y : D.Mark X) (a) : (s.degree x).Rat a ↔ (s.degree y).Rat a
  graph {X Y} (f : X ⟶ Y) :
    (s.degree (base _)).Rat (graphCut F (F.map f))

  -- expected degrees of rectangles; includes cylinders (one input ⊤)
  rect {X Y} (x : D.Mark X) (y : D.Mark Y) {a b} (ha : (s.degree x).Rat a)
      (hb : (s.degree y).Rat b) :
    s.degree (D.mul x y) (leftCut F Y a ⊓ rightCut F X b) =
      ↑((s.degree x).val a * size b + size a * (s.degree y).val b)
  join {X Y} (x : D.Mark X) (y : D.Mark Y) {a b} (ha : (s.degree x).Rat a)
      (hb : (s.degree y).Rat b) :
    s.degree (D.mul x y) (leftCut F Y a ⊓ rightCut F X b) +
    s.degree (D.mul x y) (leftCut F Y a ⊔ rightCut F X b) =
      s.degree (D.mul x y) (leftCut F Y a) + s.degree (D.mul x y) (rightCut F X b)

  -- stabilization
  stable {X} (x : D.Mark X) (Y : R) (p : Tilt (Subobject (F.obj X))) (v : ℝ) :
    ((s.degree (D.mul x (base Y))).tilt (p.via (leftCut F Y))).call v ≤
      ((s.degree x).tilt p).call v * len (F.obj Y)

  -- variation (together with rat_iff)
  variation {X} (x y : D.Mark X) : ∃ c, 0 ≤ c ∧ ∀ H (h : D.Mark H),
    (s.degree (D.mul h x)).CostLe (s.degree (D.mul h y)) c

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
