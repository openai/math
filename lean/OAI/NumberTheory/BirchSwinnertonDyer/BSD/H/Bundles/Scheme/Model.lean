module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat

/-!
# Model of a degree scheme
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Scheme

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    (s : Scheme D F)

variable [MonoidalCategory G]

/-- Tensor criterion on the degree scheme. -/
def Framed [F.LaxMonoidal] : Prop :=
  ∀ {X Y : R} (x : D.Mark X) (y : D.Mark Y),
    Frame (s.degree x) (s.degree y) (s.degree (D.mul x y))
      (leftCut F Y) (rightCut F X)

variable [SymmetricCategory G] [Linear ℚ G] [TensorExact G] [Length.Complete G]
    [Length.Multiplicative G] [F.Braided]

open P2.H Functor.LaxMonoidal

structure Interpret (s : Scheme D F) where
  category : FiberCat G
  structureOver : OverArith category
  fiber {X} : D.Mark X → category.Fiber (F.obj X)

variable {s}

/-- The realizing arithmetic category. -/
@[instance_reducible] def Interpret.arith (m : s.Interpret) : Arith :=
  m.structureOver.arith

/-- Bundle for a symbol, with generic fiber definitionally `F.obj X`. -/
@[instance_reducible] def Interpret.obj (m : s.Interpret) {X} (x : D.Mark X) : m.arith.C :=
  ⟨_, m.fiber x⟩

/--
A realization as arithmetic bundles, preserving generic cuts literally (same fiber
and degree), compatible with sum and tensor operations via explicit isomorphisms.
Also includes the graph test for integrality of generic maps.
-/
structure Model (s : Scheme D F) extends s.Interpret where
  frameCompat : FrameCompat toInterpret.arith
  bundle_obj {X} (x : D.Mark X) : Bundle (toInterpret.obj x)
  cutDegree_obj {X} (x : D.Mark X) (a : Cut (toInterpret.obj x)) :
    cutDegree a = s.degree x a
  addIso {X Y} (x : D.Mark X) (y : D.Mark Y) :
    toInterpret.obj x ⊞ toInterpret.obj y ≅ toInterpret.obj (D.add x y)
  generic_inl {X Y} (x : D.Mark X) (y : D.Mark Y) :
    toInterpret.arith.η.map (biprod.inl ≫ (addIso x y).hom) = F.map biprod.inl
  generic_inr {X Y} (x : D.Mark X) (y : D.Mark Y) :
    toInterpret.arith.η.map (biprod.inr ≫ (addIso x y).hom) = F.map biprod.inr
  mulIso {X Y} (x : D.Mark X) (y : D.Mark Y) :
    toInterpret.obj x ⊗ toInterpret.obj y ≅ toInterpret.obj (D.mul x y)
  generic_mulIso {X Y} (x : D.Mark X) (y : D.Mark Y) :
    μ toInterpret.arith.η (toInterpret.obj x) (toInterpret.obj y) ≫
      toInterpret.arith.η.map (mulIso x y).hom = μ F X Y
  oneIso : 𝟙_ _ ≅ toInterpret.obj D.one
  generic_oneIso :
    ε toInterpret.arith.η ≫ toInterpret.arith.η.map oneIso.hom = ε F
  structural {X Y} {x : D.Mark X} {y : D.Mark Y} {i : X ≅ Y} :
    D.Structural x y i →
    ∃ e : toInterpret.obj x ≅ toInterpret.obj y, toInterpret.arith.η.map e.hom = F.map i.hom
  lift_iff {X Y} (x : D.Mark X) (y : D.Mark Y) (f : F.obj X ⟶ F.obj Y) :
    (∃ g : toInterpret.obj x ⟶ toInterpret.obj y, toInterpret.arith.η.map g = f) ↔
    s.degree x ⊤ ≤ s.degree (D.add x y) (graphCut F f)
  exists_interval (B : toInterpret.arith.C) [Bundle B] :
    ∃ (X : R) (x : D.Mark X) (M : toInterpret.arith.C)
      (i : M ⟶ toInterpret.obj x) (q : M ⟶ B),
      Mono i ∧ Bundle (cokernel i) ∧ Epi q

attribute [instance] Model.frameCompat Model.bundle_obj

namespace Model

variable (m : s.Model) {X : R} (x : D.Mark X)

lemma cutD_obj : cutD (m.obj x) = s.degree x := by
  ext a
  exact m.cutDegree_obj ..

lemma deg_obj : deg (m.obj x) = (s.degree x).val ⊤ := by
  rw [← cutD_top, m.cutD_obj]

lemma rational_obj (a : Cut (m.obj x)) :
    Rational a ↔ (s.degree x).Rat a := by
  rw [← cutD_rat, m.cutD_obj]

lemma cutDeg_obj (a : Cut (m.obj x)) (h : Rational a) :
    cutDeg a = (s.degree x).val a := by
  rw [← cutD_val h, m.cutD_obj]

lemma mass_obj : mass (m.obj x) = len (F.obj X) := rfl

end Model
end Scheme
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
