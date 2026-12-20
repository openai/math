module

public import OAI.ArithmeticGeometry.FunctionField.NeronTateHeight
public import OAI.ArithmeticGeometry.FunctionField.EtaleCohomology
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.DualNumber


@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

open MonoidalCategory MonObj

variable {B : Curve} [B.Generic]

structure Neron (A : AV B.K) where
  obj : Over B.X
  [group : GrpObj obj]
  [comm : IsCommMonObj obj]
  smooth : Smooth obj.hom
  separated : IsSeparated obj.hom
  qc : QuasiCompact obj.hom
  incl : A.obj.left ⟶ obj.left
  generic : IsPullback incl A.obj.hom obj.hom B.η
  addition :
    pullback.map A.obj.hom A.obj.hom obj.hom obj.hom incl incl B.η
      generic.w.symm generic.w.symm ≫ μ[obj].left =
    μ[A.obj].left ≫ incl
  mapping (T : Scheme.{0}) (t : T ⟶ B.X) [Smooth t]
      (g : pullback t B.η ⟶ obj.left) :
    g ≫ obj.hom = pullback.fst t B.η ≫ t →
      ∃! f : T ⟶ obj.left, f ≫ obj.hom = t ∧ pullback.fst t B.η ≫ f = g

attribute [instance] Neron.group Neron.comm

section Lie

variable {X : Scheme.{0}}

abbrev Zar (X : Scheme.{0}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

scoped instance : HasExt.{0} (Zar X) :=
  have : IsGrothendieckAbelian.{0} (Zar X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  inferInstance

abbrev HZar (F : Zar X) (i : ℕ) : Type := Sheaf.H F i

abbrev thick {U : X.Opens} (h : IsAffineOpen U) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) (DualNumber Γ(X, U)))) ≫ h.fromSpec)

def thin (R : Type) [CommRing R] :
    Spec (.of R) ⟶ Spec (.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)

/-- Lie algebra sheaf, as abelian sheaf.
Specify its sections over affine opens as dual-number points reducing to zero. -/
structure LieBundle (G : Over X) [GrpObj G] [IsCommMonObj G] where
  sheaf : Zar X
  tangent {U : X.Opens} (h : IsAffineOpen U) :
    sheaf.obj.obj (op U) →+ Additive (thick h ⟶ G)
  inj {U : X.Opens} (h : IsAffineOpen U) : Function.Injective (tangent h)
  image {U : X.Opens} (h : IsAffineOpen U) (p : thick h ⟶ G) :
    Additive.ofMul p ∈ Set.range (tangent h) ↔
    thin _ ≫ p.left = h.fromSpec ≫ η[G].left
  restriction {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : U ⟶ V) :
    ∃ f : DualNumber Γ(X, V) →+* DualNumber Γ(X, U),
      (∀ a, (f a).fst = X.presheaf.map i.op a.fst ∧
            (f a).snd = X.presheaf.map i.op a.snd) ∧
      ∀ s, (tangent hU (sheaf.obj.map i.op s)).toMul.left =
          Spec.map (CommRingCat.ofHom f) ≫ (tangent hV s).toMul.left

end Lie

namespace Component

variable {X S : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ S) (s : Spec (.of k) ⟶ S)

abbrev geomPt :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ s

abbrev geom := pullback p (geomPt s)

def aut (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : geom p s ⟶ geom p s :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom))
    (𝟙 S) (by simp) (by
      rw [Category.comp_id, geomPt, ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact (σ.commutes x).symm)

/-- Galois-fixed geometric connected components. -/
def Fixed : Type :=
  {c : _root_.ConnectedComponents (geom p s) //
    ∀ σ (x : geom p s), _root_.ConnectedComponents.mk x = c →
      _root_.ConnectedComponents.mk (aut p s σ x) = c}

end Component

variable {A : AV B.K}

def Neron.c (M : Neron A) (v : B.Place) : ℕ :=
  Nat.card (Component.Fixed M.obj.hom (B.X.fromSpecResidueField v.x))

structure VolumeData (M : Neron A) where
  lie : LieBundle M.obj
  /-- Cohomology dimensions: we specify via cardinality q^dim. -/
  dim (i : ℕ) : ℕ
  card (i : ℕ) : Nat.card (HZar lie.sheaf i) = B.q ^ dim i
  high (i : ℕ) : 1 < i → dim i = 0
  components (v : B.Place) : M.c v ≠ 0
  support : {v : B.Place | M.c v ≠ 1}.Finite

/-- Euler characteristic of Lie M. -/
def VolumeData.χ {M : Neron A} (v : VolumeData M) : ℤ :=
  (v.dim 0 : ℤ) - v.dim 1

end OAI.ArithmeticGeometry.FunctionField
