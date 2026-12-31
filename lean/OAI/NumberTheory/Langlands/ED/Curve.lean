module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import OAI.NumberTheory.Langlands.ED.K0
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Elliptic marks

The class `Curve` carries the data of a space over the algebraic numbers
with a commutative group structure and Gaussian action. At the definitions
level only these data are needed. In proving our results we will require that
the curve actually be the one given by `y² = x³ - x`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

/-- Data for the elliptic curve. -/
class Curve where
  E : Space K0
  [addCommGroup (A : CommAlgCat.{0} K0) : AddCommGroup (E A)]
  [moduleGaussian (A : CommAlgCat.{0} K0) : Module GaussianInt (E A)]
  e_map_add {A B} (f : A ⟶ B) (x y : E A) : E.map f (x + y) = E.map f x + E.map f y
  e_map_smul {A B} (f : A ⟶ B) (n : GaussianInt) (x : E A) : E.map f (n • x) = n • E.map f x

attribute [instance_reducible] Curve.addCommGroup Curve.moduleGaussian
attribute [instance] Curve.addCommGroup Curve.moduleGaussian
attribute [simp] Curve.e_map_add Curve.e_map_smul
export Curve (E e_map_add e_map_smul)

variable [Curve] {A B : CommAlgCat.{0} K0}

@[simp] lemma e_map_zero (f : A ⟶ B) : E.map f 0 = 0 := by
  simpa using e_map_add f 0 0

/-- Action on points as a linear map. -/
@[simps] def eMap (f : A ⟶ B) : E A →ₗ[GaussianInt] E B :=
  ⟨⟨_, e_map_add f⟩, e_map_smul f⟩

/-- One-level product with marks indexed by `d`. -/
def EP (d : Type) : Space K0 where
  obj A := d → E A
  map f x i := E.map f (x i)
  map_id _ := funext fun _ => E.map_id _
  map_comp _ _ _ := funext fun _ => E.map_comp _ _ _

variable {d d' : Type}

@[simp] lemma EP_obj : EP d A = (d → E A) := rfl

/-- Transform by a Gaussian integer matrix. -/
def EP.change [Fintype d'] (T : Matrix d d' GaussianInt) : EP d' ⟶ EP d where
  app x i := ∑ j, T i j • x j
  naturality f x := funext fun i => by
    change ∑ j, T i j • E.map f (x j) = eMap f _
    simp only [map_sum, map_smul, eMap_apply]

/-- Projection to a factor. -/
def EP.proj (i : d) : EP d ⟶ E where
  app x := x i
  naturality _ _ := rfl

/-- Scale multiplication. -/
def EP.mul (n : GaussianInt) : EP d ⟶ EP d where
  app x i := n • x i
  naturality f _ := funext fun _ => (e_map_smul f _ _).symm

end OAI.NumberTheory.Langlands.ED
