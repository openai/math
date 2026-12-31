module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.NNReal.Basic

/-!
# The categories in the thermal-profile and trim theorems

Paper 9 lines 117,1807ff. We use arbitrary (non-strict in general)
small additive symmetric monoidal categories, via `Ac`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price
open scoped Ac NNReal

/-- Small additive symmetric monoidal category, O-linear.
We keep the scalar action explicit (not typeclass). -/
structure Venue (O : Type) [CommRing O] where
  ac : Ac.{0}
  [tensor : Tensor ac]
  scale {X Y : ac} : O → Mor X Y → Mor X Y
  scale_add {X Y : ac} (a) (f g : Mor X Y) :
    scale a (f + g) = scale a f + scale a g
  add_scale {X Y : ac} (a b) (f : Mor X Y) :
    scale (a + b) f = scale a f + scale b f
  mul_scale {X Y : ac} (a b) (f : Mor X Y) :
    scale (a * b) f = scale a (scale b f)
  one_scale {X Y : ac} (f : Mor X Y) :
    scale 1 f = f
  scale_seq {X Y Z : ac} (a) (f : Mor X Y) (g : Mor Y Z) :
    scale a f ≫ₐ g = scale a (f ≫ₐ g)
  seq_scale {X Y Z : ac} (a) (f : Mor X Y) (g : Mor Y Z) :
    f ≫ₐ scale a g = scale a (f ≫ₐ g)
  scale_tMap {X Y X' Y' : ac} (a) (f : Mor X Y) (g : Mor X' Y') :
    scale a f ⊗ₐ g = scale a (f ⊗ₐ g)
  tMap_scale {X Y X' Y' : ac} (a) (f : Mor X Y) (g : Mor X' Y') :
    f ⊗ₐ scale a g = scale a (f ⊗ₐ g)

attribute [instance] Venue.tensor
variable {O : Type} [CommRing O]
instance : CoeOut (Venue O) Ac := ⟨Venue.ac⟩
instance : CoeSort (Venue O) Type := ⟨fun C => C.ac⟩

def VLinear {C D : Venue O} (F : TFun C D) : Prop :=
  ∀ ⦃X Y : C⦄ (a) (f : Mor X Y), F.map (C.scale a f) = D.scale a (F.map f)

/-- Thermal rank (scalar prescription separate).
Triangularity is redundant; see price:pairs:triangular. -/
@[ext]
structure Rank (C : Ac.{0}) [Tensor C] where
  val {X Y : C} : Mor X Y → ℝ≥0
  zero (X Y : C) : val (0 : Mor X Y) = 0
  seq_left {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) : val (f ≫ₐ g) ≤ val f
  seq_right {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) : val (f ≫ₐ g) ≤ val g
  block {X Y X' Y' : C} (f : Mor X Y) (g : Mor X' Y') :
    val (bip.map f g) = val f + val g
  unit : val (aid (tUnit C)) = 1
  mul {X Y X' Y' : C} (f : Mor X Y) (g : Mor X' Y') :
    val (f ⊗ₐ g) = val f * val g

abbrev Rank.dim {C : Ac} [Tensor C] (r : Rank C) (X : C) : ℝ≥0 := r.val (aid X)

/-- For thermal functor in the linear setting use together with `VLinear`.
Here allows differing bases, e.g. comparing with plain categories. -/
def Rank.Keeps {C D : Ac} [Tensor C] [Tensor D]
    (r : Rank C) (t : Rank D) (F : TFun C D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : Mor X Y), t.val (F.map f) = r.val f

end OAI.NumberTheory.Langlands.BlochKato.Price
