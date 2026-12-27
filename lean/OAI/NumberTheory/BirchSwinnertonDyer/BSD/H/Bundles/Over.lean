module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs

/-!
# Arith over a fixed generic category
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

open SharedCat P2.H

variable (G : Type u)

structure FiberObj (Fiber : G → Type u) where
  point : G
  data : Fiber point

/-- A category with a projection to G. -/
structure FiberCat [SmallCategory G] where
  Fiber : G → Type u
  [cat : SmallCategory (FiberObj G Fiber)]
  [abelian : Abelian (FiberObj G Fiber)]
  map {X Y : FiberObj G Fiber} : (X ⟶ Y) → (X.point ⟶ Y.point)
  id (X) : map (𝟙 X) = 𝟙 _
  comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g

namespace FiberCat

variable {G} [SmallCategory G]

def C (A : FiberCat G) := FiberObj G A.Fiber
instance (A : FiberCat G) : SmallCategory A.C := A.cat
instance (A : FiberCat G) : Abelian A.C := A.abelian

@[instance_reducible] def η (A : FiberCat G) : A.C ⥤ G where
  obj := FiberObj.point
  map := A.map
  map_id := A.id
  map_comp := A.comp

end FiberCat

variable {G} [SmallCategory G] [Abelian G] [MonoidalCategory G] [SymmetricCategory G]
    [TensorExact G] [Length G] [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G]
variable (A : FiberCat G)

open ArithAux
local notation "C" => A.C
local notation "η" => A.η

/--
All remaining data and laws needed to make an `Arith`.
We match that structure's field names for straightforward repackaging below.
-/
structure OverArith where
  [iLinearC : Linear ℚ C]
  [iMonoidalCategoryC : MonoidalCategory C]
  [iSymmetricCategoryC : SymmetricCategory C]
  [iBraided : A.η.Braided]
  [iηLim : PreservesFiniteLimits η]
  [iηColim : PreservesFiniteColimits η]
  [iTensorC : TensorRightExact C]
  degFn : C → ℝ
  deg_shortExact {s : ShortComplex C} (h : s.ShortExact) :
    degFn s.X₂ = degFn s.X₁ + degFn s.X₃
  deg_pos_torsion (X : C) (h : IsZero (A.η.obj X)) (hne : ¬ IsZero X) : 0 < degFn X

  largest_torsion (X : C) :
    ∃ T, IsGreatest {S : Subobject X | IsZero (A.η.obj S)} T
  bundle_cover (X : C) :
    ∃ (B : C) (_ : bundle η B) (f : B ⟶ X), Epi f
  tensor_bundle (X Y : C) : bundle η X → bundle η Y → bundle η (X ⊗ Y)
  bundle_left (X : C) : bundle η X → PreservesFiniteLimits (tensorLeft X)
  bundle_right (X : C) : bundle η X → PreservesFiniteLimits (tensorRight X)
  deg_tensor (X Y : C) (h : bundle η X) :
    degFn (X ⊗ Y) = len (A.η.obj X) * degFn Y + degFn X * len (A.η.obj Y)

  deg_bounded (X : C) (h : bundle η X) : ∃ r, ∀ S : Subobject X, degFn S ≤ r
  degree_usc (X : C) (h : bundle η X) (r : ℝ) :
    IsClosed {S : Subobject (A.η.obj X) |
      ∃ T : Subobject X, T.fmap η = S ∧ r ≤ degFn T}

  tensor_neutral (X Y : C) :
    neutral η degFn X → neutral η degFn Y → neutral η degFn (X ⊗ Y)
  neutral_unit : neutral η degFn (𝟙_ C)

  torsionSize (X : C) (h : IsZero (A.η.obj X)) :
    IsSize (fun S : Subobject X => degFn S)


variable {A}

/-- Forget the explicit fiber splitting. -/
@[instance_reducible]
def OverArith.arith (t : OverArith A) : Arith :=
  { t with
    «C» := C
    G := G
    «η» := η }

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
