module
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

/-- Strict symmetric biadditive tensor.
The tensor on arrows is also a monoid (distinct from composition). -/
class Tensor (C : Sheet) where
  [obMonoid : Monoid C.Ob]
  [arrMonoid : Monoid C.Arr]
  braid : C.Ob → C.Ob → C.Arr
  src_mul (f g : C.Arr) : (f*g).src = f.src * g.src
  tgt_mul (f g : C.Arr) : (f*g).tgt = f.tgt * g.tgt
  id_one : (1 : C.Ob).id = 1
  id_mul (X Y : C.Ob) : (X*Y).id = X.id * Y.id
  comp_mul_comp {f g h k : C.Arr} :
    g.tgt = f.src → k.tgt = h.src → (f ⊚ g) * (h ⊚ k) = f * h ⊚ g * k
  add_mul {f g : C.Arr} (p : f.Par g) (h : C.Arr) :
    (f + g) * h = f * h + g * h
  braid_on (X Y) : braid X Y :ₒ X*Y ⟶ Y*X
  braid_braid (X Y) : braid X Y ⊚ braid Y X = (Y*X).id
  braid_nat (f g : C.Arr) :
    braid f.tgt g.tgt ⊚ f * g = g * f ⊚ braid f.src g.src
  braid_mul (X Y Z) :
    braid (X*Y) Z = braid X Z * Y.id ⊚ X.id * braid Y Z

attribute [instance_reducible, instance] Tensor.obMonoid Tensor.arrMonoid

section
variable [C.Tensor]

def Ob.swap (X Y : C.Ob) : C.Arr := Tensor.braid X Y

/-- Swap is identity (in particular the objects commute). -/
def Ob.Apart (X Y : C.Ob) : Prop := X.swap Y = (X*Y).id

/-- Exactness of tensoring by one factor. -/
def Ob.Flat (X : C.Ob) : Prop :=
  ∀ ⦃f g : C.Arr⦄, Exact f g → Exact (f * X.id) (g * X.id)
end

/-- Right exactness of tensor product. -/
class RightExact (C : Sheet) [C.Tensor] : Prop where
  epi (X : C.Ob) ⦃f : C.Arr⦄ : f.Epi → (f * X.id).Epi
  exact (X : C.Ob) ⦃f g : C.Arr⦄ :
    Exact f g → g.Epi → Exact (f * X.id) (g * X.id)

/-- Exactness in each factor. -/
class Biexact (C : Sheet) [C.Tensor] : Prop where
  flat (X : C.Ob) : X.Flat

/-- Rectangle products of cuts. Determined in the regular case. -/
class Rectangle (C : Sheet) [C.Tensor] where
  [cutMonoid : Monoid C.Cut]
  full_one : (1 : C.Ob).full = 1
  full_mul (X Y : C.Ob) : (X*Y).full = X.full * Y.full
  bot_mul (U : C.Cut) : ⊥ * U = ⊥
  mul_bot (U : C.Cut) : U * ⊥ = ⊥
  sup_mul (U V W : C.Cut) : (U ⊔ V)*W = U*W ⊔ V*W
  mul_sup (U V W : C.Cut) : U*(V ⊔ W) = U*V ⊔ U*W
  map_mul {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full → (f*g).map (U*V) = f.map U * g.map V
  map_swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (U*V) = V*U

attribute [instance_reducible, instance] Rectangle.cutMonoid

/-- Rectangle tensor respects meets and preimages. -/
class FlatRects (C : Sheet) [C.Tensor] [C.Rectangle] : Prop where
  inf_mul {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full → (U ⊓ V)*W = U*W ⊓ V*W
  comap_mul {f : C.Arr} {Y : C.Ob} {U V : C.Cut} :
    U ≤ f.tgt.full → V ≤ Y.full →
      f.comap U * V = f.src.full * V ⊓ (f * Y.id).comap (U * V)

/-- Flat rectangles with cylinder exchange law. -/
class PureRects (C : Sheet) [C.Tensor] [C.Rectangle] : Prop extends C.FlatRects where
  exchange {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → U * Y.full ⊓ X.full * V = U*V

/-- Normalizations for zero, full subobject, zero quotients. -/
class StrictZero (C : Sheet) [C.Ab] : Prop where
  eq_zero (X : C.Ob) : X.full = ⊥ → X = 0
  incl_full (X : C.Ob) : X.incl X.full = X.id
  proj_bot (X : C.Ob) : X.proj ⊥ = X.id

/-- Tagged copies that are apart at distinct colors. -/
class Tag (C : Sheet) [C.Tensor] where
  tagged (X : C.Ob) (r : ℝ) : C.Ob
  enter (X : C.Ob) (r : ℝ) : C.Arr
  enter_on (X r) : enter X r :ₒ X ⟶ tagged X r
  enter_iso (X r) : (enter X r).Iso
  apart (X Y : C.Ob) {r s : ℝ} : r ≠ s → (tagged X r).Apart (tagged Y s)

variable [C.Tensor] [C.Tag]

def Ob.tag (X : C.Ob) (r : ℝ) : C.Ob := Tag.tagged X r
def Ob.enter (X : C.Ob) (r : ℝ) : C.Arr := Tag.enter X r

end OAI.NumberTheory.BSD.RADCOM.Sheet
