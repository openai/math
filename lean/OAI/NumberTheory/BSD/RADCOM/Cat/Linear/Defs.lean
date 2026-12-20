module
public import Mathlib.Algebra.Field.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Linear sheets and maps

`C.Linear K` exhibits a field acting on the sheet via
cut-preserving natural endomorphisms of the identity (its center).
`C.Compatible K` says this linearity is compatible with a tensor
structure, equivalently it comes from an action on the tensor unit.

For actions by more general rings, use the ring `C.Center` explicitly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

universe u v

/-- Natural endomorphisms of the identity respecting cut structure. -/
structure Center (C : Sheet) where
  app : C.Ob → C.Arr
  on (X) : app X :ₒ X ⟶ X
  natural (f : C.Arr) : f ⊚ app f.src = app f.tgt ⊚ f
  stable (X U) : U ≤ X.full → (app X).map U ≤ U

class Linear (C : Sheet) (K : Type u) [Field K] where
  scalar : K → C.Center
  add (X a b) : (scalar (a + b)).app X = (scalar a).app X + (scalar b).app X
  mul (X a b) : (scalar (a * b)).app X = (scalar a).app X ⊚ (scalar b).app X
  one (X) : (scalar 1).app X = X.id

variable {C D : Sheet} {K : Type u} [Field K]

def Ob.sca [C.Linear K] (X : C.Ob) (a : K) : C.Arr :=
  (Linear.scalar a).app X

instance [C.Linear K] : SMul K C.Arr :=
  ⟨fun a f => f.tgt.sca a ⊚ f⟩

class Compatible (C : Sheet) (K : Type u) [Field K] [C.Tensor] [C.Linear K] : Prop where
  tensor (X Y : C.Ob) (a : K) : (X * Y).sca a = X.sca a * Y.id

class Map.Linear (F : C.Map D) (K : Type u) [Field K] [C.Linear K] [D.Linear K] : Prop where
  sca (X) : F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca a

/-- Semilinearity over a specified ring map (explicit, not a class). -/
def Map.SemiLinear (F : C.Map D) {L : Type v} [Field L] [C.Linear K] [D.Linear L]
    (σ : K →+* L) : Prop :=
  ∀ X, F.Dom X → ∀ a : K, F.arr (X.sca a) = (F.ob X).sca (σ a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
