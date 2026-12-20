module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Relates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder OAI.NumberTheory.HeckeWeil.AR Sheet
variable {S : Studio} (P : Carpet S)
  {C D : Sheet}

/-- The display preserves tensoring. -/
structure Realizes (F : P.toSeed.Display C) [C.Tensor] [C.Rectangle] : Prop where
  obj_one : F.obj 1 = 1
  obj_mul (A B) : F.obj (A * B) = F.obj A * F.obj B
  arr_braid (A B) : F.arr (S.braid A B) = (F.obj A).swap (F.obj B)
  arr_tensor {A B C D} (f : S.Hom A B) (g : S.Hom C D) :
    F.arr (S.tensor f g) = F.arr f * F.arr g
  cut_right {A} (x : P.Cut A) (B) :
    F.cut (P.right x B) = F.cut x * (F.obj B).full

def PreservesLen (F : P.toSeed.Display C) [C.Length] : Prop :=
  ∀ ⦃A⦄ (x : P.Cut A), len (F.cut x) = len x

/-- Generic sheet on the symbols; no quotient objects adjoined yet. -/
def HasSimulation : Prop :=
  ∃ (C : Sheet) (_ : C.Tensor) (_ : C.Rectangle) (_ : C.Length)
    (F : P.toSeed.Display C),
    C.PureRects ∧ C.Complete ∧ C.ProductLength ∧
    F.Simulation ∧ F.obj S.zero = 0 ∧ P.Realizes F ∧ P.PreservesLen F

/-- Forcing tensor-compatible PP functors to other displays.
If `G` has strict biproducts, use `Relates.strictAdd` too. -/
def Universal : Prop :=
  ∀ {C D : Sheet}
    [C.Tensor] [C.Rectangle] [C.PureRects] [D.Tensor] [D.Rectangle] [D.PureRects]
    (F : P.toSeed.Display C) (G : P.toSeed.Display D),
    F.Simulation → P.Realizes F → P.Realizes G →
      ∃ (H : C.Map D) (_ : H.PP) (_ : H.Sym),
        H.Total ∧ H.StrictMul ∧ H.Rect ∧ F.Relates G H

class SimulationTheory : Prop where
  simulation {S : Studio} (P : Carpet S) : P.Pure → P.HasSimulation
  universal {S : Studio} (P : Carpet S) : P.Universal

theorem preservesLen_map
    [C.Length] [D.Length]
    {F : P.toSeed.Display C} {G : P.toSeed.Display D} {H : C.Map D} [H.PP]
    (h : F.Relates G H) (f : F.Simulation)
    (hf : P.PreservesLen F) (hg : P.PreservesLen G) :
    H.LengthPreserving where
  len_cut {X U} _ hu := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨x,rfl⟩ := f.cut_surj hu
    rw [h.cut, hf, hg]

end OAI.NumberTheory.BSD.RADCOM.Carpet
