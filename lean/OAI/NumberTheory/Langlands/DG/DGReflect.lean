module

public import OAI.NumberTheory.Langlands.DG.Component
import OAI.NumberTheory.Langlands.DG.Cell.Reflect
import OAI.NumberTheory.Langlands.DG.Cell.SingleLin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Lifting of componentwise universal arrows for strict functors.
-/

open CategoryTheory

namespace Strict

variable {K : Shape} {C : DGCat} {D : DGCat} (F : Strict C D)

/-- The arrow exhibits `Y` as a reflection (universal arrow from X). -/
def Reflects {X : D.Obj} {Y : C.Obj} (u : X ⟶ F.obj Y) : Prop :=
  ∀ Z, Function.Bijective (fun f : Y ⟶ Z => u ≫ F.h.map f)

/-- The arrow exhibits `Y` as a coreflection (universal arrow to X). -/
def Coreflects {X : D.Obj} {Y : C.Obj} (u : F.obj Y ⟶ X) : Prop :=
  ∀ Z, Function.Bijective (fun f : Z ⟶ Y => F.h.map f ≫ u)

variable [Stable C]

/-- Objectwise reflections assemble into a universal arrow of diagrams. -/
theorem exists_reflect (X : Diag K D) (Y : K.Obj → C.Obj)
    (u : ∀ i, X.ob i ⟶ F.obj (Y i))
    (h : ∀ i, F.Reflects (u i)) :
    ∃ (y : Diag K C) (η : X ⟶ (F.post K).obj y),
      y.ob = Y ∧ ∀ i, atV η i ≍ u i :=
  Cell.exists_reflect F X Y u h

theorem reflects {X : Diag K D} {Y : Diag K C}
    (η : X ⟶ (F.post K).obj Y)
    (h : ∀ i, F.Reflects (Y := Y.ob i) (atV η i)) :
    (F.post K).Reflects η :=
  Cell.reflects F η h

/-- Dual lifting theorem for coreflections. -/
theorem exists_coreflect (X : Diag K D) (Y : K.Obj → C.Obj)
    (u : ∀ i, F.obj (Y i) ⟶ X.ob i)
    (h : ∀ i, F.Coreflects (u i)) :
    ∃ (y : Diag K C) (η : (F.post K).obj y ⟶ X),
      y.ob = Y ∧ ∀ i, atV η i ≍ u i :=
  Cell.exists_coreflect F X Y u h

theorem coreflects {X : Diag K D} {Y : Diag K C}
    (η : (F.post K).obj Y ⟶ X)
    (h : ∀ i, F.Coreflects (Y := Y.ob i) (atV η i)) :
    (F.post K).Coreflects η :=
  Cell.coreflects F η h

end Strict

theorem Diag.orthogonal {K : Shape} {D : DGCat} (X Y : Diag K D)
    (h : ∀ i j n, Subsingleton ((D.hom (X.ob i) (Y.ob j)).H n)) (n : ℤ) :
    Subsingleton (((K ⤇ D).hom X Y).H n) :=
  Cell.orthogonal X Y h n

end OAI.NumberTheory.Langlands.DG
