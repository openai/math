module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs

/-!
# Strictification on disjoint block widths

We will use the normalization to make horizontal matrix realizations
strictly tensorial (including after maps of arithmetic systems).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

structure WidthBlocks (C : Sheet) where
  obj : HMat ℕ → C.Ob
  join : HMat ℕ → HMat ℕ → C.Arr
  unit : C.Arr

namespace WidthBlocks

def Whole (A : HMat ℕ) : Prop :=
  ∀ ⦃s t B D⦄, HMat.PD B s → HMat.PD D t → Disjoint s t → B + D = A → s = ∅ ∨ t = ∅

variable {C : Sheet} (P : WidthBlocks C) [C.Tensor]

structure Laws : Prop where
  unit_on : P.unit :ₒ 1 ⟶ P.obj 0
  unit_iso : P.unit.Iso
  join_on {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    P.join A B :ₒ (P.obj A * P.obj B) ⟶ P.obj (A + B)
  join_iso {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t → (P.join A B).Iso
  left_unit {s A} : HMat.PD A s →
    P.join 0 A ⊚ P.unit * (P.obj A).id = (P.obj A).id
  swap {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    P.join B A ⊚ (P.obj A).swap (P.obj B) = P.join A B
  assoc {s t u A B D} : HMat.PD A s → HMat.PD B t → HMat.PD D u →
    Disjoint s t → Disjoint s u → Disjoint t u →
    P.join (A+B) D ⊚ P.join A B * (P.obj D).id =
      P.join A (B+D) ⊚ (P.obj A).id * P.join B D

variable [C.Tag]

/-- The defining equations of the normalizer. -/
structure Normal (e : HMat ℕ → C.Arr) : Prop where
  unit : e 0 ⊚ P.unit = 1
  join {s t A B} : HMat.PD A s → HMat.PD B t → Disjoint s t →
    e (A + B) ⊚ P.join A B = e A * e B
  whole {s A} : HMat.PD A s → (h : s.Nonempty) → Whole A →
    e A = (P.obj A).enter ↑(s.min' h)
  src {s A} : HMat.PD A s → (e A).src = P.obj A

noncomputable def normalizer : HMat ℕ → C.Arr :=
  have : Nonempty C.Arr := ⟨1⟩
  Classical.epsilon P.Normal

end WidthBlocks
end OAI.NumberTheory.BSD.RADCOM
