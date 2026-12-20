module

public import OAI.NumberTheory.BSD.Cat.LinkPre
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.Cat.TensorBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj

abbrev Padder (C : Stage) : Bool → Type 2
  | false => PUnit
  | true => { S : C.Obj // S.vol = 1 }

namespace Padder
variable {C : Stage} [C.Tensor]
variable {b : Bool}

/-- Pad (`true`: tensor on right with the spectator; `false`: identity). -/
@[implicit_reducible]
def functor : ∀ {b : Bool}, Padder C b → AddFun C C
  | false, _ => .id _
  | true, p => p.1.tensRight

instance [C.TensorFlat] (p : Padder C b) : (functor p).Exact := by
  cases b
  · exact inferInstanceAs (AddFun.id C).Exact
  · exact inferInstanceAs p.1.tensRight.Exact

instance [C.TensorVol] (p : Padder C b) : (functor p).Vol where
  vol_obj X := by
    cases b
    · exact rfl
    · change (X ⊗ₒ p.1).vol = _
      rw [TensorVol.vol_tens, p.2, mul_one]

lemma linear {K : Type*} [Semiring K] (p : Padder C b) (k : C.KLin K) :
    p.functor.Linear k.toScalars k.toScalars := by
  cases b
  · exact AddFun.Linear.id
  · exact k.tensRight_linear _

abbrev tens [C.TensorVol] : ∀ {b}, Padder C b → Padder C b → Padder C b
  | false, _, _ => ⟨⟩
  | true, p, q => ⟨p.1 ⊗ₒ q.1, by rw [TensorVol.vol_tens, p.2, q.2, mul_one]⟩

end Padder
end OAI.NumberTheory.BSD.C11

/-!
## Tensoring with padding

Arrows act along a link for "padding followed by a functor".
At times we want to peel off the padding to work directly
with a link for that functor (`padRaw`). The tensor of such
links needs the middle-four interchange, when padding.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open Obj BSD.C11
variable {C D : Stage} [C.Tensor]
variable {b : Bool} {p q : Padder C b}
variable {F : AddFun C D}
variable {X Y : C.Obj} {x y : D.Obj}

def padRaw (l : (F.comp p.functor).Link X x) : F.Link (p.functor.obj X) x :=
  ⟨l.iso⟩

variable [D.Tensor] [F.Monoidal] [C.TensorVol]

def padTens : ∀ {b} {p q : Padder C b},
    (F.comp p.functor).Link X x → (F.comp q.functor).Link Y y →
      (F.comp (p.tens q).functor).Link (X ⊗ₒ Y) (x ⊗ₒ y)
  | false, _, _, l, m => l.padRaw.tens m.padRaw
  | true, p, q, l, m =>
    ⟨((l.padRaw.tens m.padRaw).pre (interchange X Y p.1 q.1)).iso⟩

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
