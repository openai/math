module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.CapAt
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Tape
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

public section
namespace OAI.NumberTheory.BSD.RADCOM
open scoped Profile

namespace Rotor
variable {W : Coh} {G : QGroup}

structure RectangleSpec (R : Rotor W G) : Prop where
  clear_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj*S.obj) (T.diag S P)
  increment {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    T.diag S P ⊓ (T.ker M * S.ker N) ≤ T.rect S (M+F) (N+H)
  /-- Reverse cutter rule: intersecting the thin rectangle with the
  diagonal at a smaller profile is free at the indicated width. -/
  cutter {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (h : Q ≪ₚ P) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T S : Kernel W G}, T.Normal R → S.Input R →
      ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ → ∀ z : Z G,
        let U := T.rect S (E.rt z) (P.rt z)
        W.capAt z.R (T.obj*S.obj) (U ⊓ T.diag S Q) E.comass =
          W.capAt z.R (T.obj*S.obj) U E.comass

end Rotor

namespace C08

class RectangleTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.RectangleSpec

end C08

variable [C08.RectangleTheory] {W : Coh} [W.Core] [W.Scaled] {G : QGroup}

theorem Rotor.rectangle_spec (R : Rotor W G) [R.Law] [R.HasTapes] :
    R.RectangleSpec :=
  C08.RectangleTheory.spec R

namespace Kernel.Input

variable {R : Rotor W G} [R.Law] [R.HasTapes] {T S : Kernel W G}

theorem clear_diag (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj*S.obj) (T.diag S P) :=
  R.rectangle_spec.clear_diag hT hS P

theorem increment (hT : T.Input R) (hS : S.Input R)
    {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    T.diag S P ⊓ (T.ker M * S.ker N) ≤ T.rect S (M+F) (N+H) :=
  R.rectangle_spec.increment hT hS h M N

end Kernel.Input
end OAI.NumberTheory.BSD.RADCOM
