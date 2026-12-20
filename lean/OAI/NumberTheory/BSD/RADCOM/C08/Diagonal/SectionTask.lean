module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.GammaDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} {G : QGroup}

structure Rotor.SectionDiag (R : Rotor W G) : Prop where
  Γ_ker {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P : Profile G} (hP : P.Lsc) :
    T.Γ R S.obj (S.ker P) = T.diag S P
  cap_masked {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {A X} (hX : R.action.Core A X) {P : Profile G} (hP : P.Lsc) :
    S.ρ * W.cap (T.obj * A) (T.masked R A X P) S.width =
      T.ρ * W.cap (S.obj * A) (S.ker P.rev * X) T.width
  lower {A X} (hX : R.action.Code A X)
      {P : Profile G} (hP : R.price.Regular P)
      {β : ℝ} (hβ : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop,
        ↑(w * P.comass + β - ε : ℝ) ≤ R.price.cost w P)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, ∀ ⦃T : Kernel W G⦄, T.Input R → w ≤ T.width →
      T.ρ * ((T.width * P.comass + β) * len X + P.comass * W.deg A X - ε) ≤
        -W.deg (T.obj * A) (T.masked R A X P)

namespace C08

class SectionDiagTheory : Prop where
  section_diag {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionDiag

end C08

theorem Rotor.section_diag [C08.SectionDiagTheory] [W.Core] [W.Scaled]
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionDiag :=
  C08.SectionDiagTheory.section_diag R

end OAI.NumberTheory.BSD.RADCOM
