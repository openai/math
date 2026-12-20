module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

namespace Rotor

variable {W : Coh} {G : QGroup}

/-- Properties of the universal price, and symmetry behind them. -/
structure PriceSpec (R : Rotor W G) : Prop where
  /-- Two-tape symmetry: normalized length is symmetric by reversing.
  Written here without denominators. -/
  len_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P : Profile G} (hP : P.Lsc) :
    len (T.diag S P) = T.ρ * W.cap S.obj (S.ker P) T.width
  /-- Universality. -/
  cost {T : Kernel W G} (hT : T.Input R) {P : Profile G} (hP : P.Lsc)
      {w : ℝ} (hw : T.width = max w 0) :
    T.cost P = R.price.cost w P
  basic : R.price.Basic
  lsc (w : ℝ) : LowerSemicontinuous (R.price.cost w)

end Rotor

namespace C08

class PriceTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [R.HasTapes] : R.PriceSpec

end C08

section
variable [C08.PriceTheory] {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
variable {R : Rotor W G} [R.Law] [R.HasTapes]

theorem Rotor.price_spec (R : Rotor W G) [R.Law] [R.HasTapes] : R.PriceSpec :=
  C08.PriceTheory.spec R

instance Rotor.price_basic : R.price.Basic := R.price_spec.basic

namespace Kernel.Input

variable {T : Kernel W G} {P : Profile G}

theorem cost_eq_of_width (hT : T.Input R) (hP : P.Lsc)
    {w : ℝ} (hw : T.width = max w 0) :
    T.cost P = R.price.cost w P :=
  R.price_spec.cost hT hP hw

theorem cost_eq (hT : T.Input R) (hP : P.Lsc) :
    T.cost P = R.price.cost T.width P :=
  hT.cost_eq_of_width hP (max_eq_left hT.width_nonneg).symm

theorem reg (hT : T.Input R) (hP : R.price.Regular P) :
    W.Reg T.obj (T.ker P) := by
  rw [← T.cost_ne_top, hT.cost_eq hP.lsc]
  exact hP.finite _

theorem regular (hT : T.Input R) (hP : P.Lsc) (hw : P.mass < T.width)
    (h : W.Reg T.obj (T.ker P)) : R.price.Regular P :=
  KernelPrice.Basic.regular hP hw (by rw [← hT.cost_eq hP, T.cost_ne_top]; exact h)

theorem len_diag (hT : T.Input R) {S : Kernel W G} (hS : S.Input R) (hP : P.Lsc) :
    len (T.diag S P) = T.ρ * W.cap S.obj (S.ker P) T.width :=
  R.price_spec.len_diag hT hS hP

end Kernel.Input
end
end OAI.NumberTheory.BSD.RADCOM
