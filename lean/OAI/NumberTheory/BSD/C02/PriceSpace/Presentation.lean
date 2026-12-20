module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR MeasureTheory

universe u
variable {I : Type u} {K S : Type} [Field K]
variable {a : Atmos I K} {C : Catalog S} {P : Panel a C}
variable [CharZero K] [a.Air]

namespace WOps

/-- Product of copies of ℝ indexed by all points. -/
abbrev Eval (W : WOps a C) := ∀ R A, W R A → ℝ

variable {W : WOps a C}

abbrev Eval.v (e : W.Eval) {R : Rack C} {A : Row I} (x : W R A) := e R A x

structure Law (e : W.Eval) : Prop where
  mono {R A} : Monotone (e R A)
  zero (R A) : e.v (0 : W R A) = 0
  shift {R A} (x : W R A) (t : ℝ) : e.v (shift x t) = e.v x + t
  act {R A B} (g : Change a A B) (x : W R A) :
    e.v (W.act g x) = e.v x + e.v (W.act g (0 : W R A))
  via {R T A} (p : Rack.Iso R T) (x : W R A) : e.v (W.via p x) = e.v x
  grade_wt {R A B} (h : Row.Match a.U A B) (x : W R (A+B)) :
    Row.wt a.U (A+B) * e.v x =
      Row.wt a.U A * e.v (W.pr h x) + Row.wt a.U B * e.v (W.res h x)

end WOps

structure Paint.Presentation (p : Paint P) (W : WOps a C) extends p.Readout W where
  init : W.Eval
  law : WOps.Law init
  central {R T A B} {x : P.T R A} (hx : p.Gen x) (y : W T B) :
    W.swap (W.ten y (rep x)) = W.ten (rep x) y
  calib {R A B} (h : Row.Match a.U A B) {x : P.T R (A+B)} (hx : p.Gen x) :
    init.v (W.pr h (rep x)) = p.v (P.post (Mat.fst a A B) x)
  normal {R A} (z : W R A) :
    ∃ (E D : Row I) (h : Row.Match a.U E A) (k : Row.Match a.U (E+A) D)
      (x : P.T R (E+A+D)), p.Gen x ∧ z = W.res h (W.pr k (rep x))

class PresentationAPI : Prop where
  exists_presentation {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C : Catalog S}
    [CharZero K] [a.Air] {P : Panel a C} (p : Paint P) [p.Valid] :
    ∃ W : WOps a C, WAlgebra W ∧ Nonempty (p.Presentation W)

end OAI.NumberTheory.BSD.C02
