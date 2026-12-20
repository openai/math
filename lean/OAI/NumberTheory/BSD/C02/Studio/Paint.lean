module

public import OAI.NumberTheory.BSD.C02.Studio.Panel
public import OAI.NumberTheory.BSD.C02.Weight

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open MeasureTheory

universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K} {S : Type} {C : Catalog S}

structure Paint (P : Panel a C) where
  Gen : ∀ {R A}, P.T R A → Prop
  Good : ∀ {R A}, P.T R A → Prop
  v : ∀ {R A}, P.T R A → ℝ

namespace Paint

variable {P : Panel a C}

/-- Closed under operations on rows and layouts. -/
structure Stable (p : ∀ {R A}, P.T R A → Prop) : Prop where
  o (R A) : p (P.o R A)
  act {R A B} (g : Change a A B) {x : P.T R A} : p x → p (P.act g x)
  via {R S A} (r : Rack.Iso R S) {x : P.T R A} : p x → p (P.via r x)
  ten {R S A B} {x : P.T R A} {y : P.T S B} : p x → p y → p (P.ten x y)
  sum {R A B} (m : Row.Match a.U A B) {x : P.T R A} {y : P.T R B} :
    p x → p y → p (P.sum x y)

variable [CharZero K] [a.Air]

class Valid (N : Paint P) : Prop where
  stbGen : Stable N.Gen
  stbGood : Stable N.Good
  good_of_gen {R A} {x : P.T R A} : N.Gen x → N.Good x
  good_fst {R A B} (m : Row.Match a.U A B) {x : P.T R (A+B)} (h : N.Good x) :
    N.Good (P.post (Mat.fst a A B) x)

  tail {R A} {x y : P.T R A} (hx : N.Gen x) (hy : N.Gen y) :
    IntegrableOn (fun t : ℝ => N.v (x ⊔ P.shift y (-t)) - N.v x) (Set.Ioi 0)
  v_o (R A) : N.v (P.o R A) = 0
  v_mono {R A} {x y : P.T R A} (hx : N.Good x) (hy : N.Good y) :
    x ≤ y → N.v x ≤ N.v y
  v_shift {R A} {x : P.T R A} (hx : N.Good x) (s : ℝ) :
    N.v (P.shift x s) = N.v x + s
  v_act {R A B} (g : Change a A B) {x : P.T R A} (hx : N.Good x) :
    N.v (P.act g x) = N.v x + N.v (P.act g (P.o R A))
  v_via {R S A} (r : Rack.Iso R S) {x : P.T R A} (hx : N.Good x) :
    N.v (P.via r x) = N.v x
  v_ten {R S A B} {x : P.T R A} {y : P.T S B} (hx : N.Good x) (hy : N.Good y) :
    N.v (P.ten x y) = N.v x + N.v y
  v_sum {R A B} (m : Row.Match a.U A B)
      {x : P.T R A} {y : P.T R B} (hx : N.Good x) (hy : N.Good y) :
    Row.wt a.U (A+B) * N.v (P.sum x y) = Row.wt a.U A * N.v x + Row.wt a.U B * N.v y
  face {R A B} (m : Row.Match a.U A B)
      {x : P.T R A} {z : P.T R (A+B)} (hx : N.Good x) (hz : N.Good z)
      (h : P.post (Mat.inl a A B) x ≤ z) :
    Row.wt a.U A * N.v x + Row.wt a.U B * N.v (P.post (Mat.snd a A B) z)
      ≤ Row.wt a.U (A+B) * N.v z

end Paint
end OAI.NumberTheory.BSD.C02
