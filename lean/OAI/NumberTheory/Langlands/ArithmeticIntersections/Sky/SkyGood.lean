module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-! # Basic properties of skylike geometries -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN Lab
variable {K : LabelKit} {R : Arith}

/-- The entropy assumptions we impose at the `Sky` level. Further
properties will apply to the Gaussian realizations of these skies. -/
class Good (N : Sky K R) : Prop where
  good_world {V : Type} (f : V → R.Place)
    (hc : Pairwise (fun v w => (f v).Coprime (f w))) : GoodWorld (N.world f)
  evalGood (v) : EvalGood (N.loc v) v.law N.fiber N.reg N.eval
  reg_sun (v) {A} (x : State N.gen A) : N.reg (N.sun v x)
  eval_sun {v : R.Place} (ω : v.Eval) {A} (x : State N.gen A) :
    N.eval ω (N.sun v x) = N.fiberSun ω x
  dense_finite (A) : Dense {x : State N.gen A | N.height x < ⊤}
  /-- Specialization to any one place detects states, by recession. -/
  detect (v : R.Place) {A} {x y : State N.gen A} :
    (∀ t : ℝ, 0 < t → N.sun v (dilate t x) = N.sun v (dilate t y)) → x = y

variable (N : Sky K R) [N.Good]

theorem evalGood (v) : EvalGood (N.loc v) v.law N.fiber N.reg N.eval := Good.evalGood v

instance (v : R.Place) : Split (N.loc v) := (N.evalGood v).split_base
instance (v : R.Place) : Control (N.loc v) := (N.evalGood v).control_base
instance {v : R.Place} (ω : v.Eval) : Split (N.fiber ω) := (N.evalGood v).split_fiber ω
instance {v : R.Place} (ω : v.Eval) : Control (N.fiber ω) := (N.evalGood v).control_fiber ω

theorem good_world {V : Type} (f : V → R.Place)
    (hc : Pairwise (fun v w => (f v).Coprime (f w))) :
    GoodWorld (N.world f) := Good.good_world f hc

instance {V : Type} [Subsingleton V] (f : V → R.Place) : GoodWorld (N.world f) :=
  N.good_world f (fun _ _ h => (h (Subsingleton.elim ..)).elim)

instance : IsCone N.gen := WorldLaw.cone (W := N.world Empty.elim)
instance : Split N.gen := GoodWorld.splitGen (W := N.world Empty.elim)
instance : Control N.gen := GoodWorld.controlGen (W := N.world Empty.elim)

theorem detect (v : R.Place) {A} {x y : State N.gen A}
    (h : ∀ t : ℝ, 0 < t → N.sun v (dilate t x) = N.sun v (dilate t y)) :
    x = y :=
  Good.detect v h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
