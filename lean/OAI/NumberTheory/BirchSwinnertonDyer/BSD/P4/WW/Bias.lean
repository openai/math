module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Exp

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

variable {I J : Type}
variable (x y : Wrd I) (k k' : Letter → ℝ) (l m : I → Leg) (i : I)

/-- Signed margin/mean contribution of word occurrences and legs together. -/
def bias : I → ℝ :=
  fun i => x.margin k i + Leg.charge (l i)

theorem bias_apply : x.bias k l i = x.margin k i + Leg.charge (l i) := rfl

@[simp] theorem bias_zero : x.bias k 0 = x.margin k := by
  ext; simp [bias]

theorem bias_base (s : Shape) : (base s).bias k l = fun i => Leg.charge (l i) := by
  ext; simp [bias]

theorem bias_one : (1 : Wrd I).bias k l = fun i => Leg.charge (l i) := bias_base ..

theorem bias_mul : (x*y).bias k (l+m) = x.bias k l + y.bias k m := by
  ext; simp only [bias,margin_mul, Pi.add_apply,map_add]
  rw [add_add_add_comm]

theorem bias_add : x.bias k (l+m) i = x.bias k l i + Leg.charge (m i) := by simp [bias,add_assoc]

theorem bias_neg : x.bias (fun a => -k a) (-l) = -x.bias k l := by
  ext; simp [bias,margin_neg, add_comm]

theorem bias_reaxis (e : I ↪ J) (l : J → Leg) :
    (x.reaxis e).bias k l (e i) = x.bias k (l ∘ e) i := by
  simp [bias, margin_reaxis _ x i e.injective]

variable {k k' l m}

theorem bias_mono (h : x.All fun a _ => k a ≤ k' a) (hl : l ≤ m) :
    x.bias k l ≤ x.bias k' m :=
  fun i => add_le_add (x.margin_mono i h) (Leg.charge_strictMono.monotone (hl i))

theorem bias_bound (h : x.All fun a _ => k a ≤ k' a) :
    x.bias k l i ≤ x.margin k' i + (l i).fee :=
  add_le_add (x.margin_mono i h) ((le_abs_self _).trans (Leg.abs_charge_le _))

theorem neg_bias_bound (h : x.All fun a _ => -k a ≤ k' a) :
    -(x.bias k l i) ≤ x.margin k' i + (l i).fee := by
  simpa only [bias_neg, Pi.neg_apply, Leg.fee_neg] using
    bias_bound (k := fun a => -k a) (l := -l) x i h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
