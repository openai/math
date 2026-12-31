module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.ED.Mix.Forecast
import OAI.NumberTheory.Langlands.ED.Mix.ShiftCarry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-! # Untwisting patch budgets -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve Arith

variable {R : Arith}

private theorem dheq {X Y : R.Bundle} (h : X = Y)
    {x : X.Cut} {y : Y.Cut} (k : HEq x y) : X.d x = Y.d y := by
  cases h; cases k; rfl

private theorem shift (v : Place R) (r : ℝ) (A B C : R.Bundle)
    (x : ((A.tensor B).tensor C).Cut) :
    (((A.shift v (r / v.weight)).tensor B).tensor C).d x =
      ((A.tensor B).tensor C).d x + ↑(R.rank x.obj * r) := by
  rw [← Bundle.d_form]
  erw [← Bundle.tensor_form, ← Bundle.tensor_form, ← Bundle.shift_form, Form.shift_tensor,
    Form.shift_tensor, Bundle.tensor_form A B, Bundle.tensor_form (A.tensor B) C, Bundle.shift_form,
    Bundle.d_form, Bundle.d_shift, mul_div_cancel₀ r v.weight_pos.ne']

section
variable {R₀ R₁ : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R₀.B} {H : TFun W R₁.B} {J : TFun W R.B}
  {a : AddMap R₀ R₁} {b : AddMap R₁ R}
  {A : a.Mover F H} {B : b.Mover H J} (X : Cylinder F J)
  (v : Place R) (r : ℝ)

local notation "Y" => X.patch (A.seq B)
local notation "Z" => X.patch (A.seq (B.seq (v.shiftMover (r / v.weight) J)))

private theorem marker : (Z).u = (Y).u := by
  simp only [Cylinder.patch]
  erw [carry_seq, carry_seq, carry_shift, carry_seq]

private theorem rate (x : (Y).V.Cut) :
    (Z).V.d x = (Y).V.d x + ↑(R.rank x.obj * r) := by
  let C := (a.seq b).bundle X.X
  let D := J.bundle X.P
  refine Eq.trans ?_ (shift v r C D X.Y x)
  have e : (a.seq (b.seq (v.addShift (r / v.weight)))).bundle X.X = C.shift v (r / v.weight) := by
    simp only [C, AddMap.seq_bundle, v.addShift_bundle]
  exact dheq (congrArg (fun U => (U.tensor D).tensor X.Y) e) .rfl

private theorem untwist {n u d} (h : (Z).Budget n u d) :
    (Y).Budget (n + r) u (d - u * r) := by
  constructor
  · unfold Patch.rank
    erw [← marker X v r]
    exact h.rank
  · have k := Bundle.d_ne_bot.mpr h.rat
    erw [rate, marker] at k
    exact Bundle.d_ne_bot.mp (EReal.add_ne_bot_iff.mp k).1
  · intro x hx
    have k := h.sub x (hx.trans_eq (marker ..).symm)
    erw [rate, ← EReal.le_sub_iff_add_le, ← EReal.coe_sub] at k
    · refine k.trans (EReal.coe_le_coe (le_of_eq ?_))
      ring!
    · exact Or.inl (EReal.coe_ne_bot _)
    · exact Or.inl (EReal.coe_ne_top _)

end

variable {G : Type} [Group G] [TopologicalSpace G]
  {P : PrimePlaces R} [R.NeutralTensor]
  {m : PrimeMotion P G} {close : Bool} (X : Pool m.D close)
  (v : Place R) (c : ℝ) (z : TimeGroup G)

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem twisted_price (g : Profile G) {V : Patch R} {n p r : ℝ}
    (h : Forecast.Cost g 1 (r + c * g.moment) (fun z => n + z.scale * c) p
      (fun z => X.patch (viaMover _ _ z)) V)
    {u : ℝ} {f : TimeGroup G → ℝ} (hu : 0 ≤ u) (hf : Continuous f)
    (k : ∀ z ∈ tsupport g, (X.patch (m.movedMover close v c z)).Budget n u (f z)) :
    V.rank ≤ g.mass * u ∧ V.d ≤ ↑(u*r + income g f + p*(g.mass*u - V.rank)) := by
  have co : Continuous (fun z : TimeGroup G => u * (z.scale * c)) :=
    continuous_const.mul (TimeGroup.continuous_scale.mul continuous_const)
  have q := h hu (hf.sub co) (fun z hz => untwist X v (z.scale*c) (k z hz))
  erw [one_mul, one_mul, income_sub _ hf co, income_mul, income_mul', income_scale] at q
  rw [show u * (r + c * g.moment) + (income g f - u * (g.moment * c)) =
    u*r + income g f by ring] at q
  exact q

end OAI.NumberTheory.Langlands.ED.Mix
