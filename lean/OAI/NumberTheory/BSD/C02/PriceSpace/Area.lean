module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Orbit
public import OAI.NumberTheory.HeckeWeil.AR.Escape
import OAI.NumberTheory.HeckeWeil.AR.Revaluation

/-!
# Area completion

We use the revaluation completion of `OAI.NumberTheory.HeckeWeil.AR.Revaluation`
with integrable calls to the origin in place of cappedness.
Then apply this to the valuations in the orbit closure, checking
integrability by grading. Also prove the corresponding metric laws,
including commutation modulo zero for a tensor-additive valuation.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.C02

/-! ### Completion for integrable calls -/

namespace AreaCompletion
open HeckeWeil.AR.ELat HeckeWeil.AR.Revaluation
open scoped ENNReal

universe u
variable {X : Type u} [ShiftLat X]
variable {Y : Type u} [ShiftLat Y] [MetricSpace Y] [IsD1 Y]

attribute [local instance] extendedAPI instELat instFull

private theorem near {f : X → Y} (hf : PoolHom f) {x y : X}
    (hx : IntegrableOn (call x y) (Set.Ioi 0)) (hy : IntegrableOn (call y x) (Set.Ioi 0)) :
    eD (f x) (f y) < ⊤ := by
  have price (x y : X) (t) : call (f x) (f y) t = call x y t := by
    rw [call, ← hf.shift, gap, ← hf.inf, hf.len, hf.len]
    rfl
  have eq : (fun t => eCall (f x) (f y) t + eCall (f y) (f x) t) =
      fun t => ENNReal.ofReal (call x y t + call y x t) := by
    funext t
    rw [ENNReal.ofReal_add (call_nonneg ..) (call_nonneg ..), ← price x y, ← price y x]
    rfl
  rw [eD, eDsq, eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (by norm_num)
      (Integrable.lintegral_lt_top (hx.integrable.add hy.integrable))).ne

-- Adapted from HW.AR.Revaluation.exists_bt and of_d1.
theorem exists_bt (tail : ∀ x : X,
    IntegrableOn (call x 0) (Set.Ioi 0) ∧ IntegrableOn (call 0 x) (Set.Ioi 0)) :
    ∃ (B : Type u) (_ : BT B) (g : X → B), PoolHom g ∧ DenseRange g := by
  obtain ⟨Y, _, _, _, _, f, hf, hd⟩ := d1_exists X
  have part (x : X) : eD (f x) 0 < ⊤ := by
    rw [← hf.zero]
    exact near hf (tail x).1 (tail x).2
  let g (x : X) : Part (0 : Y) := ⟨f x, part x⟩
  have h : PoolHom g :=
    { zero := ELat.Part.ext (hf.zero.trans Part.val_zero.symm)
      inf := fun x y => ELat.Part.ext ((hf.inf ..).trans (Part.val_inf (g x) (g y)).symm)
      sup := fun x y => ELat.Part.ext ((hf.sup ..).trans (Part.val_sup (g x) (g y)).symm)
      len := fun _ => (len_of_val _).symm.trans (hf.len _)
      shift := fun x s => ELat.Part.ext ((hf.shift ..).trans (Part.val_shift (g x) s).symm) }
  refine ⟨_, inferInstance, g, h, dense_of_d1 h fun y ε he => ?_⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd y.val) ε he
  exact ⟨x, by rwa [← dist_val, dist_comm]⟩

end AreaCompletion
end OAI.NumberTheory.BSD.C02

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S} {P : Panel a c}
variable {p : Paint P} {W : WOps a c} {d : p.Presentation W}
variable {A B C D : Row I} {R T U : Rack c}

namespace WOps

/-! ### Calls and cost on the original lattice -/

namespace Eval

variable (e : W.Eval)

def price (x y : W R A) (t : ℝ) : ℝ := e.v (x ⊔ shift y (-t)) - e.v x

def area (x y : W R A) : ℝ := ∫ t in Set.Ioi 0, e.price x y t

def cost (x y : W R A) : ℝ := 2 * (e.area x y + e.area y x)

def Tail (x y : W R A) : Prop := IntegrableOn (e.price x y) (Set.Ioi 0)

theorem continuous_price (x y : W R A) (t : ℝ) :
    Continuous (fun e : W.Eval => e.price x y t) :=
  (continuous_v _).sub (continuous_v x)

variable {e} {f : W.Eval} {x y : W R A} {x' y' : W T B}

theorem cost_eq (h : e.price x y = f.price x' y') (h' : e.price y x = f.price y' x') :
    e.cost x y = f.cost x' y' := by unfold cost area; rw [h, h']

theorem Tail.area_le (hx : e.Tail x y) (hy : f.Tail x' y')
    (h : ∀ t, e.price x y t ≤ f.price x' y' t) : e.area x y ≤ f.area x' y' :=
  integral_mono hx hy h

end Eval

local notation "w" => Row.prop a.U

namespace Law

variable {e : W.Eval} (he : Law e)
include he

theorem price_nonneg (x y : W R A) (t : ℝ) : 0 ≤ e.price x y t :=
  sub_nonneg.mpr (he.mono le_sup_left)

variable [WAlgebra W]

abbrev shiftLat (R A) : ShiftLat (W R A) where
  len := e.v
  len_mono := he.mono
  len_val x y := (add_comm _ _).trans (he.val x y)
  rate_nonneg := by rw [WAlgebra.rate_one]; exact zero_le_one
  shift_zero := W.shift_zero_alg
  shift_shift := W.shift_shift_alg
  len_zero := he.zero R A
  len_shift x t := by rw [WAlgebra.rate_one, one_mul]; exact he.shift x t
  shift_mono := W.shift_mono_alg
  monotone_shift := W.monotone_shift_alg

theorem call_eq (x y : W R A) : @call _ (he.shiftLat R A) x y = e.price x y := by
  let := he.shiftLat R A
  funext t
  rw [call_left, gap_eq_sup, sup_comm]
  rfl

theorem price_cont (x y : W R A) : Continuous (e.price x y) := by
  let := he.shiftLat R A
  rw [← he.call_eq]
  exact call_cont x y

theorem price_antitone (x y : W R A) : Antitone (e.price x y) := by
  let := he.shiftLat R A
  rw [← he.call_eq]
  exact antitone_call x y

theorem tail_of_le {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) {x y : W R A}
    (h : ∀ t, e.price x y t ≤ f t) : e.Tail x y :=
  hf.integrable.mono' (he.price_cont x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (he.price_nonneg ..)]
      exact h t)

variable (h : Row.Match a.U A B)

theorem price_grade (x y : W R (A+B)) (t : ℝ) :
    w A B * e.price (W.pr h x) (W.pr h y) t +
    w B A * e.price (W.res h x) (W.res h y) t ≤ e.price x y t := by
  unfold Eval.price
  rw [mul_sub, mul_sub, sub_add_sub_comm, ← he.grade, ← W.pr_shift, ← W.res_shift,
      ← W.pr_sup, he.grade h (x ⊔ _)]
  apply sub_le_sub _ le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he.mono
    (sup_le (W.res_mono h le_sup_left) (W.res_mono h le_sup_right))) (Row.prop_pos ..).le)

theorem tail_grade {x y : W R (A+B)} (hx : e.Tail x y) :
    e.Tail (W.pr h x) (W.pr h y) ∧ e.Tail (W.res h x) (W.res h y) := by
  constructor
  · refine he.tail_of_le (Integrable.div_const hx (w A B)) fun t =>
      (le_div_iff₀' (Row.prop_pos ..)).mpr ?_
    exact (le_add_of_nonneg_right (mul_nonneg (Row.prop_pos ..).le
      (he.price_nonneg ..))).trans (he.price_grade h x y t)
  · refine he.tail_of_le (Integrable.div_const hx (w B A)) fun t =>
      (le_div_iff₀' (Row.prop_pos ..)).mpr ?_
    exact (le_add_of_nonneg_left (mul_nonneg (Row.prop_pos ..).le
      (he.price_nonneg ..))).trans (he.price_grade h x y t)

theorem price_sum (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) (t : ℝ) :
    e.price (W.sum h x y) (W.sum h x' y') t =
    w A B * e.price x x' t + w B A * e.price y y' t := by
  unfold Eval.price
  rw [← W.sum_shift, ← W.sum_sup, he.sum, he.sum, mul_sub, mul_sub, sub_add_sub_comm]

theorem price_act (g : Change a A B) (x y : W R A) :
    e.price (W.act g x) (W.act g y) = e.price x y := by
  funext t
  rw [Eval.price, ← W.act_shift, ← W.act_sup, he.act, he.act g x,
      add_sub_add_right_eq_sub, Eval.price]

theorem price_via (i : R.Iso T) (x y : W R A) :
    e.price (W.via i x) (W.via i y) = e.price x y := by
  funext t
  rw [Eval.price, ← W.via_shift, ← WAlgebra.via_sup, he.via, he.via, Eval.price]

theorem price_perm (i : Row.Iso A B) (x y : W R A) :
    e.price (W.perm i x) (W.perm i y) = e.price x y :=
  he.price_act _ _ _

theorem cost_act (g : Change a A B) (x y : W R A) :
    e.cost (W.act g x) (W.act g y) = e.cost x y :=
  Eval.cost_eq (he.price_act g x y) (he.price_act g y x)

theorem cost_via (i : R.Iso T) (x y : W R A) :
    e.cost (W.via i x) (W.via i y) = e.cost x y :=
  Eval.cost_eq (he.price_via i x y) (he.price_via i y x)

theorem cost_perm (i : Row.Iso A B) (x y : W R A) :
    e.cost (W.perm i x) (W.perm i y) = e.cost x y :=
  he.cost_act _ _ _

theorem cost_swap (x y : W (R*T) (A*B)) :
    e.cost (W.swap x) (W.swap y) = e.cost x y := by
  rw [WOps.swap, WOps.swap, he.cost_via, he.cost_perm]

end Law

section
variable [WAlgebra W] (e : W.Eval)

theorem Eval.price_ten (x : W R A) (y z : W T B) :
    e.price (W.ten x y) (W.ten x z) = (e.tr x).price y z := by
  funext t
  rw [Eval.price, Eval.price, Eval.tr_v, Eval.tr_v, ← W.ten_shift,
    ← WAlgebra.ten_sup, sub_sub_sub_cancel_right]

theorem Eval.cost_ten (x : W R A) (y z : W T B) :
    e.cost (W.ten x y) (W.ten x z) = (e.tr x).cost y z :=
  cost_eq (e.price_ten x y z) (e.price_ten x z y)

end

/-! ### Area envelope -/

/-- Dense hull with given length valuation. -/
structure Envelope (e : W.Eval) where
  X : Rack c → Row I → Type (max 1 u)
  [bt : ∀ R A, BT (X R A)]
  ι {R : Rack c} {A : Row I} : W R A → X R A
  dense {R : Rack c} {A : Row I} : DenseRange (@ι R A)
  ι_zero (R : Rack c) (A : Row I) : ι (0 : W R A) = 0
  ι_inf {R : Rack c} {A : Row I} (x y : W R A) : ι (x ⊓ y) = ι x ⊓ ι y
  ι_sup {R : Rack c} {A : Row I} (x y : W R A) : ι (x ⊔ y) = ι x ⊔ ι y
  ι_shift {R : Rack c} {A : Row I} (x : W R A) (s : ℝ) : ι (shift x s) = shift (ι x) s
  len_ι {R : Rack c} {A : Row I} (x : W R A) : len (ι x) = e.v x

attribute [instance] Envelope.bt

namespace Envelope

variable {e : W.Eval} (M : Envelope e)

theorem rate_one (he : Law e) (R A) : rate (M.X R A) = 1 := by
  have h := len_shift (M.ι (0 : W R A)) 1
  rw [← M.ι_shift, M.len_ι, M.len_ι, he.shift, mul_one] at h
  exact add_left_cancel h.symm

theorem mono : Monotone (M.ι (R := R) (A := A)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← M.ι_inf, inf_eq_left.mpr h])

theorem call_ι (x y : W R A) : call (M.ι x) (M.ι y) = e.price x y := by
  funext t
  rw [call_left, gap_eq_sup, sup_comm, ← M.ι_shift, ← M.ι_sup, M.len_ι, M.len_ι, Eval.price]

theorem dist_sq (x y : W R A) : dist (M.ι x) (M.ι y) ^ 2 = e.cost x y := by
  rw [(BT.areaMetric _).dist_sq, M.call_ι, M.call_ι]
  rfl

include M in
theorem tail (x y : W R A) : e.Tail x y := by
  rw [Eval.Tail, ← M.call_ι]
  exact (BT.areaMetric _).integrable _ _

end Envelope

theorem Law.envelope [WAlgebra W] {e : W.Eval} (he : Law e)
    (tail : ∀ {R A} (x : W R A), e.Tail x 0 ∧ e.Tail 0 x) : Nonempty (Envelope e) := by
  let := he.shiftLat
  have H (R A) : ∃ X : Type (max 1 u), ∃ (_ : BT X) (ι : W R A → X), PoolHom ι ∧ DenseRange ι :=
    AreaCompletion.exists_bt fun x => by
      rw [he.call_eq, he.call_eq]
      exact tail x
  choose X bt ι hom dense using H
  exact ⟨{
    X := X
    bt := bt
    ι := ι _ _
    dense := dense _ _
    ι_zero := fun R A => (hom R A).zero
    ι_inf := (hom _ _).inf
    ι_sup := (hom _ _).sup
    ι_shift := (hom _ _).shift
    len_ι := (hom _ _).len
  }⟩

end WOps

namespace Paint.Presentation

open WOps

variable [WAlgebra W] [p.Valid]
variable {e : W.Eval} {x y : P.T R A}

theorem price_init (d : p.Presentation W) (hx : p.Gen x) (hy : p.Gen y) :
    d.init.price (d.rep x) (d.rep y) = p.call₀ x y := by
  funext t
  rw [Eval.price, ((d.shade hx).sup ((d.shade hy).shift (-t))).calib,
      d.calib_rep hx, call₀]

theorem cost_init (d : p.Presentation W) (hx : p.Gen x) (hy : p.Gen y) :
    d.init.cost (d.rep x) (d.rep y) = p.cost₀ x y := by
  rw [Eval.cost, Eval.area, Eval.area, d.price_init hx hy, d.price_init hy hx, cost₀]

namespace Reach

variable (he : d.Reach e)
include he

theorem calib_rep (hx : p.Gen x) : e.v (d.rep x) = p.v x := by
  rw [he.seed (d.seed hx), d.calib_rep hx]

theorem price_le (hx : p.Gen x) (hy : p.Gen y) (t : ℝ) :
    e.price (d.rep x) (d.rep y) t ≤ p.call₀ x y t := by
  rw [← d.price_init hx hy, Eval.price, Eval.price, he.seed (d.seed hx)]
  exact sub_le_sub (he.bound ((d.shade hx).sup ((d.shade hy).shift (-t))).lit) le_rfl

private theorem tail_seed {z z' : W R A} (hz : d.Seed z) (hz' : d.Seed z') :
    e.Tail z z' := by
  obtain ⟨_, hx, rfl⟩ := hz
  obtain ⟨_, hy, rfl⟩ := hz'
  exact he.law.tail_of_le (p.tail hx hy) (he.price_le hx hy)

theorem envelope : Nonempty (Envelope e) := by
  refine he.law.envelope fun z => ?_
  refine d.propagate (fun z => e.Tail z 0 ∧ e.Tail 0 z) ?_ ?_ z
  · exact fun _ hz => ⟨he.tail_seed hz (d.seed_zero ..), he.tail_seed (d.seed_zero ..) hz⟩
  · intro A B h x hx
    have g := he.law.tail_grade h hx.1
    have g' := he.law.tail_grade h hx.2
    rw [W.pr_zero, W.res_zero] at g g'
    exact ⟨⟨g.1, g'.1⟩, ⟨g.2, g'.2⟩⟩

theorem tail (z z' : W R A) : e.Tail z z' :=
  he.envelope.some.tail z z'

theorem area_le (hx : p.Gen x) (hy : p.Gen y) :
    e.area (d.rep x) (d.rep y) ≤ d.init.area (d.rep x) (d.rep y) := by
  refine (he.tail _ _).area_le (d.reach_init.tail _ _) ?_
  rw [d.price_init hx hy]
  exact he.price_le hx hy

theorem cost_le (hx : p.Gen x) (hy : p.Gen y) :
    e.cost (d.rep x) (d.rep y) ≤ p.cost₀ x y := by
  rw [← d.cost_init hx hy]
  exact mul_le_mul_of_nonneg_left (add_le_add (he.area_le hx hy) (he.area_le hy hx)) zero_le_two

/-! ### Metric identities -/

theorem cost_nonneg (x y : W R A) : 0 ≤ e.cost x y := by
  rw [← he.envelope.some.dist_sq]
  exact sq_nonneg _

theorem cost_seed_ten {x : W R A} (hx : d.Seed x) (y y' : W T B) :
    e.cost (W.ten x y) (W.ten x y') = e.cost y y' := by
  rw [e.cost_ten, he.tr_seed hx]

theorem cost_ten_seed (x x' : W R A) {y : W T B} (hy : d.Seed y) :
    e.cost (W.ten x y) (W.ten x' y) = e.cost x x' := by
  rw [← hy.opten_right, ← hy.opten_right, opten, opten, he.law.cost_swap,
      he.cost_seed_ten hy]

local notation "w" => Row.prop a.U

variable (h : Row.Match a.U A B)

private theorem area_grade (x y : W R (A+B)) :
    w A B * e.area (W.pr h x) (W.pr h y) +
    w B A * e.area (W.res h x) (W.res h y) ≤ e.area x y := by
  have ip := Integrable.const_mul (he.tail (W.pr h x) (W.pr h y)) (w A B)
  have ir := Integrable.const_mul (he.tail (W.res h x) (W.res h y)) (w B A)
  unfold Eval.area
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ip ir]
  exact integral_mono (ip.add ir) (he.tail x y) (he.law.price_grade h x y)

private theorem area_sum (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    e.area (W.sum h x y) (W.sum h x' y') =
    w A B * e.area x x' + w B A * e.area y y' := by
  have ip := Integrable.const_mul (he.tail x x') (w A B)
  have ir := Integrable.const_mul (he.tail y y') (w B A)
  unfold Eval.area
  rw [funext (he.law.price_sum h x y x' y'), integral_add ip ir,
    integral_const_mul, integral_const_mul]

omit he in
private theorem shuffle (a b x x' y y' : ℝ) :
    a * (2 * (x+x')) + b * (2 * (y+y')) =
    2 * ((a*x+b*y) + (a*x'+b*y')) := by
  rw [mul_left_comm, mul_left_comm b, ← mul_add,
      mul_add a, mul_add b, add_add_add_comm]

theorem cost_grade (x y : W R (A+B)) :
    w A B * e.cost (W.pr h x) (W.pr h y) +
    w B A * e.cost (W.res h x) (W.res h y) ≤ e.cost x y := by
  unfold Eval.cost
  rw [shuffle]
  exact mul_le_mul_of_nonneg_left (add_le_add (he.area_grade h x y) (he.area_grade h y x))
    zero_le_two

theorem cost_sum (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    e.cost (W.sum h x y) (W.sum h x' y') =
    w A B * e.cost x x' + w B A * e.cost y y' := by
  unfold Eval.cost
  rw [shuffle, he.area_sum, he.area_sum]

end Reach
end Paint.Presentation

namespace WOps

variable {e : W.Eval}

theorem AddTen.tr (ha : AddTen e) (x : W R A) : e.tr x = e := by
  funext _ _ y
  show (e.tr _).v y = e.v y
  rw [Eval.tr_v, ha, add_sub_cancel_left]

namespace Envelope

variable (M : Envelope e)

/-- Pre-distance. -/
abbrev Δ (x y : W R A) : ℝ := dist (M.ι x) (M.ι y)

theorem Δ_sq (x y : W R A) : M.Δ x y ^ 2 = e.cost x y := M.dist_sq x y

theorem Δ_nonneg (x y : W R A) : 0 ≤ M.Δ x y := dist_nonneg

theorem Δ_eq {x y : W R A} {x' y' : W T B} (h : e.cost x y = e.cost x' y') :
    M.Δ x y = M.Δ x' y' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((M.Δ_sq x y).trans (h.trans (M.Δ_sq x' y').symm))

variable [WAlgebra W] [p.Valid] (he : d.Reach e)
include he

theorem Δ_act (g : Change a A B) (x y : W R A) :
    M.Δ (W.act g x) (W.act g y) = M.Δ x y :=
  M.Δ_eq (he.law.cost_act g x y)

theorem Δ_perm (i : Row.Iso A B) (x y : W R A) :
    M.Δ (W.perm i x) (W.perm i y) = M.Δ x y :=
  M.Δ_eq (he.law.cost_perm i x y)

theorem Δ_via (i : R.Iso T) (x y : W R A) :
    M.Δ (W.via i x) (W.via i y) = M.Δ x y :=
  M.Δ_eq (he.law.cost_via i x y)

theorem Δ_swap (x y : W (R*T) (A*B)) :
    M.Δ (W.swap x) (W.swap y) = M.Δ x y :=
  M.Δ_eq (he.law.cost_swap x y)

theorem Δ_seed_ten {x : W R A} (hx : d.Seed x) (y y' : W T B) :
    M.Δ (W.ten x y) (W.ten x y') = M.Δ y y' :=
  M.Δ_eq (he.cost_seed_ten hx y y')

theorem Δ_ten_seed (x x' : W R A) {y : W T B} (hy : d.Seed y) :
    M.Δ (W.ten x y) (W.ten x' y) = M.Δ x x' :=
  M.Δ_eq (he.cost_ten_seed x x' hy)

section
local notation "w" => Row.prop a.U
variable (h : Row.Match a.U A B)

theorem Δ_sq_grade (x y : W R (A+B)) :
    w A B * M.Δ (W.pr h x) (W.pr h y) ^ 2 +
    w B A * M.Δ (W.res h x) (W.res h y) ^ 2 ≤ M.Δ x y ^ 2 := by
  rw [M.Δ_sq, M.Δ_sq, M.Δ_sq]
  exact he.cost_grade h x y

theorem Δ_sq_sum (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    M.Δ (W.sum h x y) (W.sum h x' y') ^ 2 =
    w A B * M.Δ x x' ^ 2 + w B A * M.Δ y y' ^ 2 := by
  rw [M.Δ_sq, M.Δ_sq, M.Δ_sq]
  exact he.cost_sum h x y x' y'

theorem Δ_pr (x y : W R (A+B)) :
    M.Δ (W.pr h x) (W.pr h y) ≤ (Real.sqrt (w A B))⁻¹ * M.Δ x y :=
  bound_of_weighted (Row.prop_pos ..) (Row.prop_pos ..).le dist_nonneg dist_nonneg
    (M.Δ_sq_grade he h x y)

theorem Δ_res (x y : W R (A+B)) :
    M.Δ (W.res h x) (W.res h y) ≤ (Real.sqrt (w B A))⁻¹ * M.Δ x y :=
  bound_of_weighted (Row.prop_pos ..) (Row.prop_pos ..).le dist_nonneg dist_nonneg
    ((add_comm _ _).trans_le (M.Δ_sq_grade he h x y))

theorem Δ_sum (x : W R A) (y : W R B) (x' : W R A) (y' : W R B) :
    M.Δ (W.sum h x y) (W.sum h x' y') ≤ max (M.Δ x x') (M.Δ y y') :=
  bound_by_max (Row.prop_pos ..).le (Row.prop_pos ..).le h.prop_add dist_nonneg dist_nonneg
    (M.Δ_sq_sum he h x y x' y').le

private theorem lgrade_congr {x y : W R ((A+B)*C)} (hxy : M.ι x = M.ι y) :
    M.ι (W.lpr h x) = M.ι (W.lpr h y) ∧
    M.ι (W.lres h x) = M.ι (W.lres h y) := by
  have zero : M.Δ x y = 0 := dist_eq_zero.mpr hxy
  constructor
  · exact dist_le_zero.mp ((M.Δ_pr he _ _ _).trans_eq (by rw [M.Δ_perm he, zero, mul_zero]))
  · exact dist_le_zero.mp ((M.Δ_res he _ _ _).trans_eq (by rw [M.Δ_perm he, zero, mul_zero]))

end

variable (ha : AddTen e)
include ha

private theorem len_opten (x : W R A) (y : W T B) :
    len (M.ι (W.opten x y)) = len (M.ι (W.ten x y)) := by
  rw [M.len_ι, M.len_ι, opten, he.law.swap, ha, ha, add_comm]

/-- Commutation in the envelope. -/
theorem ι_opten (x : W R A) (y : W T C) :
    M.ι (W.opten x y) = M.ι (W.ten x y) := by
  refine d.propagate (fun x => M.ι (W.opten x y) = M.ι (W.ten x y))
    (fun _ hx => congrArg M.ι (hx.opten_left y)) ?_ x
  intro A B h x eq
  obtain ⟨hp, hr⟩ := M.lgrade_congr he h eq
  constructor
  · refine eq_of_len_eq ?_ (M.len_opten he ha _ _)
    rw [W.pr_opten]
    exact hp.trans_le (M.mono (d.lpr_ten_le h x y))
  · symm
    refine eq_of_len_eq ?_ (M.len_opten he ha _ _).symm
    rw [W.res_opten]
    exact (M.mono (d.le_lres_ten h x y)).trans_eq hr.symm

omit he [p.Valid] in
theorem Δ_ten_left (x : W R A) (y y' : W T B) :
    M.Δ (W.ten x y) (W.ten x y') = M.Δ y y' := by
  apply M.Δ_eq
  rw [e.cost_ten, ha.tr]

theorem Δ_ten_right (x x' : W R A) (y : W T B) :
    M.Δ (W.ten x y) (W.ten x' y) = M.Δ x x' := by
  rw [Δ, ← M.ι_opten he ha, ← M.ι_opten he ha]
  exact (M.Δ_swap he _ _).trans (M.Δ_ten_left ha y x x')

theorem Δ_ten (x : W R A) (y : W T B) (x' : W R A) (y' : W T B) :
    M.Δ (W.ten x y) (W.ten x' y') ≤ M.Δ x x' + M.Δ y y' := by
  rw [← M.Δ_ten_right he ha x x' y, ← M.Δ_ten_left ha x' y y']
  exact dist_triangle _ _ _

end Envelope
end WOps
end OAI.NumberTheory.BSD.C02
