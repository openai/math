module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy.EchoCanopyRow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.EchoVariations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Dilation weights in primary chambers

ADS qecho, the non-generic incidence exclusions.

We have already expressed primary genericity in the residue field (positive-price
errors count as zero; see `Generic`, `Variations`). We now need its consequences
for ray geometry, including for extended rows.

* Bookkeeping for chambers and words. We use `Key`s, specifying also ordinary
  vs extended.
* `T` : slot time (also called slope), `I` : intercept, `V` : energy, `B` : signed
  impact *before* extension.
* We can formally differentiate in the residue field; in particular,
  for any three chambers we can apply the infinitesimal generators of
  independently dilating lengths and frequencies, chamber by chamber.
  This acts by weights also for extended rows.
* Hence the separation of slopes, frequencies, etc. across chambers.
* Furthermore, we obtain impact rigidity and coherence results.
  The latter ensure exact addition of row data in a common-slope interaction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ### Notation for reduction modulo positive price -/

namespace ZoomCalc

variable [Zoom]

/-- x maps to a; includes price bound. -/
structure Red (x : K) (a : RF) : Prop where
  price : Price 0 x
  eq : res x = a

variable {x y : K} {a b : RF}

lemma Price.red (hx : Price 0 x) : Red x (res x) := ⟨hx, rfl⟩
lemma ExactPrice.red (hx : ExactPrice 0 x) : Red x (res x) := ⟨hx.price, rfl⟩
lemma ExactPrice.resNe (hx : ExactPrice 0 x) : res x ≠ 0 := RF.res_ne_zero.mpr hx
lemma High.red (hx : High 0 x) : Red x 0 :=
  ⟨hx.price, (RF.res_eq_zero hx.price).mpr hx⟩

lemma Price.red_mul (hx : Price 0 x) (hy : Price 0 y) : Price 0 (x * y) :=
  (hx.mul hy).mono (zero_add _).ge

lemma ExactPrice.red_mul (hx : ExactPrice 0 x) (hy : ExactPrice 0 y) :
    ExactPrice 0 (x * y) := by
  simpa only [zero_add] using hx.mul hy

lemma ExactPrice.red_div (hx : ExactPrice 0 x) (hy : ExactPrice 0 y) :
    ExactPrice 0 (x / y) := by
  simpa only [sub_zero] using hx.div hy

lemma ExactPrice.red_sq_add_sq (hx : ExactPrice 0 x) (hy : ExactPrice 0 y) :
    ExactPrice 0 (x ^ 2 + y ^ 2) := by
  rw [sq, sq]
  refine ⟨(hx.red_mul hx).price.add (hy.red_mul hy).price,
    (hx.red_mul hx).low.of_abs_le ?_⟩
  rw [abs_of_nonneg (mul_self_nonneg x)]
  exact (le_add_of_nonneg_right (mul_self_nonneg y)).trans (le_abs_self _)

namespace Red

lemma compare (hx : Red x a) (hy : Red y b) (e : x = y) : a = b := by
  rw [← hx.eq, ← hy.eq, e]

lemma high_iff (hx : Red x a) : High 0 x ↔ a = 0 := by
  rw [← RF.res_eq_zero hx.price, hx.eq]

lemma exact_iff (hx : Red x a) : ExactPrice 0 x ↔ a ≠ 0 := by
  rw [← RF.res_ne_zero, hx.eq]

lemma high_sub_iff (hx : Red x a) (hy : Red y b) : High 0 (x-y) ↔ a = b := by
  rw [← RF.res_eq_res hx.price hy.price, hx.eq, hy.eq]

lemma zero : Red 0 0 := ⟨.zero, RF.res_zero⟩
lemma one : Red 1 1 := ⟨.one, RF.res_one⟩
lemma two : Red 2 2 := ⟨.ofNat _, RF.res_ofNat 2⟩

lemma neg (hx : Red x a) : Red (-x) (-a) :=
  ⟨hx.price.neg, by rw [RF.res_neg, hx.eq]⟩

lemma add (hx : Red x a) (hy : Red y b) : Red (x+y) (a+b) :=
  ⟨hx.price.add hy.price, by rw [RF.res_add hx.price hy.price, hx.eq, hy.eq]⟩

lemma sub (hx : Red x a) (hy : Red y b) : Red (x-y) (a-b) :=
  ⟨hx.price.sub hy.price, by rw [RF.res_sub hx.price hy.price, hx.eq, hy.eq]⟩

lemma mul (hx : Red x a) (hy : Red y b) : Red (x*y) (a*b) :=
  ⟨hx.price.red_mul hy.price, by rw [RF.res_mul hx.price hy.price, hx.eq, hy.eq]⟩

lemma sq (hx : Red x a) : Red (x^2) (a^2) := by
  rw [_root_.sq, _root_.sq]
  exact hx.mul hx

lemma div (hx : Red x a) (hy : Red y b) (n : ExactPrice 0 y) :
    Red (x/y) (a/b) :=
  ⟨(hx.price.div n.low).mono (sub_zero _).ge,
    by rw [RF.res_div hx.price n.low, hx.eq, hy.eq]⟩

lemma sum {ι : Type*} {s : Finset ι} {x : ι → K} {a : ι → RF}
    (h : ∀ i ∈ s, Red (x i) (a i)) : Red (∑ i ∈ s, x i) (∑ i ∈ s, a i) :=
  ⟨.sum fun i hi => (h i hi).price, (RF.res_sum fun i hi => (h i hi).price).trans
    (Finset.sum_congr rfl fun i hi => (h i hi).eq)⟩

end Red
end ZoomCalc

namespace Wave.Canopy
open scoped KArith
open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-! ### Chambers -/

variable {C : Canopy} {w v : Word} {a : K} {i : Clr} {pr : Bool}

/-- Chamber index for a shot. -/
def room (C : Canopy) (w : Word) : K := avg w (fun i => |C.flag i|)

/-- Including the zero case. -/
structure InRoom (C : Canopy) (w : Word) (a : K) : Prop where
  short : Short w
  what {i : Clr} : w i ≠ 0 → C.flag i ≠ 0 ∧ |C.flag i| = a

lemma Uses.room_eq (h : C.Uses w i) : C.room w = |C.flag i| :=
  avg_eq _ _ h.ne_zero h.2.2

lemma Shot.inRoom (h : C.Shot w) : C.InRoom w (C.room w) :=
  ⟨h.1, fun hi => ⟨(h.uses hi).2.1, (h.uses hi).room_eq.symm⟩⟩

lemma InRoom.room_eq (h : C.InRoom w a) (n : w ≠ 0) : C.room w = a :=
  avg_eq _ _ n fun _ hi => (h.what hi).2

lemma InRoom.shot (h : C.InRoom w a) (n : w ≠ 0) : C.Shot w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := not_forall.mp fun e => n (funext e)
  exact ⟨h.short, i, hi, (h.what hi).1,
    fun _ hj => (h.what hj).2.trans (h.what hi).2.symm⟩

lemma InRoom.zero : C.InRoom 0 a :=
  ⟨.zero, fun hi => (hi rfl).elim⟩

lemma InRoom.neg (h : C.InRoom w a) : C.InRoom (-w) a :=
  ⟨h.short.neg, fun hi => h.what (neg_ne_zero.mp hi)⟩

lemma InRoom.add (h : C.InRoom w a) (g : C.InRoom v a) : C.InRoom (w+v) a := by
  refine ⟨h.short.add g.short, ?_⟩
  intro i hi
  by_cases hw : w i = 0
  · rw [Pi.add_apply, hw, zero_add] at hi
    exact g.what hi
  · exact h.what hw

lemma InRoom.sub (h : C.InRoom w a) (g : C.InRoom v a) : C.InRoom (w-v) a := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma InRoom.sum {ι : Type*} {s : Finset ι} {w : ι → Word}
    (h : ∀ i ∈ s, C.InRoom (w i) a) : C.InRoom (∑ i ∈ s, w i) a :=
  Finset.sum_induction _ (fun v => C.InRoom v a) (fun _ _ => InRoom.add) .zero h

lemma Basic.room_data (h : C.Basic pr) (hw : C.Shot w) (hv : C.Shot v)
    (he : C.room w = C.room v) :
    C.time w = C.time v ∧ C.rad w = C.rad v := by
  obtain ⟨i, hi⟩ := hw.2
  obtain ⟨j, hj⟩ := hv.2
  rw [h.time hi, h.time hj, h.rad hi, h.rad hj]
  apply h.chamber hi.2.1
  rwa [hi.room_eq, hj.room_eq] at he

lemma Basic.same_room (h : C.Basic false) (hw : C.Shot w) (hv : C.Shot v) :
    C.room w = C.room v := by
  obtain ⟨i, hi⟩ := hw.2
  obtain ⟨j, hj⟩ := hv.2
  rw [hi.room_eq, hj.room_eq]
  exact h.one_chamber rfl _ _ hi.2.1 hj.2.1

section Linearity
variable (C)

private def fHom (φ : K) : Word →+ K where
  toFun w := C.F w φ
  map_zero' := by simp [F]
  map_add' x y := by simp only [F, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private def gHom (φ : K) : Word →+ K where
  toFun w := C.G w φ
  map_zero' := by simp [G]
  map_add' x y := by simp only [G, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma F_zero (φ : K) : C.F 0 φ = 0 :=
  map_zero (fHom C φ)

lemma F_add (w v : Word) (φ : K) :
    C.F (w+v) φ = C.F w φ + C.F v φ :=
  map_add (fHom C φ) w v

lemma F_sub (w v : Word) (φ : K) :
    C.F (w-v) φ = C.F w φ - C.F v φ :=
  map_sub (fHom C φ) w v

lemma F_sum {ι : Type*} (s : Finset ι) (w : ι → Word) (φ : K) :
    C.F (∑ i ∈ s, w i) φ = ∑ i ∈ s, C.F (w i) φ :=
  map_sum (fHom C φ) w s

lemma G_zero (φ : K) : C.G 0 φ = 0 :=
  map_zero (gHom C φ)

lemma G_add (w v : Word) (φ : K) :
    C.G (w+v) φ = C.G w φ + C.G v φ :=
  map_add (gHom C φ) w v

lemma G_sub (w v : Word) (φ : K) :
    C.G (w-v) φ = C.G w φ - C.G v φ :=
  map_sub (gHom C φ) w v

lemma G_sum {ι : Type*} (s : Finset ι) (w : ι → Word) (φ : K) :
    C.G (∑ i ∈ s, w i) φ = ∑ i ∈ s, C.G (w i) φ :=
  map_sum (gHom C φ) w s

end Linearity

/-! ### Row quantities -/

/-- Index into the rows of a canopy. -/
structure Key where
  w : Word
  ext : Bool

section
variable (C)

/-- Allowed choice. -/
def Eligible (mode : Bool) (r : Key) : Prop :=
  C.Shot r.w ∧ (r.ext = true → mode = true)

/-- Slope. -/
def T (r : Key) : K := (C.row r.ext r.w).τ

/-- Energy at longitude zero. -/
def V (r : Key) : K := (C.row r.ext r.w).F 0

/-- Signed impact, before extension. -/
def B (w : Word) : K := C.G w 0 / C.F w 0

/-- Extension factor actually used. -/
def factor (r : Key) : K := if r.ext then C.extRatio r.w else 1

/-- Intercept. -/
def I (r : Key) : K := C.T r ^ 2 + (C.B r.w / C.factor r) ^ 2

/-- Dilation momentum. -/
def A (w : Word) : K := C.time w * C.F w 0

lemma row_energy (r : Key) (φ : K) :
    (C.row r.ext r.w).F φ = C.F r.w φ * C.factor r := by
  rcases r with ⟨_, _|_⟩
  · exact (mul_one _).symm
  · rfl

lemma V_eq (r : Key) : C.V r = C.F r.w 0 * C.factor r := C.row_energy r 0

lemma T_eq (r : Key) : C.T r = C.time r.w / C.factor r := by
  rcases r with ⟨_, _|_⟩
  · exact (div_one _).symm
  · rfl

end

variable {r s : Key}

lemma Basic.F_ne (h : C.Basic pr) (hw : C.Shot w) (φ : K) :
    C.F w φ ≠ 0 := (div_ne_zero_iff.mp (h.F_span hw φ).ne_zero).1

lemma Basic.B_F (h : C.Basic pr) (hw : C.Shot w) :
    C.B w * C.F w 0 = C.G w 0 :=
  div_mul_cancel₀ _ (h.F_ne hw 0)

lemma Basic.factor_exact (h : C.Basic pr) (hr : C.Shot r.w) :
    ExactPrice 0 (C.factor r) := by
  unfold factor
  split
  · exact h.exact_ratio hr
  · exact .one

lemma Basic.TV (h : C.Basic pr) (hr : C.Shot r.w) :
    C.T r * C.V r = C.A r.w := by
  rw [T_eq, V_eq, mul_comm (C.F _ _), ← mul_assoc,
    div_mul_cancel₀ _ (h.factor_exact hr).ne_zero]
  rfl

lemma Basic.impact_V (h : C.Basic pr) (hr : C.Shot r.w) :
    C.B r.w / C.factor r * C.V r = C.G r.w 0 := by
  rw [V_eq, mul_comm (C.F _ _), ← mul_assoc,
    div_mul_cancel₀ _ (h.factor_exact hr).ne_zero, h.B_F hr]

lemma Basic.energy_V (h : C.Basic true) (hr : C.Shot r.w) (φ : K) :
    (C.row r.ext r.w).F φ = C.V r := by
  rw [C.row_energy r, V_eq, h.const_F hr φ]

lemma Basic.time_exact (h : C.Basic true) (hw : C.Shot w) :
    ExactPrice 0 (C.time w) := by
  obtain ⟨_, hi⟩ := hw.2
  rw [h.time hi]
  exact h.τ_exact rfl _ hi.2.1

lemma Basic.T_exact (h : C.Basic true) (hr : C.Shot r.w) :
    ExactPrice 0 (C.T r) := by
  rw [T_eq]
  exact (h.time_exact hr).red_div (h.factor_exact hr)

/-! ### Reduction of row quantities -/

/-- Primary context with fixed normalization. -/
structure Rooted (C : Canopy) (e : K) : Prop where
  basic : C.Basic true
  ind : C.Independent e

/-- A shot, ordinary or extended, in the primary context. Most `Leaf.e*`
lemmas express non-vanishing in residue; quantities with the dimensions
of energy are divided by `e` first. -/
structure Leaf (C : Canopy) (e : K) (r : Key) : Prop extends Rooted C e where
  shot : C.Shot r.w

variable {e : K}

lemma Rooted.leaf (h : C.Rooted e) (hr : C.Shot r.w) : C.Leaf e r :=
  ⟨h, hr⟩

lemma Rooted.ord (h : C.Rooted e) (hw : C.Shot w) : C.Leaf e ⟨w, false⟩ :=
  ⟨h, hw⟩

lemma Valid.rooted {p : ℝ} (h : C.Valid true p) : ∃ e, C.Rooted e :=
  let ⟨_, hi⟩ := h.generic rfl
  ⟨_, h.basic, hi⟩

namespace Leaf

variable (h : C.Leaf e r)
include h

lemma etime : ExactPrice 0 (C.time r.w) :=
  h.basic.time_exact h.shot

lemma erad : ExactPrice 0 (C.rad r.w) :=
  h.basic.exact_rad h.shot

lemma eT : ExactPrice 0 (C.T r) :=
  h.basic.T_exact h.shot

lemma eB : ExactPrice 0 (C.B r.w) :=
  h.basic.exact_GF h.shot 0

lemma eextRatio : ExactPrice 0 (C.extRatio r.w) :=
  h.basic.exact_ratio h.shot

lemma efactor : ExactPrice 0 (C.factor r) :=
  h.basic.factor_exact h.shot

lemma eF : ExactPrice 0 (C.F r.w 0 / e) :=
  h.ind.price_F h.basic.chambers h.shot

lemma eG : ExactPrice 0 (C.G r.w 0 / e) :=
  h.ind.price_G h.basic.chambers h.shot

lemma espan : ExactPrice 0 (C.span r.w / e) :=
  h.ind.price_span h.basic.chambers h.shot

lemma ne : e ≠ 0 := (div_ne_zero_iff.mp h.eF.ne_zero).2

lemma eA : ExactPrice 0 (C.A r.w / e) := by
  rw [A, mul_div_assoc]
  exact h.etime.red_mul h.eF

lemma eV : ExactPrice 0 (C.V r / e) := by
  rw [V_eq, mul_comm, mul_div_assoc]
  exact h.efactor.red_mul h.eF

lemma eI : ExactPrice 0 (C.I r) :=
  h.eT.red_sq_add_sq (h.eB.red_div h.efactor)

lemma eden : ExactPrice 0 (C.time r.w ^ 2 + C.rad r.w ^ 2) :=
  h.etime.red_sq_add_sq h.erad

lemma ratio_mul :
    C.extRatio r.w * (C.time r.w ^ 2 + C.rad r.w ^ 2) =
      C.time r.w ^ 2 + C.B r.w ^ 2 :=
  div_mul_cancel₀ _ h.eden.ne_zero

lemma res_T :
    res (C.T r) = res (C.time r.w) / res (C.factor r) := by
  rw [T_eq]
  exact RF.res_div h.etime.price h.efactor.low

lemma res_V :
    res (C.V r / e) = res (C.F r.w 0 / e) * res (C.factor r) := by
  rw [V_eq, mul_div_right_comm]
  exact RF.res_mul h.eF.price h.efactor.price

lemma res_B :
    res (C.B r.w) = res (C.G r.w 0 / e) / res (C.F r.w 0 / e) := by
  rw [← RF.res_div h.eG.price h.eF.low, div_div_div_cancel_right₀ h.ne]
  rfl

lemma res_BF :
    res (C.B r.w) * res (C.F r.w 0 / e) = res (C.G r.w 0 / e) := by
  rw [h.res_B, div_mul_cancel₀ _ h.eF.resNe]

lemma res_A :
    res (C.A r.w / e) = res (C.time r.w) * res (C.F r.w 0 / e) := by
  rw [A, mul_div_assoc]
  exact RF.res_mul h.etime.price h.eF.price

lemma res_I :
    res (C.I r) = res (C.T r) ^ 2 + (res (C.B r.w) / res (C.factor r)) ^ 2 :=
  (h.eT.red.sq.add (h.eB.red.div h.efactor.red h.efactor).sq).eq

lemma res_den_ne :
    res (C.time r.w) ^ 2 + res (C.rad r.w) ^ 2 ≠ 0 :=
  (h.etime.red.sq.add h.erad.red.sq).exact_iff.mp h.eden

lemma res_ratio :
    res (C.extRatio r.w) = (res (C.time r.w) ^ 2 + res (C.B r.w) ^ 2) /
      (res (C.time r.w) ^ 2 + res (C.rad r.w) ^ 2) :=
  ((h.etime.red.sq.add h.eB.red.sq).div
    (h.etime.red.sq.add h.erad.red.sq) h.eden).eq

lemma res_ratio_mul :
    res (C.extRatio r.w) * (res (C.time r.w) ^ 2 + res (C.rad r.w) ^ 2) =
      res (C.time r.w) ^ 2 + res (C.B r.w) ^ 2 := by
  rw [h.res_ratio, div_mul_cancel₀ _ h.res_den_ne]

end Leaf

/-! ### Infinitesimal dilation -/

lemma delta_mul (D : Delta) (x y : RF) :
    D (x * y) = D x * y + x * D y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]

lemma delta_sq (D : Delta) (x : RF) :
    D (x ^ 2) = 2 * x * D x := by
  rw [sq, delta_mul]
  karith

lemma delta_two (D : Delta) : D 2 = 0 := by
  rw [show (2 : RF) = 1 + 1 by karith, map_add, D.map_one_eq_zero, add_zero]

/-- Weight of a quantity under an infinitesimal motion `D`. -/
structure Weight (D : Delta) (b x : RF) : Prop where
  eq : D x = b * x

variable {D : Delta}

namespace Weight

variable {b c x y : RF}

lemma zero : Weight D b 0 :=
  ⟨by rw [map_zero, mul_zero]⟩

lemma fixed (h : Weight D 0 x) : D x = 0 := by rw [h.eq, zero_mul]
lemma of_fixed (h : D x = 0) : Weight D 0 x := ⟨by rw [h, zero_mul]⟩

lemma own (h : Weight D 1 x) : D x = x := by rw [h.eq, one_mul]

lemma one : Weight D 0 1 := of_fixed D.map_one_eq_zero
lemma two : Weight D 0 2 := of_fixed (delta_two D)

lemma add (h : Weight D b x) (g : Weight D b y) : Weight D b (x+y) :=
  ⟨by rw [map_add, h.eq, g.eq, mul_add]⟩

lemma sub (h : Weight D b x) (g : Weight D b y) : Weight D b (x-y) :=
  ⟨by rw [map_sub, h.eq, g.eq, mul_sub]⟩

lemma neg (h : Weight D b x) : Weight D b (-x) :=
  ⟨by rw [map_neg, h.eq, mul_neg]⟩

lemma mul (h : Weight D b x) (g : Weight D c y) : Weight D (b+c) (x*y) :=
  ⟨by rw [delta_mul, h.eq, g.eq]; karith⟩

lemma sq (h : Weight D b x) : Weight D (2*b) (x^2) := by
  rw [two_mul, _root_.sq]
  exact h.mul h

lemma inv (h : Weight D b x) : Weight D (-b) x⁻¹ := by
  constructor
  rw [D.leibniz_inv, smul_eq_mul, h.eq]
  by_cases hx : x = 0
  · simp [hx]
  karith [(inv_mul_cancel₀ hx) * (b * x⁻¹)]

lemma div (h : Weight D b x) (g : Weight D c y) : Weight D (b-c) (x/y) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact h.mul g.inv

lemma sum {ι : Type*} {s : Finset ι} {x : ι → RF}
    (h : ∀ i ∈ s, Weight D b (x i)) : Weight D b (∑ i ∈ s, x i) :=
  Finset.sum_induction _ (Weight D b) (fun _ _ => Weight.add) .zero h

lemma distinct (h : Weight D b x) (g : Weight D c y)
    (hx : x ≠ 0) (ne : b ≠ c) : x ≠ y := by
  rintro rfl
  exact ne (mul_right_cancel₀ hx (h.eq.symm.trans g.eq))

lemma re (h : Weight D b x) (e : b = c) : Weight D c x := e ▸ h

end Weight

/-- Infinitesimal motion, specified in a single chamber. -/
structure Drive (C : Canopy) (e : K) (D : Delta) (t b : RF) (f : Clr → RF)
    (a : K) : Prop where
  rates {i : Clr} : C.flag i ≠ 0 → |C.flag i| = a →
    Weight D t (res (C.τ i)) ∧ Weight D b (res (C.b i)) ∧
      Weight D (f i) (res (C.f i 0 / e))

lemma Rooted.drives (h : C.Rooted e) (s : Finset K) (hs : s.card ≤ 3)
    (t b : K → RF) (f : K → Clr → RF) :
    ∃ D : Delta, ∀ a ∈ s, C.Drive e D (t a) (b a) (f a) a := by
  choose! i hi using (show ∀ a, (∃ i, |C.flag i| = a) → ∃ i, |C.flag i| = a from fun _ => id)
  obtain ⟨D, d⟩ := h.ind.variation h.basic.chambers s hs
    (fun a => t a * res (C.τ (i a)))
    (fun a => b a * res (C.b (i a)))
    (fun j => f |C.flag j| j * res (C.f j 0 / e))
  refine ⟨D, fun a ha => ⟨?_⟩⟩
  rintro j hj rfl
  obtain ⟨u, v, p⟩ := d j hj ha
  obtain ⟨ut, ub⟩ := h.basic.chamber hj (hi _ ⟨j, rfl⟩).symm
  rw [← ut] at u
  rw [← ub] at v
  exact ⟨⟨u⟩, ⟨v⟩, ⟨p⟩⟩

lemma Rooted.drive (h : C.Rooted e) (a : K) (t b : RF) (f : Clr → RF) :
    ∃ D : Delta, C.Drive e D t b f a :=
  let ⟨D, d⟩ := h.drives {a} (by simp) (fun _ => t) (fun _ => b) (fun _ => f)
  ⟨D, d _ (Finset.mem_singleton_self _)⟩

variable {t b n : RF} {f : Clr → RF}

/-- Contribution to the normalized energy. -/
def entry (C : Canopy) (e : K) (w : Word) (i : Clr) : RF :=
  res (w i) * res (C.f i 0 / e)

lemma entry_zero (hi : w i = 0) : C.entry e w i = 0 := by
  rw [entry, hi, RF.res_zero, zero_mul]

namespace Leaf

variable (h : C.Leaf e r)
include h

lemma wt_time (d : C.Drive e D t b f (C.room r.w)) :
    Weight D t (res (C.time r.w)) := by
  obtain ⟨_, hi⟩ := h.shot.2
  rw [h.basic.time hi]
  exact (d.rates hi.2.1 hi.room_eq.symm).1

lemma wt_rad (d : C.Drive e D t b f (C.room r.w)) :
    Weight D b (res (C.rad r.w)) := by
  obtain ⟨_, hi⟩ := h.shot.2
  rw [h.basic.rad hi]
  exact (d.rates hi.2.1 hi.room_eq.symm).2.1

lemma red_entry (i : Clr) :
    Red (r.w i * C.f i 0 / e) (C.entry e r.w i) := by
  by_cases hi : r.w i = 0
  · rw [entry_zero hi, hi, zero_mul, zero_div]
    exact .zero
  rw [mul_div_assoc]
  exact (h.shot.1.price i).red.mul (h.ind.unit (h.shot.uses hi).2.1).red

lemma res_F :
    res (C.F r.w 0 / e) = ∑ i, C.entry e r.w i := by
  rw [F, Finset.sum_div]
  exact (Red.sum fun i _ => h.red_entry i).eq

lemma res_G :
    res (C.G r.w 0 / e) = ∑ i, res (C.impact i) * C.entry e r.w i := by
  rw [G, Finset.sum_div]
  refine (Red.sum fun i _ => ?_).eq
  by_cases hi : r.w i = 0
  · rw [entry_zero hi, hi, zero_mul, zero_mul, zero_div, mul_zero]
    exact .zero
  rw [mul_comm (r.w i), mul_assoc, mul_div_assoc]
  exact (h.basic.exact_impact (h.shot.uses hi).2.1).red.mul (h.red_entry i)

lemma wt_entry (d : C.Drive e D t b f (C.room r.w)) (i : Clr) :
    Weight D (f i) (C.entry e r.w i) := by
  by_cases hi : r.w i = 0
  · rw [entry_zero hi]
    exact .zero
  have u := h.shot.uses hi
  exact ((Weight.of_fixed (delta_word D h.shot.1 i)).mul
    (d.rates u.2.1 u.room_eq.symm).2.2).re (zero_add _)

lemma wt_entry_impact (d : C.Drive e D t b f (C.room r.w)) (i : Clr) :
    Weight D (b + f i) (res (C.impact i) * C.entry e r.w i) := by
  by_cases hi : r.w i = 0
  · rw [entry_zero hi, mul_zero]
    exact .zero
  refine Weight.mul ?_ (h.wt_entry d i)
  rw [impact, ← h.basic.rad (h.shot.uses hi)]
  split
  · rw [mul_neg_one, RF.res_neg]
    exact (h.wt_rad d).neg
  · rw [mul_one]
    exact h.wt_rad d

lemma wt_F (d : C.Drive e D t b (fun _ => n) (C.room r.w)) :
    Weight D n (res (C.F r.w 0 / e)) := by
  rw [h.res_F]
  exact .sum fun i _ => h.wt_entry d i

lemma wt_G (d : C.Drive e D t b (fun _ => n) (C.room r.w)) :
    Weight D (b+n) (res (C.G r.w 0 / e)) := by
  rw [h.res_G]
  exact .sum fun i _ => h.wt_entry_impact d i

lemma wt_B (d : C.Drive e D t b (fun _ => n) (C.room r.w)) :
    Weight D b (res (C.B r.w)) := by
  rw [h.res_B]
  exact ((h.wt_G d).div (h.wt_F d)).re (add_sub_cancel_right ..)

variable (d : C.Drive e D b b (fun _ => n) (C.room r.w))
include d

lemma wt_A : Weight D (b+n) (res (C.A r.w / e)) := by
  rw [h.res_A]
  exact (h.wt_time d).mul (h.wt_F d)

lemma wt_ratio : Weight D 0 (res (C.extRatio r.w)) := by
  rw [h.res_ratio]
  have t0 := (h.wt_time d).sq
  exact ((t0.add (h.wt_B d).sq).div (t0.add (h.wt_rad d).sq)).re (sub_self _)

lemma wt_factor : Weight D 0 (res (C.factor r)) := by
  unfold factor
  split
  · exact h.wt_ratio d
  · rw [RF.res_one]
    exact .one

lemma wt_T : Weight D b (res (C.T r)) := by
  rw [h.res_T]
  exact ((h.wt_time d).div (h.wt_factor d)).re (sub_zero _)

lemma wt_V : Weight D n (res (C.V r / e)) := by
  rw [h.res_V]
  exact ((h.wt_F d).mul (h.wt_factor d)).re (add_zero _)

lemma wt_I : Weight D (2*b) (res (C.I r)) := by
  rw [h.res_I]
  exact (h.wt_T d).sq.add (((h.wt_B d).div (h.wt_factor d)).re (sub_zero _)).sq

lemma wt_I_div_T : Weight D b (res (C.I r) / res (C.T r)) :=
  ((h.wt_I d).div (h.wt_T d)).re (by karith)

end Leaf

/-- Lengths and frequencies dilate separately. -/
abbrev Dilate (C : Canopy) (e : K) (D : Delta) (a : K) (b n : RF) :=
  C.Drive e D b b (fun _ => n) a

/-- Infinitesimal dilation of a single chamber. -/
lemma Rooted.dilate (h : C.Rooted e) (a : K) (s : Finset K)
    (hs : s.card ≤ 2) (b n : RF) :
    ∃ D, C.Dilate e D a b n ∧
      ∀ a' ∈ s, a' ≠ a → C.Dilate e D a' 0 0 := by
  classical
  let m (x : K) := if x = a then b else 0
  obtain ⟨D, d⟩ := h.drives (insert a s)
    ((Finset.card_insert_le ..).trans (Nat.add_le_add_right hs 1))
    m m (fun x _ => if x = a then n else 0)
  refine ⟨D, ?_, fun a' ha' hne => ?_⟩
  · simpa [Dilate, m] using d _ (Finset.mem_insert_self ..)
  · simpa [Dilate, m, hne] using d _ (Finset.mem_insert_of_mem ha')

lemma Rooted.dilate_pair (h : C.Rooted e) {a a' : K} (hne : a ≠ a') (b n : RF) :
    ∃ D, C.Dilate e D a b n ∧ C.Dilate e D a' 0 0 :=
  let ⟨D, d, d'⟩ := h.dilate a {a'} (by simp) b n
  ⟨D, d, d' _ (Finset.mem_singleton_self _) hne.symm⟩

/-! ### Separations -/

namespace Leaf
variable (h : C.Leaf e r) (g : C.Leaf e s)
include h g

lemma room_of_T (eq : res (C.T r) = res (C.T s)) :
    C.room r.w = C.room s.w := by
  by_contra hn
  obtain ⟨D, d, d'⟩ := h.toRooted.dilate_pair hn 1 1
  exact (h.wt_T d).distinct (g.wt_T d') h.eT.resNe one_ne_zero eq

lemma room_of_V (eq : res (C.V r / e) = res (C.V s / e)) :
    C.room r.w = C.room s.w := by
  by_contra hn
  obtain ⟨D, d, d'⟩ := h.toRooted.dilate_pair hn 1 1
  exact (h.wt_V d).distinct (g.wt_V d') h.eV.resNe one_ne_zero eq

lemma room_of_I_div_T (eq : res (C.I r) / res (C.T r) = res (C.I s) / res (C.T s)) :
    C.room r.w = C.room s.w := by
  by_contra hn
  obtain ⟨D, d, d'⟩ := h.toRooted.dilate_pair hn 1 1
  exact (h.wt_I_div_T d).distinct (g.wt_I_div_T d')
    (div_ne_zero h.eI.resNe h.eT.resNe) one_ne_zero eq

omit g in
-- After clearing the denominator, differentiate in chamber time.
private lemma delta_V
    (d : C.Drive e D 1 0 (fun _ => 0) (C.room r.w)) :
    D (res (C.V r / e) * (res (C.time r.w) ^ 2 + res (C.rad r.w) ^ 2)) =
      res (C.F r.w 0 / e) * (2 * res (C.time r.w) ^ 2) := by
  rw [h.res_V, mul_assoc, delta_mul, (h.wt_F d).fixed, zero_mul, zero_add]
  congr 1
  unfold factor
  split
  · rw [h.res_ratio_mul, map_add, delta_sq, delta_sq,
      (h.wt_time d).own, (h.wt_B d).fixed]
    karith
  · rw [RF.res_one, one_mul, map_add, delta_sq, delta_sq,
      (h.wt_time d).own, (h.wt_rad d).fixed]
    karith

/-- The frequency determines the word. -/
lemma word_of_V (eq : res (C.V r / e) = res (C.V s / e)) :
    r.w = s.w := by
  have hr := h.room_of_V g eq
  obtain ⟨D, d⟩ := h.toRooted.drive (C.room r.w) 1 0 (fun _ => 0)
  have xr := h.delta_V d
  have xs := g.delta_V (hr ▸ d)
  obtain ⟨ht, hb⟩ := h.basic.room_data h.shot g.shot hr
  rw [eq, ht, hb, xs] at xr
  have hf := mul_right_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ g.etime.resNe)) xr
  by_contra hn
  have ih : C.InRoom s.w (C.room r.w) := hr.symm ▸ g.shot.inRoom
  have hv := (h.shot.inRoom.sub ih).shot (sub_ne_zero.mpr hn)
  have ex := (h.ind.price_F h.basic.chambers hv).resNe
  rw [F_sub, sub_div, RF.res_sub h.eF.price g.eF.price, hf, sub_self] at ex
  exact ex rfl

end Leaf

variable {q : ℝ}

omit [Loom] in
private lemma carry_low {x y : K} (h : ExactPrice 0 (x/y)) :
    Low q x ↔ Low q y := by
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp h.ne_zero
  constructor
  · intro p
    simpa only [sub_zero, div_div_cancel₀ hx] using p.div h.price h.ne_zero
  · intro p
    simpa only [zero_add, div_mul_cancel₀ _ hy] using h.low.mul p

lemma Shot.span_low (h : C.Shot w) (lo : ∀ i, C.flag i ≠ 0 → Low q (C.f i 0)) :
    Low q (C.span w) := by
  obtain ⟨i, hi⟩ := h.2
  have l := (int_low (h.1.int i) hi.1).mul (lo i hi.2.1)
  rw [zero_add] at l
  exact l.of_abs_le ((piece_le_span ..).trans (le_abs_self _))

lemma Valid.energy_gap {p : ℝ} (h : C.Valid pr p)
    (lo : ∀ i, C.flag i ≠ 0 → Low q (C.f i 0))
    (hr : C.Eligible pr r) (hs : C.Eligible pr s)
    (hne : r.w ≠ s.w) (φ : K) :
    Low q ((C.row r.ext r.w).F φ - (C.row s.ext s.w).F φ) := by
  cases pr
  · have u := h.basic.same_room hr.1 hs.1
    have v := (hr.1.inRoom.sub (u.symm ▸ hs.1.inRoom)).shot (sub_ne_zero.mpr hne)
    rw [show r.ext = false by simpa using hr.2, show s.ext = false by simpa using hs.2]
    change Low q (C.F r.w φ - C.F s.w φ)
    rw [← F_sub]
    exact (carry_low (h.basic.F_span v φ)).mpr (v.span_low lo)
  · obtain ⟨e, g⟩ := h.rooted
    have l := g.leaf hr.1
    have m := g.leaf hs.1
    rw [h.basic.energy_V hr.1, h.basic.energy_V hs.1]
    have n : ExactPrice 0 ((C.V r - C.V s) / e) := by
      rw [← RF.res_ne_zero, sub_div, RF.res_sub l.eV.price m.eV.price, sub_ne_zero]
      exact fun eq => hne (l.word_of_V m eq)
    exact (carry_low n).mpr ((carry_low l.espan).mp (hr.1.span_low lo))

/-! ### Signed impact rigidity

In one chamber a non-pure row (extension factor not one) remembers
its signed impact from the *residue of the square* of that impact. More
precisely, two such rows with the same squared residue have the same impact
exactly.

* Distinguish opposite signs by varying frequencies proportionally
  to the individual impact.
* With matching signs, variations of individual frequencies yield proportionality
  of the word vectors in residue. Vanishing of minors lifts to K because
  these are integer.
-/

namespace Leaf

variable (h : C.Leaf e r)
include h

lemma res_ratio_one :
    res (C.extRatio r.w) = 1 ↔ C.extRatio r.w = 1 := by
  constructor
  · intro hl
    rcases h.basic.ratio_gap h.shot with p | m
    · exact p
    · exfalso
      apply m.resNe
      rw [RF.res_sub h.eextRatio.price .one, RF.res_one, hl, sub_self]
  · intro hl; rw [hl, RF.res_one]

lemma ratio_one :
    C.extRatio r.w = 1 ↔ C.B r.w ^ 2 = C.rad r.w ^ 2 := by
  rw [← mul_left_inj' h.eden.ne_zero, h.ratio_mul, one_mul, add_right_inj]

lemma pure_iff :
    C.extRatio r.w = 1 ↔ res (C.B r.w) ^ 2 = res (C.rad r.w) ^ 2 := by
  rw [← h.res_ratio_one, ← mul_left_inj' h.res_den_ne,
    h.res_ratio_mul, one_mul, add_right_inj]

lemma impact_sq (hi : |C.flag i| = C.room r.w) :
    res (C.impact i) ^ 2 = res (C.rad r.w) ^ 2 := by
  obtain ⟨j, hj⟩ := h.shot.2
  rw [h.basic.rad hj, (h.basic.chamber hj.2.1 (hi.trans hj.room_eq).symm).2, impact]
  split
  · rw [mul_neg_one, RF.res_neg, neg_sq]
  · rw [mul_one]

lemma delta_F (d : C.Drive e D 0 0 f (C.room r.w)) :
    D (res (C.F r.w 0 / e)) = ∑ i, f i * C.entry e r.w i := by
  rw [h.res_F, map_sum]
  exact Finset.sum_congr rfl fun i _ => (h.wt_entry d i).eq

lemma delta_G (d : C.Drive e D 0 0 f (C.room r.w)) :
    D (res (C.G r.w 0 / e)) = ∑ i, f i * (res (C.impact i) * C.entry e r.w i) := by
  rw [h.res_G, map_sum]
  exact Finset.sum_congr rfl fun i _ => ((h.wt_entry_impact d i).re (zero_add _)).eq

lemma delta_B_twist (d : C.Drive e D 0 0 (fun i => res (C.impact i)) (C.room r.w)) :
    D (res (C.B r.w)) = res (C.rad r.w) ^ 2 - res (C.B r.w) ^ 2 := by
  have df := (h.delta_F d).trans h.res_G.symm
  have dg : D (res (C.G r.w 0 / e)) =
      res (C.rad r.w) ^ 2 * res (C.F r.w 0 / e) := by
    rw [h.delta_G d, h.res_F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r.w i = 0
    · rw [entry_zero hi, mul_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, ← sq, h.impact_sq (h.shot.uses hi).room_eq.symm]
  rw [← h.res_BF, delta_mul, df, ← h.res_BF] at dg
  apply mul_right_cancel₀ h.eF.resNe
  karith [dg]

lemma delta_B_entry (d : C.Drive e D 0 0 (fun j => if j = i then 1 else 0) (C.room r.w)) :
    D (res (C.B r.w)) * res (C.F r.w 0 / e) =
    (res (C.impact i) - res (C.B r.w)) * C.entry e r.w i := by
  have g := congrArg D h.res_BF
  rw [delta_mul, h.delta_F d, h.delta_G d] at g
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at g
  karith [g]

variable (g : C.Leaf e s) (hr : C.room r.w = C.room s.w)
include g hr

lemma res_B_ne_neg (hm : C.extRatio r.w ≠ 1) :
    res (C.B r.w) ≠ -res (C.B s.w) := by
  intro eq
  obtain ⟨D, d⟩ := h.toRooted.drive (C.room r.w) 0 0 (fun i => res (C.impact i))
  have δ := h.delta_B_twist d
  apply hm
  rw [h.pure_iff]
  rw [eq, neg_sq, (h.basic.room_data h.shot g.shot hr).2] at δ ⊢
  rw [map_neg, g.delta_B_twist (hr ▸ d)] at δ
  karith [δ]

private lemma res_B_cross (hm : C.extRatio r.w ≠ 1)
    (eq : res (C.B r.w) = res (C.B s.w)) (i : Clr) :
    res (r.w i) * res (C.F s.w 0 / e) = res (s.w i) * res (C.F r.w 0 / e) := by
  by_cases hi : |C.flag i| = C.room r.w
  · obtain ⟨D, d⟩ := h.toRooted.drive (C.room r.w) 0 0 (fun j => if j = i then 1 else 0)
    have dr := h.delta_B_entry d
    have ds := g.delta_B_entry (hr ▸ d)
    rw [← eq] at ds
    unfold entry at dr ds
    have ni : C.flag i ≠ 0 := by
      obtain ⟨_, hj⟩ := h.shot.2
      rw [← abs_ne_zero, hi, hj.room_eq, abs_ne_zero]
      exact hj.2.1
    have nb : res (C.impact i) ≠ res (C.B r.w) := by
      intro e
      apply hm
      rw [h.pure_iff, ← e, h.impact_sq hi]
    apply mul_left_cancel₀ (h.ind.unit ni).resNe
    apply mul_left_cancel₀ (sub_ne_zero.mpr nb)
    karith [dr * res (C.F s.w 0 / e), ds * res (C.F r.w 0 / e)]
  · have ri : r.w i = 0 := Classical.byContradiction fun n => hi (h.shot.uses n).room_eq.symm
    have si : s.w i = 0 :=
      Classical.byContradiction fun n => hi (hr.trans (g.shot.uses n).room_eq).symm
    rw [ri, si, RF.res_zero, zero_mul, zero_mul]

lemma word_proportional (hm : C.extRatio r.w ≠ 1)
    (eq : res (C.B r.w) = res (C.B s.w)) (i j : Clr) :
    r.w i * s.w j = s.w i * r.w j := by
  have hi := h.res_B_cross g hr hm eq i
  have hj := h.res_B_cross g hr hm eq j
  have det : res (r.w i) * res (s.w j) = res (s.w i) * res (r.w j) := by
    apply mul_right_cancel₀ g.eF.resNe
    karith [hi * res (s.w j), hj * res (s.w i)]
  have hd := ((h.shot.1.price i).red.mul (g.shot.1.price j).red).high_sub_iff
    ((g.shot.1.price i).red.mul (h.shot.1.price j).red)
  by_contra hn
  exact int_low (((h.shot.1.int i).mul (g.shot.1.int j)).sub
    ((g.shot.1.int i).mul (h.shot.1.int j))) (sub_ne_zero.mpr hn) (hd.mpr det)

/-- For mixed rows, coincidence of impact squares implies coincidence of impacts. -/
lemma B_eq (hm : C.extRatio r.w ≠ 1)
    (eq : res (C.B r.w) ^ 2 = res (C.B s.w) ^ 2) :
    C.B r.w = C.B s.w := by
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_right (h.res_B_ne_neg g hr hm)
  rw [B, B, div_eq_div_iff (h.basic.F_ne h.shot _) (g.basic.F_ne g.shot _)]
  unfold G F
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  karith [h.word_proportional g hr hm he i j * (C.impact i * C.f i 0 * C.f j 0)]

lemma B_sq_eq (eq : res (C.B r.w) ^ 2 = res (C.B s.w) ^ 2) :
    C.B r.w ^ 2 = C.B s.w ^ 2 := by
  by_cases hm : C.extRatio r.w = 1
  · have hb := (h.basic.room_data h.shot g.shot hr).2
    rw [h.ratio_one.mp hm, hb, eq_comm, ← g.ratio_one, g.pure_iff, ← eq, ← hb]
    exact h.pure_iff.mp hm
  rw [h.B_eq g hr hm eq]

lemma res_ratio_eq_iff :
    res (C.extRatio r.w) = res (C.extRatio s.w) ↔
    res (C.B r.w) ^ 2 = res (C.B s.w) ^ 2 := by
  obtain ⟨ht, hb⟩ := h.basic.room_data h.shot g.shot hr
  rw [← mul_left_inj' h.res_den_ne, h.res_ratio_mul, ht, hb, g.res_ratio_mul, add_right_inj]

lemma ratio_eq_iff :
    C.extRatio r.w = C.extRatio s.w ↔ C.B r.w ^ 2 = C.B s.w ^ 2 := by
  obtain ⟨ht, hb⟩ := h.basic.room_data h.shot g.shot hr
  rw [← mul_left_inj' h.eden.ne_zero, h.ratio_mul, ht, hb, g.ratio_mul, add_right_inj]

lemma ratio_eq (eq : res (C.extRatio r.w) = res (C.extRatio s.w)) :
    C.extRatio r.w = C.extRatio s.w :=
  (h.ratio_eq_iff g hr).mpr (h.B_sq_eq g hr ((h.res_ratio_eq_iff g hr).mp eq))

lemma factor_eq (eq : res (C.factor r) = res (C.factor s)) :
    C.factor r = C.factor s := by
  unfold factor at *
  split at eq <;> rename_i er <;> split at eq <;> rename_i es
  · rw [ite_eq_left er, ite_eq_left es]
    exact h.ratio_eq g hr eq
  · rw [ite_eq_left er, ite_eq_right es, ← h.res_ratio_one, eq, RF.res_one]
  · rw [ite_eq_right er, ite_eq_left es, eq_comm, ← g.res_ratio_one, ← eq, RF.res_one]
  · rw [ite_eq_right er, ite_eq_right es]

omit hr

lemma factor_of_T (eq : res (C.T r) = res (C.T s)) :
    C.factor r = C.factor s := by
  have hrs := h.room_of_T g eq
  apply h.factor_eq g hrs
  rw [h.res_T, g.res_T, ← (h.basic.room_data h.shot g.shot hrs).1,
    div_eq_div_iff h.efactor.resNe g.efactor.resNe] at eq
  exact mul_left_cancel₀ h.etime.resNe eq.symm

lemma T_eq_of_res (eq : res (C.T r) = res (C.T s)) : C.T r = C.T s := by
  rw [T_eq, T_eq, h.factor_of_T g eq,
    (h.basic.room_data h.shot g.shot (h.room_of_T g eq)).1]

lemma I_eq_of_res (eq : res (C.T r) = res (C.T s))
    (ei : res (C.I r) = res (C.I s)) : C.I r = C.I s := by
  have ef := h.factor_of_T g eq
  rw [h.res_I, g.res_I, eq, add_right_inj, div_pow, div_pow, ef,
    div_left_inj' (pow_ne_zero _ g.efactor.resNe)] at ei
  rw [I, I, h.T_eq_of_res g eq, ef, div_pow, div_pow,
    h.B_sq_eq g (h.room_of_T g eq) ei]

end Leaf

/-! ### Coherent addition

With common slope in residue we have coherence: the slopes and
extension factors actually agree. Thus energies sum exactly as if
using a fixed factor. And the word sum, unless zero, still has an allowed
key using this factor.

We include the non-primary case here for uniformity; then all keys
are ordinary and in the same chamber.
-/

structure Coherent (C : Canopy) (r s : Key) : Prop where
  room_eq : C.room r.w = C.room s.w
  factor_eq : C.factor r = C.factor s
  mixed : C.factor r ≠ 1 → C.B r.w = C.B s.w

lemma factor_mixed (hm : C.factor r ≠ 1) :
    r.ext = true ∧ C.factor r = C.extRatio r.w := by
  unfold factor at *
  split
  · exact ⟨by assumption, rfl⟩
  · rename_i hn
    exact (hm (ite_eq_right hn)).elim

lemma Leaf.coherent (h : C.Leaf e r) (g : C.Leaf e s)
    (eq : res (C.T r) = res (C.T s)) : C.Coherent r s := by
  have hr := h.room_of_T g eq
  have ef := h.factor_of_T g eq
  refine ⟨hr, ef, fun hm => ?_⟩
  have hs : C.factor s ≠ 1 := ef ▸ hm
  rw [(factor_mixed hm).2, (factor_mixed hs).2] at ef
  exact h.B_eq g hr (by rwa [← (factor_mixed hm).2])
    ((h.res_ratio_eq_iff g hr).mp (congrArg res ef))

variable {mode : Bool}

lemma Basic.coherent_nonprimary (h : C.Basic false)
    (hr : C.Eligible false r) (hs : C.Eligible false s) : C.Coherent r s := by
  have fr : C.factor r = 1 := ite_eq_right (by simpa using hr.2)
  have fs : C.factor s = 1 := ite_eq_right (by simpa using hs.2)
  exact ⟨h.same_room hr.1 hs.1, fr.trans fs.symm, fun hm => (hm fr).elim⟩

lemma Valid.coherent {p : ℝ} (h : C.Valid pr p)
    (hr : C.Eligible pr r) (hs : C.Eligible pr s)
    (eq : res (C.T r) = res (C.T s)) : C.Coherent r s := by
  cases pr
  · exact h.basic.coherent_nonprimary hr hs
  obtain ⟨_, g⟩ := h.rooted
  exact (g.leaf hr.1).coherent (g.leaf hs.1) eq

lemma Coherent.symm (h : C.Coherent r s) : C.Coherent s r :=
  ⟨h.room_eq.symm, h.factor_eq.symm, fun hm => (h.mixed (by rwa [h.factor_eq])).symm⟩

lemma Coherent.slope (h : C.Coherent r s) (hc : C.Basic pr)
    (hr : C.Shot r.w) (hs : C.Shot s.w) : C.T r = C.T s := by
  rw [T_eq, T_eq, h.factor_eq, (hc.room_data hr hs h.room_eq).1]

lemma Basic.ratio_eq_of_B (h : C.Basic pr)
    (hw : C.Shot w) (hv : C.Shot v)
    (hr : C.room w = C.room v) (eq : C.B w = C.B v) :
    C.extRatio w = C.extRatio v := by
  unfold B at eq
  obtain ⟨ht, hb⟩ := h.room_data hw hv hr
  rw [extRatio, extRatio, ht, hb, eq]

/-! #### Net of a group -/

variable {ι : Type*} {s₀ : Finset ι}

/-- Reading off a possibly vanishing net word. -/
lemma InRoom.A_eq (h : C.InRoom v (C.room w)) (hc : C.Basic pr) (hw : C.Shot w) :
    C.A v = C.time w * C.F v 0 := by
  by_cases hz : v = 0
  · rw [A, hz, F_zero, mul_zero, mul_zero]
  rw [A, (hc.room_data (h.shot hz) hw (h.room_eq hz)).1]

lemma Basic.A_sum (h : C.Basic pr) {v : ι → Word} (hw : C.Shot w)
    (hv : ∀ i ∈ s₀, C.InRoom (v i) (C.room w)) :
    C.A (∑ i ∈ s₀, v i) = ∑ i ∈ s₀, C.A (v i) := by
  rw [(InRoom.sum hv).A_eq h hw, F_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => ((hv i hi).A_eq h hw).symm

lemma Basic.B_sum (h : C.Basic pr) {v : ι → Word} {β : K}
    (hv : ∀ i ∈ s₀, C.Shot (v i))
    (hb : ∀ i ∈ s₀, C.B (v i) = β) (hs : C.Shot (∑ i ∈ s₀, v i)) :
    C.B (∑ i ∈ s₀, v i) = β := by
  apply mul_right_cancel₀ (h.F_ne hs 0)
  rw [h.B_F hs, G_sum, F_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [← hb i hi, h.B_F (hv i hi)]

variable {l : ι → Key}

lemma coherent_energy (hc : ∀ i ∈ s₀, C.Coherent r (l i)) (φ : K) :
    (∑ i ∈ s₀, (C.row (l i).ext (l i).w).F φ) =
    C.F (∑ i ∈ s₀, (l i).w) φ * C.factor r := by
  rw [F_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [row_energy, (hc i hi).factor_eq]

lemma Basic.coherent_net (h : C.Basic pr) (hr : C.Eligible mode r)
    (hl : ∀ i ∈ s₀, C.Shot (l i).w)
    (hc : ∀ i ∈ s₀, C.Coherent r (l i)) (hne : ∑ i ∈ s₀, (l i).w ≠ 0) :
    ∃ s, s.w = ∑ i ∈ s₀, (l i).w ∧ C.Eligible mode s ∧ C.Coherent r s := by
  have hw := InRoom.sum (s := s₀) (w := fun i => (l i).w) (a := C.room r.w)
    (fun i hi => (hc i hi).room_eq.symm ▸ (hl i hi).inRoom)
  have hw' := hw.shot hne
  have er := (hw.room_eq hne).symm
  by_cases hm : C.factor r = 1
  · exact ⟨⟨_, false⟩, rfl, ⟨hw', by simp⟩, er, hm, fun n => (n hm).elim⟩
  have eb := h.B_sum hl (fun i hi => ((hc i hi).mixed hm).symm) hw'
  obtain ⟨ex, ef⟩ := factor_mixed hm
  exact ⟨⟨_, true⟩, rfl, ⟨hw', fun _ => hr.2 ex⟩, er,
    ef.trans (h.ratio_eq_of_B hr.1 hw' er eb.symm), fun _ => eb.symm⟩

end Wave.Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
