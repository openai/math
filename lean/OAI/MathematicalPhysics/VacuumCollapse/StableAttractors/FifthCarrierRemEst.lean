module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Estimates on polynomial remainders

All inputs to Rem.err and Carrier.errN should already be jet-scaled.
Carrier k parameter in these theorems is always K.val.
In the remainder estimates:
`x` cap, `r` reciprocal-denominator slot, `a` exponent for last
increments, `b` for perturbations in general.

* A general filtered-algebra lemma on evaluating the remainder expressions.
  Use for ordinary and carrier-valued inputs.
* Realization carries one evaluation to the other modulo null.
* Improved LF estimate thanks to the quadratic decomposition. When varying
  around low input, LF pays either a LF factor, or two perturbation factors.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance

open ER ER.Raw ER.Rem

variable {K : Scale}

/-! ## Applying the scaled identity -/

namespace Scale

variable {R : Type} [RCLike R]

-- begin internal

lemma cancel_dom {z : ℋ R} {w : ℋ ℝ} {u v : ℋ (Ten R)} (hz : K.Mag 0 z)
    (h : Ev (u = z • v)) : K.g.Dom u w ↔ K.g.Dom v w := by
  constructor <;> intro hu <;> dominance only [hu, hz, h]

-- end internal

/-- Transfer estimates between the polynomialized and original residual.
s = κ⁻¹, jets j f h unscaled, q already scaled. -/
public theorem scaled_dom_iff {j : ℋ (Inp R)} {u : ℋ (Ten R)} {r : ℋ R}
    (hu : Ev (IsInv j.g u)) (hr : Ev (unpack u 0 0 * r = 1))
    {s : ℋ R} {f h : ℋ (Inp R)} {q : ℋ (Ten R)}
    (hj : K.Mag 0 j.den)
    (ha : K.Mag 0 (Inp.den (j + f)))
    (hb : K.Mag 0 (Inp.den (j + f + h))) {w : ℋ ℝ} :
    K.g.Dom (s^2 • j.linF u r h + q + err (j.scale s) j.den⁻¹ (f.scale s) (h.scale s) q) w ↔
    K.g.Dom (s^2 • (Inp.acc (j + f + h) - Inp.acc (j + f)) + q) w := /-impl-/ by
  have hz := ((hj.inv.pow 2).mul ha).mul hb
  simp only [neg_zero, zero_mul, add_zero] at hz
  apply cancel_dom hz
  evt [hu, hr, hj.lo.ne_zero, ha.lo.ne_zero, hb.lo.ne_zero] with hu hr hj ha hb
  exact scaled_identity hj hu hr s f h q ha hb

end Scale

-- begin internal

/-! ## Remainder estimates

Both band-valued fields and arrays are families of algebras, with a
filtration on fields (growth exponent at fixed cap) and its weighted
version. We use the common rules to estimate expressions. -/

namespace ER.Rem

structure Filtration (S : Type) [AddCommGroup S] where
  bound : ℝ → S → Prop
  zero {a} : bound a 0
  add {a s t} : bound a s → bound a t → bound a (s + t)
  mono {a b s} : bound a s → a ≤ b → bound b s

variable {S : Type} [AddCommGroup S] {σ : Type} {a b v w e : ℝ}

lemma Filtration.of_eq (F : Filtration S) {s t : S} (h : s = t) : F.bound a (s-t) :=
  (sub_eq_zero.mpr h).symm ▸ F.zero

lemma Filtration.sum [Fintype σ] (F : Filtration S) {s : σ → S}
    (h : ∀ i, F.bound a (s i)) : F.bound a (∑ i, s i) :=
  Finset.sum_induction s _ (fun _ _ => F.add) F.zero (fun i _ => h i)

/-- Family of additive groups with a binary operation and rational constants.
Filtrations on families of elements; multiplication and constants on
each fiber. -/
structure Lab (I A : Type) [AddCommGroup A] where
  bare : Filtration (I → A)
  weight : Filtration (I → A)
  times : I → A → A → A
  gap (i x y x' y') :
    times i x y - times i x' y' = times i (x-x') y + times i x' (y-y')
  const : I → ℚ → A
  const_ok (q) : bare.bound 0 (fun i => const i q)
  product {a b x y} : bare.bound a x → bare.bound b y →
    bare.bound (a+b) (fun i => times i (x i) (y i))
  left {a b x y} : weight.bound a x → bare.bound b y →
    weight.bound (a+b) (fun i => times i (x i) (y i))
  right {a b x y} : bare.bound a x → weight.bound b y →
    weight.bound (a+b) (fun i => times i (x i) (y i))

namespace Lab
variable {I A : Type} [AddCommGroup A] (L : Lab I A)

def mul (x y : I → A) (i : I) : A := L.times i (x i) (y i)

def val (x : σ → I → A) (p : Expr σ) (i : I) : A :=
  p.eval (L.const i) (L.times i) (fun j => x j i)

lemma sub_mul {s t s' t' : I → A}
    (hs : L.bare.bound a s') (ht : L.bare.bound b t)
    (ds : L.weight.bound v (s-s')) (dt : L.weight.bound w (t-t'))
    (ev : v + b ≤ e) (ew : a + w ≤ e) :
    L.weight.bound e (L.mul s t - L.mul s' t') := by
  rw [show L.mul s t - L.mul s' t' = L.mul (s-s') t + L.mul s' (t-t')
    from funext fun _ => L.gap ..]
  exact L.weight.add (L.weight.mono (L.left ds ht) ev)
    (L.weight.mono (L.right hs dt) ew)

lemma val_bd {x : σ → I → A} (hx : ∀ i, L.bare.bound 0 (x i)) (p : Expr σ) :
    L.bare.bound 0 (L.val x p) := by
  induction p with
  | zero => exact L.bare.zero
  | const => exact L.const_ok _
  | atom => exact hx _
  | add _ _ hp hq => exact L.bare.add hp hq
  | mul _ _ hp hq => exact L.bare.mono (L.product hp hq) (zero_add _).le

lemma val_sub_bd {x y : σ → I → A}
    (hx : ∀ i, L.bare.bound 0 (x i)) (hy : ∀ i, L.bare.bound 0 (y i))
    (h : ∀ i, L.weight.bound a (x i - y i)) (p : Expr σ) :
    L.weight.bound a (L.val x p - L.val y p) := by
  induction p with
  | zero | const => exact L.weight.of_eq rfl
  | atom => exact h _
  | add p q hp hq =>
    change L.weight.bound a (L.val x p + L.val x q - (L.val y p + L.val y q))
    rw [add_sub_add_comm]
    exact L.weight.add hp hq
  | mul _ _ hp hq =>
    exact L.sub_mul (L.val_bd hy _) (L.val_bd hx _) hp hq
      (add_zero _).le (zero_add _).le

structure Tested (a b : ℝ) (x : Slot → I → A) : Prop where
  base (i) : L.bare.bound 0 (x (.base i))
  denom : L.bare.bound 0 (x .d)
  f (i) : L.bare.bound b (x (.f i))
  last (i) : L.bare.bound a (x (.last i))

/-- Remainder coefficient after pulling out the last-increment slot. -/
def coeff (i : IdS) (k : Last) : Expr Slot :=
  .sum (fun j => .mul (.atom (.pert j)) (second i k j))

variable {x y : Slot → I → A}

lemma expand (x : Slot → I → A) (i : IdS) :
    L.val x (expr i) = ∑ k, L.mul (x (.last k)) (L.val x (coeff i k)) := by
  funext t
  rw [val, expr, Expr.eval_sum, Finset.sum_apply]
  rfl

lemma expand_coeff (x : Slot → I → A) (i : IdS) (k : Last) :
    L.val x (coeff i k) = ∑ j, L.mul (x (.pert j)) (L.val x (second i k j)) := by
  funext t
  rw [val, coeff, Expr.eval_sum, Finset.sum_apply]
  rfl

variable {L}

lemma Tested.pert (hx : L.Tested a b x) (ha : a ≤ b) :
    ∀ i, L.bare.bound b (x (.pert i))
  | .f j => hx.f j
  | .last k => L.bare.mono (hx.last k) ha

lemma Tested.ok (hx : L.Tested a b x) (ha : a ≤ b) (hb : b ≤ 0) :
    ∀ i, L.bare.bound 0 (x i)
  | .base j => hx.base j
  | .d => hx.denom
  | .pert j => L.bare.mono (hx.pert ha j) hb

lemma Tested.coeff_bd (hx : L.Tested a b x) (ha : a ≤ b) (hb : b ≤ 0)
    (i : IdS) (k : Last) : L.bare.bound b (L.val x (coeff i k)) := by
  rw [expand_coeff]
  refine L.bare.sum (fun j => ?_)
  exact L.bare.mono
    (L.product (hx.pert ha j) (L.val_bd (hx.ok ha hb) _))
    (add_zero _).le

lemma Tested.err_bd (hx : L.Tested b b x) (hb : b ≤ 0)
    (h : ∀ k, L.weight.bound a (x (.last k))) (i : IdS) :
    L.weight.bound (a + b) (L.val x (expr i)) := by
  rw [expand]
  exact L.weight.sum (fun k => L.left (h k) (hx.coeff_bd le_rfl hb i k))

lemma Tested.err_sub_bd (hx : L.Tested a b x) (hy : L.Tested a b y)
    (ha : a ≤ b) (hb : b ≤ 0)
    (heq : ∀ i, x (.base i) = y (.base i)) (hd : x .d = y .d)
    (df : ∀ i, L.weight.bound v (x (.f i) - y (.f i)))
    (dl : ∀ k, L.weight.bound w (x (.last k) - y (.last k)))
    (ev : v+a ≤ e) (ew : w+b ≤ e) (i : IdS) :
    L.weight.bound e (L.val x (expr i) - L.val y (expr i)) := by
  have h (j : Slot) : L.weight.bound (e-a) (x j - y j) := by
    rcases j with (j | _ | (j | j))
    · exact L.weight.of_eq (heq j)
    · exact L.weight.of_eq hd
    · exact L.weight.mono (df j) (le_sub_iff_add_le.mpr ev)
    · exact L.weight.mono (dl j) (le_sub_iff_add_le.mpr ((add_le_add le_rfl ha).trans ew))
  rw [expand, expand, ← Finset.sum_sub_distrib]
  refine L.weight.sum (fun k => ?_)
  exact L.sub_mul (hy.last k) (hx.coeff_bd ha hb i k) (dl k)
    (L.val_sub_bd (hx.ok ha hb) (hy.ok ha hb) h _) ew (add_sub_cancel ..).le

end Lab
end ER.Rem

-- end internal

namespace View

variable {d : View K (X 4)} {x a b v w e : ℝ}

section Low

/-! ### Ordinary fields -/

variable {R : Type} [RCLike R]
    {j f h f' h' : ℋ (X 4 → Inp R)}
    {q q' : ℋ (X 4 → Ten R)}
    {r : ℋ (X 4 → R)}

-- begin internal

def lowF (R : Type) [RCLike R] (d : View K (X 4)) (x : ℝ) :
    Filtration (Cur × X 4 → R) where
  bound b s := d.Band 0 x b (fun [i : Cur] y => s (i, y))
  zero := .zero
  add := Band.add
  mono := Band.grow

def lowLab (R : Type) [RCLike R] (d : View K (X 4)) (x : ℝ) :
    Lab (Cur × X 4) R where
  times _ := (· * ·)
  gap _ _ _ _ _ := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
  const _ := algebraMap ℚ R
  bare := lowF R d.bare x
  weight := lowF R d x
  const_ok _ := Band.restrict (.const (K.const_bd _)) bare_sub_all
  product h h' := Band.mul_right h h'
  left h h' := Band.mul_right h h'
  right h h' := Band.mul_left h' h

def lowSlots (j : ℋ (X 4 → Inp R)) (r : ℋ (X 4 → R))
    (f h : ℋ (X 4 → Inp R)) (q : ℋ (X 4 → Ten R)) :
    Slot → Cur × X 4 → R :=
  fun i (t, y) => slots (@j t y) (@r t y) (@f t y) (@h t y) (@q t y) i

lemma low_test (hj : d.bare.Band 0 x 0 j) (hr : d.bare.Band 0 x 0 r)
    (hf : d.bare.Band 0 x b f) (hh : d.bare.Band 0 x a h) (hq : d.bare.Band 0 x a q) :
    (lowLab R d x).Tested a b (lowSlots j r f h q) where
  base i := hj.eval i
  denom := hr
  f i := hf.eval i
  last
    | .h i => hh.eval i
    | .q i => hq.eval i

-- end internal

/-- Weighted bound: one factor (last slot) contributes weight,
another a perturbative power. -/
public theorem err_band (hj : d.bare.Band 0 x 0 j) (hr : d.bare.Band 0 x 0 r)
    (hb : b ≤ 0)
    (hf : d.bare.Band 0 x b f) (hh : d.bare.Band 0 x b h) (hq : d.bare.Band 0 x b q)
    (hha : d.Band 0 x a h) (hqa : d.Band 0 x a q) :
    d.Band 0 x (a + b) (fun y => err (j y) (r y) (f y) (h y) (q y)) := /-impl-/ by
  refine .pi (fun i => ?_)
  refine (low_test hj hr hf hh hq).err_bd hb (a := a) ?_ i
  rintro (k | k)
  · exact hha.eval k
  · exact hqa.eval k

/-- Lipschitz bound: each product contributes differences on
last slot times perturbative power or differences on perturbations
times last-slot power. -/
public theorem err_sub_band (hj : d.bare.Band 0 x 0 j) (hr : d.bare.Band 0 x 0 r)
    (ha : a ≤ b) (hb : b ≤ 0)
    (hf : d.bare.Band 0 x b f) (hh : d.bare.Band 0 x a h) (hq : d.bare.Band 0 x a q)
    (hf' : d.bare.Band 0 x b f') (hh' : d.bare.Band 0 x a h') (hq' : d.bare.Band 0 x a q')
    (hdf : d.Band 0 x v (f - f')) (hdh : d.Band 0 x w (h - h')) (hdq : d.Band 0 x w (q - q'))
    (he : v + a ≤ e) (he' : w + b ≤ e) :
    d.Band 0 x e (fun y =>
      err (j y) (r y) (f y) (h y) (q y) - err (j y) (r y) (f' y) (h' y) (q' y)) := /-impl-/ by
  refine .pi (fun i => ?_)
  refine (low_test hj hr hf hh hq).err_sub_bd
    (low_test hj hr hf' hh' hq') ha hb (fun _ => rfl) rfl
    (fun k => hdf.eval k) ?_ he he' i
  rintro (k | k)
  · exact hdh.eval k
  · exact hdq.eval k

end Low

section High

/-! ### Carrier arrays -/

variable {α : Type} {c : ℋ (Carrier α)} {δ : ℝ}

-- begin internal

abbrev Family (α : Type) := Cur → α → X 4 → ℂ

def highF (d : View K (X 4)) (c : ℋ (Carrier α)) (x : ℝ) :
    Filtration (Family α) where
  bound b s := d.Env c x b (fun [i : Cur] => s i)
  zero := .zero
  add := Env.add
  mono := Env.mono

def highLab (hc : d.CarrierOK c δ) (hx : δ ≤ x) : Lab Cur (α → X 4 → ℂ) where
  times i := (@c i).mul (@Scale.val K i)
  gap _ _ _ _ _ := by rw [Carrier.sub_mul, Carrier.mul_sub, sub_add_sub_cancel]
  const i q := (@c i).pure (fun _ => q)
  bare := highF d.bare c x
  weight := highF d c x
  const_ok _ := Env.pure hc.bare (.restrict (.const (K.const_bd _)) bare_sub_all)
  product h h' := Env.mul h h' .right hc.bare hx
  left h h' := Env.mul h h' .right hc hx
  right h h' := Env.mul h h' .left hc hx

-- end internal

public theorem eval_env {σ : Type} (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    {s : ℋ (σ → α → X 4 → ℂ)} (hs : ∀ i : σ, d.bare.Env c x 0 (s i))
    (p : Expr σ) :
    d.bare.Env c x 0 (c.eval K.val s p) := /-impl-/
  (highLab hc hx).val_bd (x := fun j t => @s t j) hs p

public theorem realize_eval {σ : Type} (hc : d.CarrierOK c δ) (hx : δ ≤ x) (hx' : x ≤ 1)
    {s : ℋ (σ → α → X 4 → ℂ)} (hs : ∀ i : σ, d.bare.Env c x 0 (s i))
    (p : Expr σ) :
    d.bare.Null (fun y =>
      c.realize (c.eval K.val s p) y - p.val (fun i => c.realize (s i) y)) := /-impl-/ by
  induction p with
  | zero =>
    simp only [Carrier.eval, Expr.val, Expr.eval, Carrier.realize_zero, Pi.zero_apply,
      sub_zero]
    exact .zero
  | const r =>
    refine .congr .zero ?_
    evt [hc.realize_pure (fun _ => (r : ℂ))] with h
    funext y
    rw [Carrier.eval, Expr.val, Expr.eval, Expr.eval, h, eq_ratCast, sub_self]
  | atom =>
    simp only [Carrier.eval, Expr.val, Expr.eval, sub_self]
    exact .zero
  | add _ _ hp hq =>
    refine (hp.add hq).congr ?_
    evt []
    funext y
    simp only [Carrier.eval, Expr.val, Expr.eval, Carrier.realize_add, Pi.add_apply]
    rw [add_sub_add_comm]
  | mul p q hp hq =>
    have p0 := eval_env hc hx hs p
    have q0 := eval_env hc hx hs q
    have cp := (p0.realize hc.bare hx').cap.sub hp.cap
    refine ((p0.realize_mul q0 .right hc.bare).add
      ((hp.mul_right (q0.realize hc.bare hx').cap).add (hq.mul_left cp))).congr ?_
    evt []
    funext y
    simp only [Carrier.eval, Expr.val, Expr.eval, Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]
    rw [sub_mul, mul_sub, sub_add_sub_cancel _ _ _, sub_add_sub_cancel]

variable {j f h f' h' : ℋ (α → X 4 → Inp ℂ)}
    {q q' : ℋ (α → X 4 → Ten ℂ)}
    {r : ℋ (α → X 4 → ℂ)}

-- begin internal

def inSlots (j : α → X 4 → Inp ℂ) (r : α → X 4 → ℂ)
    (f h : α → X 4 → Inp ℂ) (q : α → X 4 → Ten ℂ) :
    Slot → α → X 4 → ℂ :=
  slots (fun i p y => j p y i) r
    (fun i p y => f p y i) (fun i p y => h p y i) (fun i p y => q p y i)

def highSlots (j : ℋ (α → X 4 → Inp ℂ)) (r : ℋ (α → X 4 → ℂ))
    (f h : ℋ (α → X 4 → Inp ℂ)) (q : ℋ (α → X 4 → Ten ℂ)) :
    Slot → Family α :=
  fun s t => inSlots (@j t) (@r t) (@f t) (@h t) (@q t) s

lemma high_test (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    (hj : d.bare.Env c x 0 j) (hr : d.bare.Env c x 0 r)
    (hf : d.bare.Env c x b f) (hh : d.bare.Env c x a h) (hq : d.bare.Env c x a q) :
    (highLab hc hx).Tested a b (highSlots j r f h q) where
  base i := hj.apply i
  denom := hr
  f i := hf.apply i
  last
    | .h i => hh.apply i
    | .q i => hq.apply i

-- end internal

/-- Array version of `err_band`. -/
public theorem errN_env (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    (hj : d.bare.Env c x 0 j) (hr : d.bare.Env c x 0 r)
    (hb : b ≤ 0)
    (hf : d.bare.Env c x b f) (hh : d.bare.Env c x b h) (hq : d.bare.Env c x b q)
    (hha : d.Env c x a h) (hqa : d.Env c x a q) :
    d.Env c x (a + b) (c.errN K.val j r f h q) := /-impl-/ by
  refine .pi (fun i => ?_)
  refine (high_test hc hx hj hr hf hh hq).err_bd hb (a := a) ?_ i
  rintro (k | k)
  · exact hha.apply k
  · exact hqa.apply k

/-- Array version of `err_sub_band`. -/
public theorem errN_sub_env (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    (hj : d.bare.Env c x 0 j) (hr : d.bare.Env c x 0 r)
    (ha : a ≤ b) (hb : b ≤ 0)
    (hf : d.bare.Env c x b f) (hh : d.bare.Env c x a h) (hq : d.bare.Env c x a q)
    (hf' : d.bare.Env c x b f') (hh' : d.bare.Env c x a h') (hq' : d.bare.Env c x a q')
    (hdf : d.Env c x v (f - f')) (hdh : d.Env c x w (h - h')) (hdq : d.Env c x w (q - q'))
    (he : v + a ≤ e) (he' : w + b ≤ e) :
    d.Env c x e (c.errN K.val j r f h q - c.errN K.val j r f' h' q') := /-impl-/ by
  refine .pi (fun i => ?_)
  refine (high_test hc hx hj hr hf hh hq).err_sub_bd
    (high_test hc hx hj hr hf' hh' hq') ha hb (fun _ => rfl) rfl
    (fun k => hdf.apply k) ?_ he he' i
  rintro (k | k)
  · exact hdh.apply k
  · exact hdq.apply k

/-- Realization intertwines both remainder operations modulo null fields. -/
public theorem realize_errN (hc : d.CarrierOK c δ) (hx : δ ≤ x) (hx' : x ≤ 1)
    (hj : d.bare.Env c x 0 j) (hr : d.bare.Env c x 0 r)
    (hf : d.bare.Env c x 0 f) (hh : d.bare.Env c x 0 h) (hq : d.bare.Env c x 0 q) :
    d.bare.Null (fun y =>
      c.realize (c.errN K.val j r f h q) y - err (c.realize j y) (c.realize r y)
        (c.realize f y) (c.realize h y) (c.realize q y)) := /-impl-/ by
  have ok := (high_test hc hx hj hr hf hh hq).ok le_rfl le_rfl
  refine .pi (fun i => (realize_eval hc hx hx' (s := inSlots j r f h q)
    ok (expr i)).congr ?_)
  evt []
  funext y
  have he : (fun s => c.realize (inSlots j r f h q s) y) =
      slots (c.realize j y) (c.realize r y) (c.realize f y)
        (c.realize h y) (c.realize q y) := by
    funext s
    rcases s with (_ | _ | (_ | (_ | _)))
    · exact (c.realize_apply j y _).symm
    · rfl
    · exact (c.realize_apply f y _).symm
    · exact (c.realize_apply h y _).symm
    · exact (c.realize_apply q y _).symm
  rw [he, Pi.sub_apply, Carrier.realize_apply]
  rfl

-- begin internal

/-! ## Enhanced low output bound

If the right factor is low to all powers, multiplication is ordinary
modulo null. This is true with no regular view assumption, directly
from merge behavior with a low input. -/

def OnlyLow (d : View K (X 4)) (c : ℋ (Carrier α)) (s : ℋ (α → X 4 → ℂ)) : Prop :=
  ∀ q : ℋ α, Ev (q ∈ c.charges) → Ev (q ≠ c.lf) → d.bare.Null (s q)

lemma OnlyLow.mul (hc : d.CarrierOK c δ) {s t : ℋ (α → X 4 → ℂ)}
    (hs : d.bare.Env c x a s) (ht : d.bare.Env c x b t)
    (ls : OnlyLow d c s) (lt : OnlyLow d c t) :
    OnlyLow d c (c.mul K.val s t) := by
  intro q hq hn
  refine ((hs.mul_low ht .right hc.bare lt q hq).add
    ((ls q hq hn).mul_right (ht.band _ hc.low_mem).cap)).congr ?_
  evt []
  exact funext fun _ => sub_add_cancel ..

lemma OnlyLow.val {σ : Type} (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    {z : σ → Family α}
    (hz : ∀ j, (highLab hc hx).bare.bound 0 (z j))
    (lz : ∀ j, OnlyLow d c (fun [t : Cur] => z j t)) (p : Expr σ) :
    OnlyLow d c (fun [t : Cur] => (highLab hc hx).val z p t) := by
  induction p with
  | zero => exact fun _ _ _ => .zero
  | atom => exact lz _
  | const k =>
    intro q hq hn
    refine Null.zero.congr ?_
    evt [hn]
    change 0 = c.pure _ _
    rw [Carrier.pure, ite_eq_right hn]
  | add _ _ hp hq =>
    exact fun r hr hn => (hp r hr hn).add (hq r hr hn)
  | mul p q hp hq =>
    exact OnlyLow.mul hc ((highLab hc hx).val_bd hz p)
      ((highLab hc hx).val_bd hz q) hp hq

lemma square_null {u : ℋ (X 4 → ℂ)}
    (h : d.Null u) (hw : ∀ y : ℋ (X 4), d.has y → ∃ s, K.Lo s (d.w y)) :
    (d.weigh (d.w^2)).Null u := by
  intro n b
  refine Low.intro (fun y hy => (h n b).uc y hy) (fun w hw' y hy => ?_)
  obtain ⟨s, hs⟩ := hw y hy
  refine ((h n (s+b)).jet w hw' y hy).trans ?_
  simp only [weigh, Pi.pow_apply]
  dominance only [hs]

def lowSq (d : View K (X 4)) (c : ℋ (Carrier α)) (x : ℝ) :
    Filtration (Family α) where
  bound b s := (d.weigh (d.w^2)).Band 0 x b (fun [t : Cur] => s t c.lf)
  zero := .zero
  add := Band.add
  mono := Band.grow

/-! In each product (slot × coefficient), evaluate the coefficient
also with last increments set to zero. This reference is low and the
error pays one weight, to be multiplied by one weight from the slot. -/

lemma low_product (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    (hw : ∀ y : ℋ (X 4), d.has y → ∃ s, K.Lo s (d.w y))
    {u v z : ℋ (α → X 4 → ℂ)} {l : ℝ}
    (hu : d.Env c x a u)
    (hl : (d.weigh (d.w^2)).Band 0 x l (u c.lf))
    (hz : d.bare.Env c x b z) (low : OnlyLow d c z)
    (herr : d.Env c x a (v - z)) (he : 2*a ≤ e) (he' : l+b ≤ e) :
    (d.weigh (d.w^2)).Band 0 x e (c.mul K.val u v c.lf) := by
  have hn := square_null (hu.mul_low hz .right hc low _ hc.low_mem) hw
  have hb := hl.mul_right (hz.band _ hc.low_mem)
  have hm : (d.weigh (d.w^2)).SubMul d d :=
    fun _ hy => ⟨hy, hy, .congr_right .refl (Ev.all (pow_two _).symm)⟩
  have herr' := (hu.mul herr hm (hc.weigh _) hx).band _ hc.low_mem
  rw [two_mul] at he
  refine ((herr'.grow he).add (hn.band.add (hb.grow he'))).congr ?_
  evt []
  funext y
  rw [Carrier.mul_sub, Pi.sub_apply, Pi.sub_apply, sub_add_cancel, sub_add_cancel]

-- end internal

/-- Double weighted cost for low output with j, r, f pure.
In each product, the selected last-slot factor either contributes
its low component (exponent l with double weight), or needs another
nonlow factor, hence another last-slot input. -/
public theorem errN_low (hc : d.CarrierOK c δ) (hx : δ ≤ x)
    {j f : ℋ (X 4 → Inp ℂ)} {r : ℋ (X 4 → ℂ)}
    (hw : ∀ y : ℋ (X 4), d.has y → ∃ s, K.Lo s (d.w y))
    (hj : d.bare.Band 0 x 0 j) (hr : d.bare.Band 0 x 0 r)
    (hb : b ≤ 0)
    (hf : d.bare.Band 0 x b f) (hh : d.bare.Env c x b h) (hq : d.bare.Env c x b q)
    (hha : d.Env c x a h) (hqa : d.Env c x a q) {l : ℝ}
    (hlh : (d.weigh (d.w^2)).Band 0 x l (h c.lf))
    (hlq : (d.weigh (d.w^2)).Band 0 x l (q c.lf))
    (he : 2*a ≤ e) (he' : l+b ≤ e) :
    (d.weigh (d.w^2)).Band 0 x e
      (c.errN K.val (c.pure j) (c.pure r) (c.pure f) h q c.lf) := /-impl-/ by
  let L := highLab hc hx
  let z := highSlots (c.pure j) (c.pure r) (c.pure f) h q
  have hz : L.Tested b b z :=
    high_test hc hx (.pure hc.bare hj) (.pure hc.bare hr) (.pure hc.bare hf) hh hq
  have last : ∀ k, L.weight.bound a (z (.last k))
    | .h n => hha.apply n
    | .q n => hqa.apply n
  have lastSq : ∀ k, (lowSq d c x).bound l (z (.last k))
    | .h n => hlh.eval n
    | .q n => hlq.eval n

  -- With last slots dropped, expressions are low;
  -- and we control differences with one weight.
  let z' : Slot → Family α
    | .pert (.last _) => 0
    | s => z s
  have hz' : L.Tested b b z' :=
    ⟨hz.base, hz.denom, hz.f, fun _ => L.bare.zero⟩
  have hd (s) : L.weight.bound a (z s - z' s) := by
    rcases s with (_ | _ | (_ | _)) <;>
      simp only [z', sub_self, sub_zero, L.weight.zero]
    exact last _
  have low' (s) : OnlyLow d c (fun [t : Cur] => z' s t) := by
    intro p _ hn
    refine Null.zero.congr ?_
    evt [hn]
    rcases s with (_ | _ | (_ | _)) <;>
      simp only [z', z, highSlots, inSlots, ER.Rem.slots, Carrier.pure, ite_eq_right hn] <;> rfl

  refine .pi (fun i => ?_)
  change (lowSq d c x).bound e (L.val z (expr i))
  rw [Lab.expand]
  refine (lowSq d c x).sum (fun k => ?_)
  exact low_product hc hx hw (last k) (lastSq k)
    (hz'.coeff_bd le_rfl hb i k)
    (OnlyLow.val hc hx (hz'.ok le_rfl hb) low' _)
    (L.val_sub_bd (hz.ok le_rfl hb) (hz'.ok le_rfl hb) hd _)
    he he'

end High
end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
