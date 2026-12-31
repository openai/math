module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Commute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Weight algebra for interior decay

We simultaneously treat Wide and Leg with rate monomials (`Rate`). In each
mode we have four scales `t,Q,a,b` in a certain range. In Leg `a,b` are
the additional small parameters σ, ε (in Wide dummy). We prove comparisons
by checking on exponents at the extreme rays (in log coordinates), with
a decidable test. This lets us mostly work at the level of monomials rather
than with explicit weights. We give an interface `O` for tame estimates
indexed by a monomial.

For the actual energy estimates we also need monomials with slightly
modified exponents in Leg (`cost`); these are comparable.

The specific rates used are collected in this file (`namespace Weights`).
Here τ is replaced in Leg by the
stronger ε² (we always use the stronger Leg hypotheses), and the
budget V is strengthened from σ³ θ to τ θ.

At the end we include some elementary fields and identities, and their
bounds in this language.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

open Energy (Mode Cost)

/-- Monomial exponents: t and Q powers in units of 1/500, a and b integer powers. -/
structure Expo where
  t : ℤ
  q : ℤ
  a : ℤ
  b : ℤ

instance : One Expo := ⟨⟨0, 0, 0, 0⟩⟩

instance : Mul Expo :=
  ⟨fun x y => ⟨x.t + y.t, x.q + y.q, x.a + y.a, x.b + y.b⟩⟩

instance : Inv Expo := ⟨fun x => ⟨-x.t, -x.q, -x.a, -x.b⟩⟩

instance : Pow Expo ℕ :=
  ⟨fun x k => ⟨k * x.t, k * x.q, k * x.a, k * x.b⟩⟩

/-- Range for the scale parameters. -/
structure Band (t a b : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ 1
  b_pos : 0 < b
  b_le : b ≤ a ^ 64
  late : b⁻¹ ^ 8 ≤ t

structure Box (t q a b : ℝ) : Prop extends Band t a b where
  q_lo : 1 ≤ q
  q_hi : q ≤ t

def Expo.eval (e : Expo) (t q a b : ℝ) : ℝ :=
  (a ^ (e.a : ℝ) * b ^ (e.b : ℝ)) * t ^ ((e.t : ℝ) / 500) * q ^ ((e.q : ℝ) / 500)

/-- Exponents give a monomial bounded by one. -/
def Expo.Small (e : Expo) : Prop :=
  let c := e.t + max e.q 0
  let d := 8 * c - 500 * e.b
  c ≤ 0 ∧ d ≤ 0 ∧ 64 * d - 500 * e.a ≤ 0

instance : LE Expo := ⟨fun x y => (x * y⁻¹).Small⟩

instance : DecidableLE Expo := fun x y => by
  change Decidable (x * y⁻¹).Small
  unfold Expo.Small
  dsimp only
  infer_instance

namespace Box

variable {t q a b : ℝ}

lemma q_pos (h : Box t q a b) : 0 < q := zero_lt_one.trans_le h.q_lo

lemma t_pos (h : Box t q a b) : 0 < t := h.q_pos.trans_le h.q_hi

lemma pos (h : Box t q a b) (e : Expo) : 0 < e.eval t q a b := by
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h.a_pos _)
    (Real.rpow_pos_of_pos h.b_pos _)) (Real.rpow_pos_of_pos h.t_pos _))
    (Real.rpow_pos_of_pos h.q_pos _)

lemma log (h : Box t q a b) (e : Expo) :
    Real.log (e.eval t q a b) =
      e.a * Real.log a + e.b * Real.log b +
      (e.t : ℝ) / 500 * Real.log t + (e.q : ℝ) / 500 * Real.log q := by
  have := h.t_pos
  have := h.q_pos
  have := h.a_pos
  have := h.b_pos
  rw [Expo.eval, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_rpow h.a_pos,
    Real.log_rpow h.b_pos, Real.log_rpow h.t_pos, Real.log_rpow h.q_pos] <;> positivity

lemma mul (h : Box t q a b) (x y : Expo) :
    (x * y).eval t q a b = x.eval t q a b * y.eval t q a b := by
  apply Real.log_injOn_pos (h.pos _) (mul_pos (h.pos _) (h.pos _))
  rw [Real.log_mul (h.pos _).ne' (h.pos _).ne', h.log, h.log, h.log]
  rw [show x * y = ⟨x.t + y.t, x.q + y.q, x.a + y.a, x.b + y.b⟩ from rfl]
  simp only [Int.cast_add]
  rarith

lemma inv (h : Box t q a b) (x : Expo) :
    x⁻¹.eval t q a b = (x.eval t q a b)⁻¹ := by
  apply Real.log_injOn_pos (h.pos _) (inv_pos.mpr (h.pos _))
  rw [Real.log_inv, h.log, h.log, show x⁻¹ = ⟨-x.t, -x.q, -x.a, -x.b⟩ from rfl]
  simp only [Int.cast_neg]
  rarith

lemma pow (h : Box t q a b) (x : Expo) (n : ℕ) :
    (x ^ n).eval t q a b = x.eval t q a b ^ n := by
  apply Real.log_injOn_pos (h.pos _) (pow_pos (h.pos _) _)
  rw [Real.log_pow, h.log, h.log,
    show x ^ n = ⟨n * x.t, n * x.q, n * x.a, n * x.b⟩ from rfl]
  simp only [Int.cast_mul, Int.cast_natCast]
  rarith

lemma small (h : Box t q a b) {e : Expo} (he : e.Small) : e.eval t q a b ≤ 1 := by
  have ha := Real.log_nonpos h.a_pos.le h.a_le
  have hb := Real.log_le_log h.b_pos h.b_le
  have ht := Real.log_le_log (pow_pos (inv_pos.mpr h.b_pos) _) h.late
  rw [Real.log_pow] at hb
  rw [Real.log_pow, Real.log_inv] at ht
  norm_num only [Nat.cast_ofNat] at hb ht
  let m := max e.q 0
  have hm₀ : (0 : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
  have hm : (e.q : ℝ) ≤ m := by exact_mod_cast le_max_left _ _
  obtain ⟨h₁, h₂, h₃⟩ :
      let c : ℝ := e.t + m
      let d := 8 * c - 500 * e.b
      c ≤ 0 ∧ d ≤ 0 ∧ 64 * d - 500 * e.a ≤ 0 := by
    dsimp only
    exact_mod_cast he
  apply (Real.log_nonpos_iff (h.pos _).le).mp
  rw [h.log]
  rarith [hm * Real.log_nonneg h.q_lo, hm₀ * Real.log_le_log h.q_pos h.q_hi,
    h₁ * ht, h₂ * hb, h₃ * ha]

lemma mono (h : Box t q a b) {x y : Expo} (he : x ≤ y) :
    x.eval t q a b ≤ y.eval t q a b := by
  have hh : (x * y⁻¹).Small := he
  rw [← div_le_one (h.pos y), div_eq_mul_inv, ← h.inv, ← h.mul]
  exact h.small hh

end Box

/-- Pair of monomials. -/
structure Rate where
  wide : Expo
  leg : Expo

instance : One Rate := ⟨⟨1, 1⟩⟩
instance : Mul Rate := ⟨fun x y => ⟨x.wide * y.wide, x.leg * y.leg⟩⟩
instance : Inv Rate := ⟨fun x => ⟨x.wide⁻¹, x.leg⁻¹⟩⟩
instance : Div Rate := ⟨fun x y => x * y⁻¹⟩
instance : Pow Rate ℕ := ⟨fun x k => ⟨x.wide ^ k, x.leg ^ k⟩⟩

instance : LE Rate := ⟨fun x y => x.wide ≤ y.wide ∧ x.leg ≤ y.leg⟩
instance : DecidableLE Rate := fun x y =>
  inferInstanceAs (Decidable (x.wide ≤ y.wide ∧ x.leg ≤ y.leg))

def Rate.sel (r : Rate) : Mode → Expo
| .wide => r.wide
| .leg => r.leg

lemma Rate.sel_mono (m : Mode) {x y : Rate} (h : x ≤ y) : x.sel m ≤ y.sel m := by
  cases m
  · exact h.1
  · exact h.2

/-- Parameters controlling all weights. -/
structure Params where
  mode : Mode
  a : Hy ℝ
  b : Hy ℝ

/-- Smallness parameter as function of time. -/
def Params.σ (z : Params) : Hy (ℝ → ℝ) :=
  if z.mode = .leg then fun _ => z.a else fun t => t ^ (-0.002 : ℝ)

/-- Shift of exponents to make weights suitable for energy. -/
def Params.shift (z : Params) : Hy ℝ :=
  if z.mode = .leg then z.a else 0

def Params.cost (z : Params) (x : Rate) : Hy Cost :=
  let e := x.sel z.mode
  ⟨z.a ^ (e.a : ℝ) * z.b ^ (e.b : ℝ),
    (e.t : ℝ) / 500 + z.shift, (e.q : ℝ) / 500 + z.shift⟩

/-- Parameter regime at a time. -/
structure Time (z : Params) (t : Hy ℝ) : Prop where
  band : Ev (Band t z.a z.b)
  large : Ev (1 ≤ t)
  small : z.σ t ≺ 1
  logs : z.σ t * Real.log t ≲ 1

/-- Parameter and coordinate regime at a point. -/
structure Scale (z : Params) (p : Hy (V 4)) : Prop extends Time z (t p) where
  good : Good p
  thick : Ev (1 ≤ Q p)

variable {z : Params} {p : Hy (V 4)} {x y : Rate}

/-- Evaluation of a rate, with redundant argument for type inference. -/
def Scale.r (_ : Scale z p) (x : Rate) : Hy ℝ :=
  (x.sel z.mode).eval (t p) (Q p) z.a z.b

/-- Quantity models rate. -/
def Match (h : Scale z p) (x : Rate) (a : Hy ℝ) : Prop := a ≐ h.r x

namespace Scale

variable (h : Scale z p)
include h

lemma box : Ev (Box (t p) (Q p) z.a z.b) :=
  (h.band.and (h.thick.and h.good.ev)).mono fun hi => ⟨hi.1, hi.2.1, hi.2.2.Q_le⟩

lemma pos (x : Rate) : Ev (0 < h.r x) :=
  h.box.mono fun h' => h'.pos _

lemma monoMode {m : Mode} (hm : z.mode = m) (he : x.sel m ≤ y.sel m) :
    h.r x ≲ h.r y := by
  subst m
  exact .of_le ((h.pos x).mono fun hi => hi.le) (h.box.mono fun hi => hi.mono he)

lemma mono (he : x ≤ y) : h.r x ≲ h.r y := h.monoMode rfl (Rate.sel_mono _ he)

lemma models (x : Rate) : Match h x (h.r x) := SameOrder.rfl

lemma one : Match h 1 1 := SameOrder.of_ev_eq <| h.box.mono fun _ => by
  unfold r
  rw [show Rate.sel 1 z.mode = ⟨0, 0, 0, 0⟩ by cases z.mode <;> rfl]
  simp [Expo.eval]

lemma mul (x y : Rate) : Match h (x * y) (h.r x * h.r y) :=
  SameOrder.of_ev_eq <| h.box.mono fun hi => by
    unfold r
    rw [← hi.mul]
    cases z.mode <;> rfl

lemma inv (x : Rate) : Match h x⁻¹ (h.r x)⁻¹ :=
  SameOrder.of_ev_eq <| h.box.mono fun hi => by
    unfold r
    rw [← hi.inv]
    cases z.mode <;> rfl

lemma pow (x : Rate) (k : ℕ) : Match h (x ^ k) (h.r x ^ k) :=
  SameOrder.of_ev_eq <| h.box.mono fun hi => by
    unfold r
    rw [← hi.pow]
    cases z.mode <;> rfl

end Scale

namespace Match

variable {h : Scale z p} {a b : Hy ℝ}

lemma same (ha : Match h x a) : a ≐ h.r x := ha

lemma of_same (ha : Match h x a) (he : b ≐ a) : Match h x b := he.trans ha

lemma mul (ha : Match h x a) (hb : Match h y b) : Match h (x * y) (a * b) :=
  (h.mul x y).of_same (ha.same.mul hb)

lemma inv (ha : Match h x a) : Match h x⁻¹ a⁻¹ :=
  (h.inv x).of_same ha.same.inv

lemma div (ha : Match h x a) (hb : Match h y b) : Match h (x / y) (a / b) := by
  exact ha.mul hb.inv

lemma pow (ha : Match h x a) (k : ℕ) : Match h (x ^ k) (a ^ k) :=
  (h.pow x k).of_same ⟨ha.1.pow _, ha.2.pow _⟩

lemma compare (ha : Match h x a) (hb : Match h y b) (he : x ≤ y) : a ≲ b :=
  ha.1.trans ((h.mono he).trans hb.2)

lemma compareMode (ha : Match h x a) (hb : Match h y b)
    {m : Mode} (hm : z.mode = m) (he : x.sel m ≤ y.sel m) : a ≲ b :=
  ha.1.trans ((h.monoMode hm he).trans hb.2)

lemma changeMode (ha : Match h x a) {m : Mode} (hm : z.mode = m)
    (he : x.sel m = y.sel m) : Match h y a := by
  subst m
  unfold Match Scale.r at *
  rw [← he]
  exact ha

end Match

/-! ### Specific rates -/

namespace Weights

def rtp (i : ℤ) : Rate := ⟨⟨i, 0, 0, 0⟩, ⟨i, 0, 0, 0⟩⟩
def rqp (i : ℤ) : Rate := ⟨⟨0, i, 0, 0⟩, ⟨0, i, 0, 0⟩⟩

def rt := rtp 500
def rq := rqp 500
def ra : Rate := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩
def rb : Rate := ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩⟩

/-- Index `i` is a t exponent and `j` a Q exponent, both in units of
1/500. Use separate choices in Wide and Leg; additionally in Leg powers
`l` of σ and `m` of ε. -/
def rate (i j i' j' l m : ℤ) : Rate := ⟨⟨i, j, 0, 0⟩, ⟨i', j', l, m⟩⟩

def rθ := rq / rt
def rroot := rqp 250 / rtp 250
def rσ := rate (-1) 0 0 0 1 0
def slack := rσ ^ 3
def rτ := rate (-40) 0 0 0 0 2

/-- Cost U for field. -/
def rU := rate (-220) 150 (-500) 0 (-20) 0
/-- Cost P for gradients. -/
def rP := rate (-475) (-100) (-500) (-500) (-16) 0
/-- Cost for projected gradients (P/μ). -/
def rD := rate (-490) (-60) (-500) (-375) (-6) 0

/-- Cost for inverse longitudinal. -/
def rV := rτ * rθ
/-- Null remainder size R. -/
def rR := rate (-560) 0 (-750) (-250) (-20) 0

/-- Crude cost for squared norm of η, before longitudinal improvement. -/
def rPre := rate (-150) 150 (-250) 250 0 0

/-- Cost for gauge difference. -/
def rGap := rate (-625) 0 (-1000) 0 (-1) 0

/-- Cost for differentiated gauge difference. -/
def rGradGap := rate (-1000) (-100) (-1000) (-500) (-1) 0

/-- Cost for background Ricci defect. -/
def rDefect := rσ⁻¹ / rt ^ 3

/-- Source remainder (not including defect or gauge derivative). -/
def rErr := rτ / rσ ^ 10 * rP / rt

/-- Incoming data costs. -/
def rIn := rate (-250) (-250) (-500) 0 (-1) 0
def rInGrad := rate (-500) (-500) (-500) (-500) (-1) 0

end Weights

open Weights

namespace Scale

variable (h : Scale z p)

lemma timePow (i : ℤ) {e : ℝ} (he : e = (i : ℝ) / 500) :
    Match h (rtp i) ((t p) ^ e) :=
  SameOrder.of_ev_eq <| .of_forall fun {_} => by
    unfold r
    rw [show (rtp i).sel z.mode = ⟨i, 0, 0, 0⟩ by cases z.mode <;> rfl]
    simp [Expo.eval, he]

lemma qPow (i : ℤ) {e : ℝ} (he : e = (i : ℝ) / 500) :
    Match h (rqp i) ((Q p) ^ e) :=
  SameOrder.of_ev_eq <| .of_forall fun {_} => by
    unfold r
    rw [show (rqp i).sel z.mode = ⟨0, i, 0, 0⟩ by cases z.mode <;> rfl]
    simp [Expo.eval, he]

lemma time : Match h rt (t p) := by
  simpa only [Real.rpow_one, rt] using h.timePow 500 (e := 1) (by norm_num)

lemma q : Match h rq (Q p) := by
  simpa only [Real.rpow_one, rq] using h.qPow 500 (e := 1) (by norm_num)

lemma a : Match h ra z.a :=
  SameOrder.of_ev_eq <| .of_forall fun {_} => by
    unfold r
    rw [show ra.sel z.mode = ⟨0, 0, 1, 0⟩ by cases z.mode <;> rfl]
    simp [Expo.eval]

lemma b : Match h rb z.b :=
  SameOrder.of_ev_eq <| .of_forall fun {_} => by
    unfold r
    rw [show rb.sel z.mode = ⟨0, 0, 0, 1⟩ by cases z.mode <;> rfl]
    simp [Expo.eval]

lemma theta : Match h rθ (θ p) :=
  (h.q.div h.time).of_same <| SameOrder.of_ev_eq <| h.good.ev.mono fun hi =>
    (eq_div_iff hi.t_pos.ne').mpr ((mul_comm _ _).trans (t_mul_θ _))

lemma root : Match h rroot (Real.sqrt (θ p)) :=
  ((h.qPow 250 (e := 1 / 2) (by norm_num)).div (h.timePow 250 (e := 1 / 2) (by norm_num))).of_same <|
    SameOrder.of_ev_eq <| h.good.ev.mono fun hi => by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div hi.Q_pos.le]
      exact congrArg _ ((eq_div_iff hi.t_pos.ne').mpr ((mul_comm _ _).trans (t_mul_θ _)))

lemma sigma : Match h rσ (z.σ (t p)) := by
  cases hm : z.mode with
  | wide =>
    simp only [Params.σ, hm, reduceCtorEq, ↓reduceIte]
    exact (h.timePow (-1) (by norm_num)).changeMode hm rfl
  | leg =>
    simp only [Params.σ, hm, ↓reduceIte]
    exact h.a.changeMode hm rfl

lemma gain : Match h slack ((z.σ (t p)) ^ 3) := h.sigma.pow 3

lemma tiny (he : x ≤ rσ) : h.r x ≺ 1 :=
  ((h.mono he).trans h.sigma.2).trans_strict h.small

end Scale

/-! ### Weight comparison -/

namespace Time

variable {t : Hy ℝ}

lemma sigma_pos (h : Time z t) : Ev (0 < z.σ t) := by
  unfold Params.σ
  split
  · exact h.band.mono fun hi => hi.a_pos
  · exact h.large.mono fun hi => Real.rpow_pos_of_pos (zero_lt_one.trans_le hi) _

lemma shift (h : Time z t) : Ev (0 ≤ z.shift ∧ z.shift ≤ z.σ t) :=
  h.sigma_pos.mono fun hi => by
    unfold Params.shift
    split
    next hm => simpa only [Params.σ, hm, ↓reduceIte] using (And.intro hi.le (le_refl (z.σ t)))
    · exact ⟨le_rfl, hi.le⟩

lemma expo_bound (h : Time z t) {s : Hy ℝ} (hs : Ev (1 ≤ s)) (hs' : Ev (s ≤ t)) :
    s ^ z.shift ≐ 1 := by
  have hlo := (hs.and h.shift).mono fun hi => Real.one_le_rpow hi.1 hi.2.1
  refine ⟨?_, .of_le (.of_forall fun {_} => zero_le_one) hlo⟩
  obtain ⟨C, hC⟩ := bound_one_iff.mp h.logs
  refine bound_one_iff.mpr ⟨Real.exp C, ?_⟩
  filter_upwards [hC, hs, hs', h.shift] with i hi hi₁ hi₂ hi₃
  have hp := zero_lt_one.trans_le hi₁
  rw [abs_of_pos (Real.rpow_pos_of_pos hp _), Real.rpow_def_of_pos hp, mul_comm,
    Real.exp_le_exp]
  exact (mul_le_mul hi₃.2 (Real.log_le_log hp hi₂) (Real.log_nonneg hi₁)
    (hi₃.1.trans hi₃.2)).trans (le_of_abs_le hi)

end Time

lemma Scale.cost (h : Scale z p) (x : Rate) : Match h x ((z.cost x).val p) := by
  have ht := h.expo_bound h.large (.of_forall fun {_} => le_rfl)
  have hq := h.expo_bound h.thick (h.box.mono fun hi => hi.q_hi)
  calc
    (z.cost x).val p ≐ h.r x * (t p ^ z.shift * Q p ^ z.shift) :=
      SameOrder.of_ev_eq (h.box.mono fun hi => by
        dsimp only [Cost.val, Cost.atPair, Params.cost, r, Expo.eval]
        rw [Real.rpow_add hi.t_pos, Real.rpow_add hi.q_pos]
        rarith)
    _ ≐ h.r x := by simpa only [mul_one] using (h.models x).same.mul (ht.mul hq)

namespace Time

variable {t : Hy ℝ}

lemma cost_pos (h : Time z t) (x : Rate) : Ev (0 < (z.cost x).c) :=
  h.band.mono fun hi => mul_pos (Real.rpow_pos_of_pos hi.a_pos _) (Real.rpow_pos_of_pos hi.b_pos _)

private lemma values (h : Time z t) :
    Ev (0 < z.σ t ∧ z.σ t ≤ 1 / 100 ∧
      z.shift = if z.mode = .leg then z.σ t else 0) :=
  (h.sigma_pos.and (h.small.lt_mul (C := 1 / 100) (by norm_num))).mono fun hi =>
    ⟨hi.1, by simpa using (lt_of_abs_lt hi.2).le, by unfold Params.shift Params.σ; split <;> rfl⟩

lemma hardy (h : Time z t)
    (hw : 5 ≤ x.wide.q ∧ x.wide.q ≤ 500)
    (hl : 0 ≤ x.leg.q ∧ x.leg.q ≤ 500) :
    Ev ((z.cost x).HardyOk (z.σ t) ∧ (z.cost x).β ≤ 2) := by
  filter_upwards [h.cost_pos x, h.values] with i hp hk
  obtain ⟨-, hi, he⟩ := hk
  have hr : z.σ t ≤ (z.cost x).β ∧ (z.cost x).β ≤ 2 := by
    dsimp only [Params.cost]
    rw [he]
    cases z.mode <;> simp only [Rate.sel, reduceCtorEq, ↓reduceIte]
    · have hw' : (5 : ℝ) ≤ x.wide.q ∧ (x.wide.q : ℝ) ≤ 500 := by exact_mod_cast hw
      constructor <;> rarith [hi, hw'.1, hw'.2]
    · have hl' : (0 : ℝ) ≤ x.leg.q ∧ (x.leg.q : ℝ) ≤ 500 := by exact_mod_cast hl
      constructor <;> rarith [hi, hl'.1, hl'.2]
  exact ⟨⟨hp, hr.1⟩, hr.2⟩

lemma wave (h : Time z t) (hx : x = rP ∨ x = rD) :
    Ev ((z.cost x).WaveOk z.mode (z.σ t)) := by
  filter_upwards [h.cost_pos x, h.values] with i hp hk
  obtain ⟨-, hi, he⟩ := hk
  refine ⟨hp, ?_, ?_⟩
  all_goals
    dsimp only [Params.cost]
    rw [he]
    rcases hx with rfl | rfl <;>
      cases z.mode <;>
      simp only [Rate.sel, rP, rD, rate, Int.cast_neg, Int.cast_ofNat, reduceCtorEq, ↓reduceIte] <;>
      constructor <;> rarith [hi]

end Time

/-! ### Tame calculus -/

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Tame field of a given rate. -/
def O (h : Scale z p) (w : Tiers p) (x : Rate) (f : Hy (V 4 → E)) :=
  Tame w (h.r x) f

namespace O

variable {h : Scale z p} {w : Tiers p} {f : Hy (V 4 → E)}

lemma tame (hf : O h w x f) : Tame w (h.r x) f := hf
lemma of_j (hf : J w.top (h.r x) f p) : O h w x f := Tame.of_j hf
lemma low (hf : O h w x f) : J w.lo (h.r x) f p := hf.tame.low
lemma high (hf : O h w x f) : J w.top (w.loss * h.r x) f p := hf.tame.high
lemma val (hf : O h w x f) : ‖f p‖ ≲ h.r x := hf.tame.val
lemma real {f : Hy (V 4 → ℝ)} (hf : O h w x f) : f p ≲ h.r x := hf.tame.real

lemma of_match {a : Hy ℝ} (ha : Match h x a) (hf : J w.top a f p) : O h w x f :=
  of_j (hf.mono ha.1)

lemma mono (hf : O h w x f) (he : x ≤ y) : O h w y f :=
  hf.tame.mono (h.mono he)

lemma monoMode (hf : O h w x f) {m : Mode} (hm : z.mode = m)
    (he : x.sel m ≤ y.sel m) : O h w y f :=
  hf.tame.mono (h.monoMode hm he)

lemma const {c : Hy E} (hh : ‖c‖ ≲ h.r x) : O h w x (fun _ => c) :=
  Tame.const hh

lemma std (c : E) : O h w 1 (fun _ => c) :=
  of_match h.one (.std c)

lemma zero : O h w x (fun _ => (0 : E)) :=
  Tame.zero

section
variable {g : Hy (V 4 → E)}

lemma add (hf : O h w x f) (hg : O h w x g) : O h w x (fun q => f q + g q) :=
  Tame.add hf hg

lemma neg (hf : O h w x f) : O h w x (fun q => -f q) :=
  Tame.neg hf

lemma sub (hf : O h w x f) (hg : O h w x g) : O h w x (fun q => f q - g q) :=
  Tame.sub hf hg

lemma congr (hf : O h w x f) (he : Ev (g =ᶠ[𝓝 p] f)) : O h w x g :=
  Tame.congr hf he

lemma congr_inside (hf : O h w x f)
    (he : ∀ [UIdx] (q : V 4), Inside q → g q = f q) : O h w x g :=
  Tame.congr_inside hf he

lemma congr_all (hf : O h w x f) (he : ∀ [UIdx] (q : V 4), g q = f q) : O h w x g :=
  Tame.congr_all hf he

end

lemma map (L : E →L[ℝ] F) (hf : O h w x f) : O h w x (fun q => L (f q)) :=
  Tame.map L hf

lemma sum {ι : Type*} [Fintype ι] {f : Hy (ι → V 4 → E)}
    (hh : ∀ i, O h w x (f i)) : O h w x (fun q => ∑ i, f i q) :=
  Tame.sum hh

lemma pi {ι : Type*} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (hh : ∀ i, O h w x (fun q => f q i)) : O h w x f :=
  Tame.pi hh

lemma apply {ι : Type*} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (hh : O h w x f) (i : ι) : O h w x (fun q => f q i) :=
  Tame.apply hh i

section

variable {m n : ℕ} {F : Hy (V 4 → Mat m n)}

lemma entry (hf : O h w x F) (i : Fin m) (j : Fin n) :
    O h w x (fun q => F q i j) :=
  Tame.entry hf i j

lemma matrix (hh : ∀ i j, O h w x (fun q => F q i j)) : O h w x F :=
  Tame.matrix hh

end

variable {g : Hy (V 4 → F)}

lemma bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hf : O h w x f) (hg : O h w y g) :
    O h w (x * y) (fun q => B (f q) (g q)) :=
  (hf.tame.bilinear B hg).mono (h.mul x y).1

lemma smul {f : Hy (V 4 → ℝ)} (hf : O h w x f) (hg : O h w y g) :
    O h w (x * y) (fun q => f q • g q) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

lemma mul {f g : Hy (V 4 → ℝ)} (hf : O h w x f) (hg : O h w y g) :
    O h w (x * y) (fun q => f q * g q) :=
  hf.smul hg

lemma csmul (hf : O h w x f) (a : ℝ) : O h w x (fun q => a • f q) :=
  hf.map (ContinuousLinearMap.lsmul ℝ ℝ a)

lemma div_const {f : Hy (V 4 → ℝ)} (hf : O h w x f) (a : ℝ) :
    O h w x (fun q => f q / a) :=
  (hf.csmul a⁻¹).congr_all fun _ => (div_eq_inv_mul _ _)

variable {k m n : ℕ}

lemma dot {A B : Hy (V 4 → V n)} (hA : O h w x A) (hB : O h w y B) :
    O h w (x * y) (fun q => A q ⬝ᵥ B q) :=
  hA.bilinear dotProductB hB

lemma matmul {A : Hy (V 4 → Mat k m)} {B : Hy (V 4 → Mat m n)}
    (hA : O h w x A) (hB : O h w y B) :
    O h w (x * y) (fun q => A q * B q) :=
  hA.bilinear matrixMulB hB

lemma mv {A : Hy (V 4 → Mat m n)} {v : Hy (V 4 → V n)}
    (hA : O h w x A) (hv : O h w y v) :
    O h w (x * y) (fun q => A q *ᵥ v q) :=
  hA.bilinear mulVecB hv

lemma outer {v : Hy (V 4 → V m)} {u : Hy (V 4 → V n)}
    (hv : O h w x v) (hu : O h w y u) :
    O h w (x * y) (fun q => vecMulVec (v q) (u q)) :=
  .matrix fun i j => (hv.apply i).mul (hu.apply j)

lemma trace {A : Hy (V 4 → Mat n n)} (hA : O h w x A) :
    O h w x (fun q => (A q).trace) :=
  .sum fun i => hA.entry i i

lemma bil {A : Hy (V 4 → Mat n n)} {u v : Hy (V 4 → V n)} {r : Rate}
    (hA : O h w x A) (hu : O h w y u) (hv : O h w r v) :
    O h w (y * (x * r)) (fun q => bil (A q) (u q) (v q)) :=
  hu.dot (hA.mv hv)

section

universe u
variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (V 4 → E)} {v : E}

lemma addBack (hd : O h w x (fun q => f q - v)) (hx : x ≤ 1) : O h w 1 f :=
  ((hd.mono hx).add (.std v)).congr_all fun _ => (sub_add_cancel _ _).symm

lemma near (hd : O h w x (fun q => f q - v)) (hx : x ≤ rσ) :
    Near (𝓝 v) (f p) := by
  have hh := hd.val.trans_strict (h.tiny hx)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hh.lt_mul he] with i hi
  simpa only [dist_eq_norm, abs_one, mul_one] using lt_of_abs_lt hi

lemma comp (hf : O h w 1 f) (hn : Near (𝓝 v) (f p)) {g : E → F}
    (hg : ContDiffAt ℝ ↑w.top g v) :
    O h w 1 (fun q => g (f q)) :=
  ((hf.tame.mono h.one.2).comp (.of_near hg hn)).mono h.one.1

end

end O

/-! ### Elementary fields -/

def normal (i : Fin 3) (p : V 4) := n p i

lemma tangent_dot (i : Fin 3) (p : V 4) : tangent i p ⬝ᵥ η p = 0 := by
  simp [tangent_eq, add_dotProduct, smul_dotProduct, η]

lemma eta_eta (p : V 4) : eta 4 *ᵥ η p = L p := by
  funext i
  rw [eta, mulVec_diagonal]
  cases i using Fin.cases <;> simp [η, L]

lemma bil_eta (p : V 4) : bil (eta 4) (η p) (η p) = -θ p := by
  unfold bil
  rw [eta_eta, η, L, dotProduct, Fin.sum_univ_succ, θ, dotProduct]
  simp only [tx_zero, tx_succ]
  rarith

lemma wave_coord (A : Mat 4 4) (p : V 4) (i : Fin 4) :
    wavePrincipal A (fun y => y i) p = 0 := by
  have eq j : pd j (fun y : V 4 => y i) = fun _ => if i = j then 1 else 0 :=
    funext fun _ => pd_proj i
  simp only [wavePrincipal, eq, pd_const, smul_zero, Finset.sum_const_zero]

namespace Inside
open SmoothBranching.Extensions

variable {p : V 4} {m : WithTop ℕ∞}

lemma cd_η (hp : Inside p) : ContDiffAt ℝ m η p :=
  contDiffAt_const.tx hp.cd_n

lemma diff_η (hp : Inside p) : DifferentiableAt ℝ η p :=
  hp.cd_η.differentiableAt one_ne_zero

lemma cd_normal (hp : Inside p) (i : Fin 3) : ContDiffAt ℝ m (normal i) p :=
  contDiffAt_pi.mp hp.cd_n i

lemma scale_normal (hp : Inside p) (i : Fin 3) : Z 0 (normal i) p = 0 := by
  have e := Z_map (i := 0) (ContinuousLinearMap.proj i) hp.diff_n
  rw [hp.scale_n, map_zero] at e
  exact e

lemma scale_η (hp : Inside p) : Z 0 η p = 0 := by
  funext i
  change (ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ) (Z 0 η p) = 0
  rw [← Z_map _ hp.diff_η]
  cases i using Fin.cases
  · exact Z_const (-1)
  · exact hp.scale_normal _

lemma orth (hp : Inside p) (i : Fin 3) :
    bil (eta 4) (grad (normal i) p) (η p) = 0 := by
  have e : t p • L p = p := by
    rw [L, ← tx_smul, smul_n hp.t_pos.ne', mul_one]
    exact tx_sp p
  rw [bil, eta_eta, grad_dot]
  apply (smul_eq_zero_iff_right hp.t_pos.ne').mp
  rw [← map_smul, e]
  exact hp.scale_normal i

lemma wave_normal (hp : Inside p) (i : Fin 3) {A : Mat 4 4} (hA : A.IsSymm) :
    wavePrincipal A (normal i) p =
      (t p)⁻¹ * (-(2 * bil A (grad (normal i) p) (grad t p))) := by
  have he : (fun q => t q • normal i q) =ᶠ[𝓝 p] (fun q => q i.succ) :=
    hp.eventually.mono fun _ h => mul_n h.t_pos.ne' i
  have e := wavePrincipal_congr A he
  have wt : wavePrincipal A t p = 0 := wave_coord _ _ 0
  rw [wavePrincipal_smul A hA cd_t (hp.cd_normal i), wt, wave_coord, zero_smul, add_zero,
    ← grad_dot] at e
  exact (eq_inv_mul_iff_mul_eq₀ hp.t_pos.ne').mpr (eq_neg_of_add_eq_zero_left e)

end Inside

namespace O

variable {h : Scale z p} {w : Tiers p}

lemma normal (i : Fin 3) : O h w 1 (normal i) :=
  .of_match h.one (h.good.j_n.apply i)

lemma tangent (i : Fin 3) : O h w 1 (tangent i) :=
  .of_match h.one (h.good.j_tangent i)

lemma eta : O h w 1 η :=
  .of_match h.one h.good.j_η

lemma theta : O h w rθ θ :=
  .of_match h.theta h.good.j_θ

lemma invTime : O h w rt⁻¹ (fun q => (t q)⁻¹) :=
  .of_match h.time.inv h.good.j_t_inv

lemma pd_n (i : Fin 4) : O h w rt⁻¹ (pd i n) := by
  let v : V 4 := Pi.single i 1
  have hn : O h w 1 n := .of_match h.one h.good.j_n
  have ha := invTime.smul ((std (sp v)).sub (hn.csmul (t v)))
  exact ha.congr_inside fun _ hi => hi.fderiv_n v

lemma pd_η (i : Fin 4) : O h w rt⁻¹ (pd i η) := by
  apply pi
  intro j
  have eq q (hi : Inside q) : pd i η q = tx 0 (pd i n q) := by
    unfold η
    rw [pd_tx (differentiableAt_const (-1 : ℝ)) hi.diff_n, pd_const]
  cases j using Fin.cases with
  | zero => exact zero.congr_inside fun _ hi => by rw [eq _ hi, tx_zero]
  | succ j => exact ((pd_n i).apply j).congr_inside fun _ hi => by rw [eq _ hi, tx_succ]

lemma grad_normal (i : Fin 3) : O h w rt⁻¹ (grad (LR.normal i)) :=
  .pi fun j =>
    ((pd_n j).apply i).congr_inside fun _ hi => pd_apply hi.diff_n i

lemma wave_normal {A : Hy (V 4 → Mat 4 4)} (hA : O h w 1 A)
    (hs : Ev (∀ᶠ q in 𝓝 p, (A q).IsSymm)) (i : Fin 3) :
    O h w (rt⁻¹ ^ 2) (fun q => wavePrincipal (A q) (LR.normal i) q) := by
  have dt : O h w 1 (grad t) :=
    .pi fun j => (std _).congr_all fun q => pd_t j q
  refine (invTime.mul (((hA.bil (grad_normal i) dt).csmul 2).neg)).congr ?_
  exact (hs.and h.good.still).mono fun hi =>
    (hi.1.and hi.2).mono fun _ hq => hq.2.wave_normal i hq.1

end O

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
