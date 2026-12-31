module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculating with sections on an exit panel

For the metric estimates in ADd and ADS exit. We will work in
rescaled coordinates, called panels, expanding at the exit-depth
scale (with an additional scale in retarded time).

* `Env`: a setting for estimates.
* `Rate`: the powers used in the estimates.
* `Sec`: an algebra of moderate sections. Sections have moderately
  bounded jets through order n+1 on a monad.
* `Costs`: price estimates on sections. Jets through order n are
  cheap after accounting for the indicated powers.
* A congruence relation: sections differing negligibly. By interpolation
  this preserves prices; it needs only be checked on values.

So for example we can use frame laws (with negligible errors) to
calculate algebraically. And the calculations can indeed be used
for high-order, not just value, estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

/-! ### Negligible values give negligible jets -/

theorem depth_gap (z : Depth) : 1 ≺[z.cheap] z.R := z.gap
theorem depth_large (z : Depth) : 1 ≺ z.R := by ugrow [z.gap]

private theorem huge_zero {x : Hy ℝ} (h : 1 ≺ x) (hp : Ev (0 < x)) : Huge 0 x := by
  intro y hy
  obtain ⟨c, he⟩ := std_zero_iff.mp hy
  ugrow [h, hp, he]

theorem depth_mild (z : Depth) : z.R ≐[z.large] 1 :=
  (huge_zero (depth_large z) z.positive).same_poly

theorem depth_compare (z : Depth) : z.cheap ≤ z.large := by
  have hh : Huge 0 z.h⁻¹ := huge_zero (by ugrow [z.h_pos, z.tiny]) (by ugrow [z.h_pos])
  have hk : z.h⁻¹ ≲ z.R := by ugrow [z.gap, hh.same_poly]
  exact (hh.poly_le_iff (Budget.poly_powers ..)).mpr (by ugrow [hk,
    (show z.R ≐[Budget.poly 0 z.R] 1 from depth_mild z)])

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Promote negligible values to negligible jets on a monad. -/
theorem promote {z : Depth} {u : Hy (E → F)} {x : Hy E} {n : ℕ}
    (values : ∀ y : Hy E, ‖y - x‖ ≺ 1 → ‖u y‖ ≺[z.large] 1)
    (moderate : ∀ y : Hy E, ‖y - x‖ ≺ 1 → JetAt z.large (n + 1) 1 u y) :
    jnorm n u x ≺[z.large] 1 := by
  have center : Ev (x ∈ Metric.ball x z.R⁻¹) :=
    z.positive.mono fun h => Metric.mem_ball_self (inv_pos.mpr h)
  have close (y : Hy E) (hy : Ev (y ∈ Metric.ball x z.R⁻¹)) : ‖y - x‖ ≺ 1 := by
    have hb : Ev (‖y - x‖ < z.R⁻¹) := hy.mono fun h => (mem_ball_iff_norm.mp h)
    ugrow [hb, depth_large z]
  have bottom : 1 ≲[z.large] z.R⁻¹ := by ugrow [depth_mild z]
  have cone := (InterpCone.of_ball center).scale bottom
  have little : jnorm n u x ≺₀[z.large] 1 :=
    cone.jnorm_little (.const (n+1))
      (fun y hy => (values y (close y hy)).little)
      (fun y hy => moderate y (close y hy)) (.of_forall (Nat.lt_succ_self n))
  ugrow [little]

/-! ### Environment -/

structure Env where
  m : Model
  k : ℕ∞ω
  ρ : ℝ
  δ : ℝ
  z : Depth
  f : Hy Rig
  blend : Blend m k ρ z f
  pad : m.Pad k ρ δ
  p : Hy (V 4 → V 4)
  x : Hy (V 4)
  u : Hy ℝ
  pos : Ev (0 < u)
  lower : 1 ≲ u
  upper : u ≲ z.R
  n : ℕ
  room : (↑(n + 16) : ℕ∞ω) ≤ k

namespace Env

variable (e : Env)

abbrev l := e.m.sl
abbrev a := padding e.δ

def Nbh (y : Hy (V 4)) : Prop :=
  ‖y - e.x‖ ≺ 1

theorem here : e.Nbh e.x := by simp only [Nbh, sub_self, norm_zero]; ugrow []

theorem move {y y' : Hy (V 4)} (hy : e.Nbh y) (d : ‖y' - y‖ ≺ 1) : e.Nbh y' := by
  have h : Ev (‖y' - e.x‖ ≤ ‖y' - y‖ + ‖y - e.x‖) :=
    Eventually.of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
  unfold Nbh at hy ⊢
  ugrow [h, d, hy]

/-- For paying one more derivative. -/
def Extra : Prop := (↑((e.n + 1) + 16) : ℕ∞ω) ≤ e.k

def up (h : e.Extra) : Env := { e with n := e.n+1, room := h }

end Env

/-! ### Rates -/

def Rate := Multiplicative (ℤ × ℤ)
deriving CommGroup, PartialOrder, DecidableEq

namespace Rate

def mk (a b : ℤ) : Rate := Multiplicative.ofAdd (a, b)
def a (r : Rate) : ℤ := (Multiplicative.toAdd r).1
def b (r : Rate) : ℤ := (Multiplicative.toAdd r).2

instance (r s : Rate) : Decidable (r ≤ s) :=
  inferInstanceAs (Decidable (r.a ≤ s.a ∧ r.b ≤ s.b))

instance : IsOrderedMonoid Rate where
  mul_le_mul_left _ _ h t :=
    ⟨add_le_add_left h.1 t.a, add_le_add_left h.2 t.b⟩

/-- Exit depth. -/
def R := mk 1 1
/-- Retarded scale. -/
def U := mk 0 1
/-- Inverse depth. -/
def Z := R⁻¹
/-- Inverse retarded scale. -/
def S := U⁻¹

end Rate

namespace Env

/-- A rate is represented by `(R/U)^a * U^b`, so comparisons
are effective just using that both bases are bounded below. -/
def amount (e : Env) (r : Rate) : Hy ℝ := (e.z.R / e.u) ^ r.a * e.u ^ r.b

variable (e : Env) (r s : Rate)
open Rate

theorem amount_one [UIdx] : e.amount 1 = 1 := by
  change _ ^ (0:ℤ) * _ ^ (0:ℤ) = 1
  rw [zpow_zero, zpow_zero, one_mul]

theorem amount_pos : Ev (0 < e.amount r) := by
  filter_upwards [e.z.positive, e.pos] with i hr hu
  dsimp [amount]
  positivity

theorem amount_mul : Ev (e.amount (r*s) = e.amount r * e.amount s) := by
  filter_upwards [e.z.positive, e.pos] with i hr hu
  dsimp [amount]
  rw [show (r*s).a = r.a+s.a from rfl, show (r*s).b = r.b+s.b from rfl,
    zpow_add₀ (div_pos hr hu).ne', zpow_add₀ hu.ne']
  exact mul_mul_mul_comm ..

theorem amount_inv [UIdx] : e.amount r⁻¹ = (e.amount r)⁻¹ := by
  dsimp [amount]
  rw [show r⁻¹.a = -r.a from rfl, show r⁻¹.b = -r.b from rfl, zpow_neg, zpow_neg, mul_inv]

theorem amount_u [UIdx] : e.amount U = e.u := by
  dsimp [amount]
  rw [show U.a = 0 from rfl, show U.b = 1 from rfl, zpow_zero, zpow_one, one_mul]

theorem amount_r : Ev (e.amount R = e.z.R) := by
  filter_upwards [e.pos] with i h
  dsimp [amount]
  rw [show R.a = 1 from rfl, show R.b = 1 from rfl, zpow_one, zpow_one,
    div_mul_cancel₀ _ h.ne']

private theorem zpow_mono {x : Hy ℝ} (hx : 1 ≲ x)
    {a b : ℤ} (hab : a ≤ b) : x ^ a ≲ x ^ b := by
  obtain ⟨n, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hp := hx.pow n
  simp only [one_pow] at hp
  have hn : Ev (x ≠ 0) := by ugrow [hx]
  have h : Ev (x ^ b = x ^ a * x ^ n) :=
    hn.mono fun hn => by
      rw [show b = a+n by omega, zpow_add₀ hn, zpow_natCast]
  ugrow [h, hp]

private theorem zpow_mild {b : Budget} {x : Hy ℝ}
    (hx : x ≐[b] 1) (a : ℤ) : x ^ a ≐[b] 1 := by
  have h (n : ℕ) : x ^ n ≐[b] 1 :=
    ⟨by simpa using hx.1.pow n, by simpa using hx.2.pow n⟩
  cases a with
  | ofNat n => exact h n
  | negSucc n =>
    simp only [zpow_negSucc]
    ugrow [h (n+1)]

theorem amount_mono {r s : Rate} (h : r ≤ s) : e.amount r ≲ e.amount s :=
  (zpow_mono (x := e.z.R / e.u) (by ugrow [e.lower, e.upper]) h.1).mul
    (zpow_mono e.lower h.2)

theorem amount_mild : e.amount r ≐[e.z.large] 1 := by
  unfold amount
  ugrow [zpow_mild (b := e.z.large) (x := e.z.R / e.u)
      (by ugrow [e.lower, e.upper, depth_mild e.z]) r.a,
    zpow_mild (b := e.z.large) (x := e.u)
      (by ugrow [e.lower, e.upper, depth_mild e.z]) r.b]

theorem through {P : Hy (V 4 → Prop)}
    (h : ∀ y : Hy (V 4), e.Nbh y → Ev (P y)) {y : Hy (V 4)} (hy : e.Nbh y) :
    Ev (∀ᶠ t in 𝓝 y, P t) := by
  have a : Ev (∀ t ∈ Metric.ball y e.z.R⁻¹, P t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => h t (e.move hy ?_)
    have d : Ev (‖t - y‖ < e.z.R⁻¹) := ht.mono fun h => mem_ball_iff_norm.mp h
    ugrow [d, depth_large e.z]
  filter_upwards [a, e.z.positive] with i ha hr
  exact mem_of_superset (Metric.ball_mem_nhds _ (inv_pos.mpr hr)) (fun t ht => ha t ht)

end Env

/-! ### Sections -/

structure Sec (e : Env) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  run : Hy (V 4 → E)
  good {y : Hy (V 4)} : e.Nbh y →
    JetAt e.z.large (e.n+1) 1 run y

namespace Sec

variable {e : Env} {y : Hy (V 4)} {r s : Rate}

theorem ext {u v : Sec e E} (h : @u.run = @v.run) : u = v := by
  cases u; cases v; cases h; rfl

theorem ext_run {u v : Sec e E}
    (h : ∀ [UIdx] (t : V 4), u.run t = v.run t) : u = v :=
  ext (funext fun _ => funext h)

theorem diff (u : Sec e E) (hy : e.Nbh y) : Ev (DifferentiableAt ℝ u.run y) :=
  (u.good hy).cd.mono fun h => h.differentiableAt (by simp)

def fixed (v : E) : Sec e E :=
  ⟨fun _ => v, fun _ => JetAt.const (by ugrow [])⟩

instance : Zero (Sec e E) := ⟨fixed 0⟩
instance : One (Sec e ℝ) := ⟨fixed 1⟩
instance : Add (Sec e E) :=
  ⟨fun u v => ⟨fun y => u.run y + v.run y, fun h => (u.good h).add (v.good h)⟩⟩
instance : Neg (Sec e E) :=
  ⟨fun u => ⟨fun y => -u.run y, fun h => (u.good h).neg⟩⟩
instance : Sub (Sec e E) :=
  ⟨fun u v => ⟨fun y => u.run y - v.run y, fun h => (u.good h).sub (v.good h)⟩⟩
instance : SMul (Sec e ℝ) (Sec e E) :=
  ⟨fun c u => ⟨fun y => c.run y • u.run y, fun h =>
    ((c.good h).smul (u.good h) (.const _)).mono (by ugrow [])⟩⟩
instance : Mul (Sec e ℝ) := ⟨(· • ·)⟩

section
variable [UIdx] (t : V 4) (x : E) (u v : Sec e E) (a b : Sec e ℝ)

@[simp] theorem fixed_run : (fixed (e := e) x).run t = x := rfl
@[simp] theorem zero_run : (0 : Sec e E).run t = 0 := rfl
@[simp] theorem one_run : (1 : Sec e ℝ).run t = 1 := rfl

@[simp] theorem add_run : (u + v).run t = u.run t + v.run t := rfl
@[simp] theorem sub_run : (u - v).run t = u.run t - v.run t := rfl
@[simp] theorem neg_run : (-u).run t = -u.run t := rfl
@[simp] theorem smul_run : (a • u).run t = a.run t • u.run t := rfl
@[simp] theorem mul_run : (a * b).run t = a.run t * b.run t := rfl

end

instance : AddCommGroup (Sec e E) where
  add_assoc u v w := ext_run fun t => add_assoc (u.run t) (v.run t) (w.run t)
  zero_add u := ext_run fun t => zero_add (u.run t)
  add_zero u := ext_run fun t => add_zero (u.run t)
  neg_add_cancel u := ext_run fun t => neg_add_cancel (u.run t)
  sub_eq_add_neg u v := ext_run fun t => sub_eq_add_neg (u.run t) (v.run t)
  add_comm u v := ext_run fun t => add_comm (u.run t) (v.run t)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem good_pow (u : Sec e ℝ) (hy : e.Nbh y) (m : ℕ) :
    JetAt e.z.large (e.n+1) 1 (fun t => u.run t ^ m) y := by
  induction m with
  | zero => simp only [pow_zero]; exact JetAt.const (by ugrow [])
  | succ m ih =>
    simp only [pow_succ]
    exact (ih.mul (u.good hy) (.const _)).mono (by ugrow [])

def pow (u : Sec e ℝ) (m : ℕ) : Sec e ℝ :=
  ⟨fun t => u.run t ^ m, fun h => good_pow u h m⟩

instance : CommRing (Sec e ℝ) where
  mul_assoc a b c := ext_run fun t => mul_assoc (a.run t) (b.run t) (c.run t)
  one_mul a := ext_run fun t => one_mul (a.run t)
  mul_one a := ext_run fun t => mul_one (a.run t)
  npow n u := pow u n
  npow_zero u := ext_run fun t => pow_zero (u.run t)
  npow_succ n u := ext_run fun t => pow_succ (u.run t) n
  left_distrib a b c := ext_run fun t => mul_add (a.run t) (b.run t) (c.run t)
  right_distrib a b c := ext_run fun t => add_mul (a.run t) (b.run t) (c.run t)
  zero_mul a := ext_run fun t => zero_mul (a.run t)
  mul_zero a := ext_run fun t => mul_zero (a.run t)
  mul_comm a b := ext_run fun t => mul_comm (a.run t) (b.run t)
  natCast n := fixed n
  intCast z := fixed z
  natCast_zero := ext_run fun _ => Nat.cast_zero (R := ℝ)
  natCast_succ n := ext_run fun _ => Nat.cast_succ (R := ℝ) n
  intCast_ofNat n := ext_run fun _ => Int.cast_natCast (R := ℝ) n
  intCast_negSucc n := ext_run fun _ => Int.cast_negSucc (R := ℝ) n

@[simp] theorem pow_run [UIdx] (t : V 4) (u : Sec e ℝ) (m : ℕ) :
    (u ^ m).run t = u.run t ^ m := rfl

@[simp] theorem natCast_run [UIdx] (t : V 4) (m : ℕ) :
    (m : Sec e ℝ).run t = m := rfl

@[simp] theorem ofNat_run [UIdx] (t : V 4) (m : ℕ) [m.AtLeastTwo] :
    (ofNat(m) : Sec e ℝ).run t = ofNat(m) := rfl

instance : Module (Sec e ℝ) (Sec e E) where
  one_smul u := ext_run fun t => one_smul ℝ (u.run t)
  mul_smul a b u := ext_run fun t => mul_smul (a.run t) (b.run t) (u.run t)
  smul_zero a := ext_run fun t => smul_zero (a.run t)
  smul_add a u v := ext_run fun t => smul_add (a.run t) (u.run t) (v.run t)
  add_smul a b u := ext_run fun t => add_smul (a.run t) (b.run t) (u.run t)
  zero_smul u := ext_run fun t => zero_smul ℝ (u.run t)

def eval [UIdx] (t : V 4) : Sec e E →+ E :=
  ⟨⟨fun u => u.run t, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem sum_run [UIdx] (t : V 4) {ι : Type*}
    (s : Finset ι) (u : ι → Sec e E) :
    (∑ i ∈ s, u i).run t = ∑ i ∈ s, (u i).run t :=
  map_sum (eval t) u s

section Act

variable (L M : Sec e (E →L[ℝ] F)) (u v : Sec e E) (a : Sec e ℝ)

/-- Pointwise application of linear maps. -/
def act (L : Sec e (E →L[ℝ] F)) (u : Sec e E) : Sec e F :=
  ⟨fun t => L.run t (u.run t), fun h =>
    ((L.good h).clm_apply (u.good h) (.const _)).mono (by ugrow [])⟩

scoped infixl:75 " ◆ " => SmoothBranching.ADS.Exit.Pilot.Sec.act

@[simp] theorem act_run [UIdx] (t : V 4) : (L ◆ u).run t = L.run t (u.run t) := rfl

theorem act_zero : L ◆ 0 = 0 := ext_run fun t => map_zero (L.run t)
theorem act_add : L ◆ (u + v) = L ◆ u + L ◆ v :=
  ext_run fun t => map_add (L.run t) (u.run t) (v.run t)
theorem act_sub : L ◆ (u - v) = L ◆ u - L ◆ v :=
  ext_run fun t => map_sub (L.run t) (u.run t) (v.run t)
theorem act_neg : L ◆ (-u) = -(L ◆ u) :=
  ext_run fun t => map_neg (L.run t) (u.run t)
theorem act_smul : L ◆ (a • u) = a • (L ◆ u) :=
  ext_run fun t => (L.run t).map_smul (a.run t) (u.run t)

theorem zero_act : (0 : Sec e (E →L[ℝ] F)) ◆ u = 0 := ext_run fun _ => rfl
theorem add_act : (L+M) ◆ u = L ◆ u + M ◆ u := ext_run fun _ => rfl
theorem sub_act : (L-M) ◆ u = L ◆ u - M ◆ u := ext_run fun _ => rfl
theorem neg_act : (-L) ◆ u = -(L ◆ u) := ext_run fun _ => rfl
theorem smul_act : (a • L) ◆ u = a • (L ◆ u) := ext_run fun _ => rfl

variable {ι : Type*} (s : Finset ι)

theorem act_sum (g : ι → Sec e E) :
    L ◆ (∑ i ∈ s, g i) = ∑ i ∈ s, L ◆ g i :=
  ext_run fun t => by simp only [act_run, sum_run, map_sum]

theorem sum_act (g : ι → Sec e (E →L[ℝ] F)) :
    (∑ i ∈ s, g i) ◆ u = ∑ i ∈ s, g i ◆ u :=
  ext_run fun t => by simp only [act_run, sum_run, sum_apply]

end Act

/-! ### Calculation modulo negligible errors -/

/-- Section equivalence, just negligible difference of values on
the monad. -/
def Matches (u v : Sec e E) : Prop :=
  ∀ y : Hy (V 4), e.Nbh y → ‖u.run y - v.run y‖ ≺[e.z.large] 1

scoped infix:50 " ≗ " => SmoothBranching.ADS.Exit.Pilot.Sec.Matches

variable {u v w : Sec e E}

@[refl] theorem Matches.refl (u : Sec e E) : u ≗ u :=
  fun _ _ => by simp only [sub_self, norm_zero]; ugrow []

theorem Matches.of_eq (h : u = v) : u ≗ v := h ▸ .refl _

@[symm] theorem Matches.symm (h : u ≗ v) : v ≗ u := by
  intro y hy
  simpa only [norm_sub_rev] using h y hy

theorem Matches.trans (h : u ≗ v) (k : v ≗ w) : u ≗ w := by
  intro y hy
  have g : Ev (‖u.run y - w.run y‖ ≤ ‖u.run y - v.run y‖ + ‖v.run y - w.run y‖) :=
    Eventually.of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
  ugrow [g, h y hy, k y hy]

instance : IsTrans (Sec e E) Matches := ⟨fun _ _ _ => Matches.trans⟩
instance : Std.Symm (α := Sec e E) Matches := ⟨fun _ _ => Matches.symm⟩

theorem Matches.of_exact (h : ∀ y : Hy (V 4), e.Nbh y → Ev (u.run y = v.run y)) : u ≗ v := by
  intro y hy
  have hz : Ev (‖u.run y - v.run y‖ = 0) :=
    (h y hy).mono fun h => by rw [h, sub_self, norm_zero]
  ugrow [hz]

theorem Matches.value (h : u ≗ 0) (hy : e.Nbh y) : ‖u.run y‖ ≺[e.z.large] 1 := by
  simpa only [zero_run, sub_zero] using h y hy

@[gcongr] theorem Matches.neg (h : u ≗ v) : -u ≗ -v := by
  intro y hy
  simpa only [neg_run, neg_sub_neg] using h.symm y hy

private theorem add_right (h : u ≗ v) (w : Sec e E) : u + w ≗ v + w := by
  intro y hy
  simpa only [add_run, add_sub_add_right_eq_sub] using h y hy

@[gcongr] theorem Matches.add {p q : Sec e E} (h : u ≗ v) (k : p ≗ q) :
    u + p ≗ v + q :=
  (add_right h _).trans (by rw [add_comm v p, add_comm v q]; exact add_right k _)

@[gcongr] theorem Matches.sub {p q : Sec e E} (h : u ≗ v) (k : p ≗ q) :
    u - p ≗ v - q := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

@[gcongr] theorem Matches.sum {ι : Type*} {s : Finset ι} {u v : ι → Sec e E}
    (h : ∀ i ∈ s, u i ≗ v i) : ∑ i ∈ s, u i ≗ ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[gcongr] theorem Matches.smul {a b : Sec e ℝ} (h : a ≗ b) (k : u ≗ v) :
    a • u ≗ b • v := by
  refine Matches.trans (v := b • u) ?_ ?_
  · intro y hy
    simp only [smul_run, ← sub_smul, norm_smul]
    ugrow [h y hy, (u.good hy).val]
  · intro y hy
    simp only [smul_run, ← smul_sub, norm_smul]
    ugrow [(b.good hy).val, k y hy]

@[gcongr] theorem Matches.mul {a b c d : Sec e ℝ} (h : a ≗ b) (k : c ≗ d) :
    a*c ≗ b*d := h.smul k

@[gcongr] theorem Matches.pow {a b : Sec e ℝ} (h : a ≗ b) (m : ℕ) : a^m ≗ b^m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul h

@[gcongr] theorem Matches.act {L M : Sec e (E →L[ℝ] F)} (h : L ≗ M) (k : u ≗ v) :
    L ◆ u ≗ M ◆ v := by
  refine Matches.trans (v := M ◆ u) ?_ ?_
  · intro y hy
    have b : Ev (‖(L ◆ u).run y - (M ◆ u).run y‖ ≤ ‖L.run y - M.run y‖ * ‖u.run y‖) :=
      Eventually.of_forall fun _ => (L.run y - M.run y).le_opNorm _
    ugrow [b, h y hy, (u.good hy).val]
  · intro y hy
    have b : Ev (‖(M ◆ u).run y - (M ◆ v).run y‖ ≤ ‖M.run y‖ * ‖u.run y - v.run y‖) :=
      Eventually.of_forall fun _ => by
        rw [act_run, act_run, ← map_sub]
        exact (M.run y).le_opNorm _
    ugrow [b, (M.good hy).val, k y hy]

theorem Matches.map (h : u ≗ v) (L : E →L[ℝ] F) :
    fixed L ◆ u ≗ fixed L ◆ v := (Matches.refl _).act h

/-! ### Pricing -/

/-- A price estimate on the monad. -/
structure Costs (u : Sec e E) (r : Rate) : Prop where
  jet {y : Hy (V 4)} : e.Nbh y →
    JetAt e.z.cheap e.n (e.amount r) u.run y

scoped infix:50 " ◁ " => SmoothBranching.ADS.Exit.Pilot.Sec.Costs

namespace Costs

theorem val (h : u ◁ r) (hy : e.Nbh y) : ‖u.run y‖ ≲[e.z.cheap] e.amount r :=
  (h.jet hy).val

theorem adapt (h : u ◁ r) (hle : e.amount r ≲[e.z.cheap] e.amount s) : u ◁ s :=
  ⟨fun hy => (h.jet hy).mono hle⟩

theorem weaken (h : u ◁ r) (hle : r ≤ s := by decide) : u ◁ s :=
  h.adapt (by ugrow [e.amount_mono hle])

theorem unit (h : u ◁ 1) (hy : e.Nbh y) :
    JetAt e.z.cheap e.n 1 u.run y := by
  simpa only [Env.amount_one] using h.jet hy

theorem zero : (0 : Sec e E) ◁ r := ⟨fun _ => .zero⟩

theorem fixed (x : E) : (fixed x : Sec e E) ◁ 1 :=
  ⟨fun _ => JetAt.const (by simp only [Env.amount_one]; ugrow [])⟩

theorem one : (1 : Sec e ℝ) ◁ 1 := fixed 1

theorem neg (h : u ◁ r) : -u ◁ r := ⟨fun hy => (h.jet hy).neg⟩
theorem add (h : u ◁ r) (k : v ◁ r) : u + v ◁ r := ⟨fun hy => (h.jet hy).add (k.jet hy)⟩

theorem sub (h : u ◁ r) (k : v ◁ r) : u - v ◁ r := ⟨fun hy => (h.jet hy).sub (k.jet hy)⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → Sec e E}
    (h : ∀ i ∈ s, u i ◁ r) : ∑ i ∈ s, u i ◁ r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem smul {a : Sec e ℝ} (h : a ◁ r) (k : u ◁ s) : a • u ◁ r*s :=
  ⟨fun hy => ((h.jet hy).smul (k.jet hy) (.const _)).mono (by ugrow [e.amount_mul r s])⟩

theorem mul {a b : Sec e ℝ} (h : a ◁ r) (k : b ◁ s) : a * b ◁ r*s := h.smul k

theorem pow {a : Sec e ℝ} (h : a ◁ r) (m : ℕ) : a ^ m ◁ r ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem act {L : Sec e (E →L[ℝ] F)} (h : L ◁ r) (k : u ◁ s) : L ◆ u ◁ r*s :=
  ⟨fun hy => ((h.jet hy).clm_apply (k.jet hy) (.const _)).mono (by ugrow [e.amount_mul r s])⟩

theorem map (h : u ◁ r) (L : E →L[ℝ] F) : Sec.fixed L ◆ u ◁ r := by
  simpa only [one_mul] using (fixed L).act h

theorem map₂ {v : Sec e F} (h : u ◁ r) (k : v ◁ s) (B : E →L[ℝ] F →L[ℝ] G) :
    Sec.fixed B ◆ u ◆ v ◁ r*s := (h.map B).act k

end Costs

theorem Matches.costs (h : u ≗ 0) : u ◁ r := by
  refine ⟨fun {y} hy => ?_⟩
  have j : jnorm e.n u.run y ≺[e.z.large] 1 :=
    promote (fun _ d => h.value (e.move hy d)) (fun _ d => u.good (e.move hy d))
  exact ⟨(u.good hy).cd.mono fun h => h.of_le (by exact_mod_cast Nat.le_succ e.n),
    by ugrow [j, e.amount_mild r]⟩

theorem Matches.diff (h : u ≗ v) : u - v ◁ r :=
  ((h.sub (.refl v)).trans (.of_eq (sub_self v))).costs

@[gcongr] theorem Matches.transfer (h : u ≗ v) (k : v ◁ r) : u ◁ r :=
  (sub_add_cancel u v) ▸ (h.diff.add k)

theorem Costs.congr (h : v ◁ r) (k : u ≗ v) : u ◁ r := k.transfer h

theorem costs_iff (h : u ≗ v) : u ◁ r ↔ v ◁ r :=
  ⟨h.symm.transfer, h.transfer⟩

theorem Costs.trans (h : u - v ◁ r) (k : v - w ◁ r) : u - w ◁ r :=
  (sub_add_sub_cancel u v w) ▸ h.add k

theorem Costs.symm (h : u - v ◁ r) : v - u ◁ r :=
  (neg_sub u v) ▸ h.neg

theorem Costs.total (h : u - v ◁ r) (k : v ◁ r) : u ◁ r :=
  (sub_add_cancel u v) ▸ h.add k

/-! ### Some additional constructions -/

/-- A section given by a priced function (given a price estimate at
one higher order). -/
def build {u : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), e.Nbh y → JetAt e.z.cheap (e.n+1) (e.amount r) u y) :
    Sec e E :=
  ⟨u, fun hy => ((h _ hy).mono_budget (depth_compare e.z)).mono (e.amount_mild r).1⟩

theorem costs_build {u : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), e.Nbh y → JetAt e.z.cheap (e.n+1) (e.amount r) u y) :
    build h ◁ r :=
  ⟨fun hy => (h _ hy).of_le (.of_forall (Nat.le_succ _))⟩

/-- A section given by another through the point. -/
def copy (u : Sec e E) {g : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), e.Nbh y → Ev (g y = u.run y)) :
    Sec e E :=
  ⟨g, fun hy => (u.good hy).congr (e.through h hy)⟩

theorem copy_matches {g : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), e.Nbh y → Ev (g y = u.run y)) :
    copy u h ≗ u :=
  .of_exact h

/-- Constant on the panel. -/
def constant {v : Hy E} (h : ‖v‖ ≲[e.z.cheap] e.amount r) : Sec e E :=
  build (u := fun _ => v) (fun _ _ => JetAt.const h)

theorem costs_constant {v : Hy E} (h : ‖v‖ ≲[e.z.cheap] e.amount r) :
    constant h ◁ r :=
  ⟨fun _ => JetAt.const h⟩

/-! ### Inverting a scalar -/

theorem jet_inv {x : Hy E} {f : Hy (E → ℝ)} {A : Hy ℝ} {b : Budget} {n : ℕ}
    (hf : JetAt b n A f x) (ha : Ev (0 < A)) (hl : A ≲[b] f x) :
    JetAt b n A⁻¹ (fun y => (f y)⁻¹) x := by
  have ne : Ev (f x ≠ 0) := by ugrow [hl, ha]
  have j : JetAt b n 1 (fun y => (f x)⁻¹ * f y) x :=
    (hf.const_smul (c := (f x)⁻¹) .rfl).mono (by ugrow [hl])
  have close : Near (𝓝 1) ((f x)⁻¹ * f x) :=
    tendsto_const_nhds.congr' (ne.mono fun h => (inv_mul_cancel₀ h).symm)
  have g := j.comp_left (JetAt.of_near (contDiffAt_inv ℝ one_ne_zero) close) (.const n)
  have q := g.const_smul (c := (f x)⁻¹) .rfl
  refine (q.mono (by ugrow [hl, ha])).congr ?_

  exact ne.mono fun h => Eventually.of_forall fun y => by
    simp only [smul_eq_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ h]

/-- A positive section comparable (in ordinary order) to the
given rate and payable at that rate. -/
structure Scale (a : Sec e ℝ) (r : Rate) : Prop where
  costs : a ◁ r
  pos {y : Hy (V 4)} : e.Nbh y → Ev (0 < a.run y)
  size {y : Hy (V 4)} : e.Nbh y → a.run y ≐ e.amount r

namespace Scale

variable {a b : Sec e ℝ}

theorem nz (h : Scale a r) (hy : e.Nbh y) : Ev (a.run y ≠ 0) :=
  (h.pos hy).mono fun h => h.ne'

def inv (h : Scale a r) : Sec e ℝ :=
  ⟨fun t => (a.run t)⁻¹, fun hy => by
    simpa only [inv_one] using jet_inv (a.good hy) (.of_forall one_pos)
      (by ugrow [h.size hy, e.amount_mild r])⟩

theorem scale_inv (h : Scale a r) : Scale h.inv r⁻¹ := by
  constructor
  · refine ⟨fun hy => ?_⟩
    simp only [Env.amount_inv]
    exact jet_inv (h.costs.jet hy) (e.amount_pos r) (by ugrow [h.size hy])
  · intro y hy
    exact (h.pos hy).mono fun h => inv_pos.mpr h
  · intro y hy
    simp only [Env.amount_inv]
    change (a.run y)⁻¹ ≐ _
    ugrow [h.size hy]

theorem costs_inv (h : Scale a r) : h.inv ◁ r⁻¹ := h.scale_inv.costs

theorem mul_inv (h : Scale a r) : a * h.inv ≗ 1 :=
  .of_exact fun _ hy => (h.nz hy).mono fun hn => mul_inv_cancel₀ hn

theorem inv_mul (h : Scale a r) : h.inv * a ≗ 1 := by rw [mul_comm]; exact h.mul_inv

theorem one : Scale (1 : Sec e ℝ) 1 :=
  ⟨.one, fun _ => .of_forall one_pos, fun _ => by simp only [Env.amount_one]; exact .rfl⟩

theorem mul (ha : Scale a r) (hb : Scale b s) : Scale (a*b) (r*s) := by
  constructor
  · exact ha.costs.mul hb.costs
  · intro y hy
    exact ((ha.pos hy).and (hb.pos hy)).mono fun h => mul_pos h.1 h.2
  · intro y hy
    simp only [mul_run]
    ugrow [ha.size hy, hb.size hy, e.amount_mul r s]

theorem add_smaller (ha : Scale a r) (hb : Scale b s) (le : s ≤ r := by decide) :
    Scale (a+b) r := by
  constructor
  · exact ha.costs.add (hb.costs.weaken le)
  · intro y hy
    exact ((ha.pos hy).and (hb.pos hy)).mono fun h => add_pos h.1 h.2
  · intro y hy
    simp only [add_run]
    ugrow [ha.size hy, hb.size hy, ha.pos hy, hb.pos hy, e.amount_mono le]

end Scale

open Rate

theorem amount_small : e.amount Z ≺[e.z.cheap] 1 := by
  simp only [Z, Env.amount_inv]
  ugrow [e.amount_r, depth_gap e.z]

theorem Costs.small_rel (h : u ◁ s) (hy : e.Nbh y)
    (le : s ≤ Z*r := by decide) : ‖u.run y‖ ≺ e.amount r := by
  ugrow [(h.weaken le).val hy, e.amount_mul Z r, e.amount_pos r,
    amount_small (e := e)]

theorem Costs.small (h : u ◁ Z) (hy : e.Nbh y) : ‖u.run y‖ ≺ 1 := by
  simpa only [Env.amount_one] using h.small_rel (r := 1) hy

theorem Scale.perturb {a b : Sec e ℝ} (ha : Scale a r) (h : b - a ◁ s)
    (le : s ≤ Z*r := by decide) : Scale b r := by
  have rate : s ≤ r := le.trans (by simpa using mul_le_mul_left (by decide : Z ≤ 1) r)
  have d {y : Hy (V 4)} (hy : e.Nbh y) : ‖b.run y - a.run y‖ ≺ e.amount r :=
    h.small_rel hy le
  exact ⟨(h.weaken rate).total ha.costs,
    fun hy => by ugrow [d hy, ha.size hy, ha.pos hy],
    fun hy => by ugrow [d hy, ha.size hy]⟩

/-! ### Panel derivatives -/

section
variable {h : e.Extra}

def lower (u : Sec (e.up h) E) : Sec e E :=
  ⟨u.run, fun hy => (u.good hy).of_le (.of_forall (Nat.le_succ _))⟩

def del (i : Fin 4) (u : Sec (e.up h) E) : Sec e E :=
  ⟨pd i u.run, fun hy => (u.good hy).pd i⟩

theorem Costs.lower {u : Sec (e.up h) E} (hu : u ◁ r) : lower u ◁ r :=
  ⟨fun hy => (hu.jet hy).of_le (.of_forall (Nat.le_succ _))⟩

theorem Costs.del {u : Sec (e.up h) E} (hu : u ◁ r) (i : Fin 4) : del i u ◁ r :=
  ⟨fun hy => (hu.jet hy).pd i⟩

variable (i : Fin 4) (p q : Sec (e.up h) E) (a : Sec (e.up h) ℝ)

theorem del_add : del i (p + q) ≗ del i p + del i q :=
  .of_exact fun _ hy =>
    ((p.diff hy).and (q.diff hy)).mono fun h => pd_fun_add h.1 h.2

theorem del_sub : del i (p - q) ≗ del i p - del i q :=
  .of_exact fun _ hy =>
    ((p.diff hy).and (q.diff hy)).mono fun h => pd_fun_sub h.1 h.2

theorem del_smul : del i (a • p) ≗ del i a • lower p + lower a • del i p :=
  .of_exact fun _ hy =>
    ((a.diff hy).and (p.diff hy)).mono fun h => pd_fun_smul h.1 h.2

theorem del_mul (b : Sec (e.up h) ℝ) :
    del i (a * b) ≗ del i a * lower b + lower a * del i b :=
  del_smul i b a

theorem del_act (L : Sec (e.up h) (E →L[ℝ] F)) :
    del i (L ◆ p) ≗ del i L ◆ lower p + lower L ◆ del i p :=
  .of_exact fun _ hy =>
    ((L.diff hy).and (p.diff hy)).mono fun h => pd_clm_apply h.1 h.2

theorem del_fixed (x : E) :
    del i (fixed (e := e.up h) x) = 0 := ext_run fun _ => pd_const x

theorem del_one : del i (1 : Sec (e.up h) ℝ) = 0 := del_fixed i 1

theorem Costs.del_sub {p q : Sec (e.up h) E} (hp : p - q ◁ r) (i : Fin 4) :
    Sec.del i p - Sec.del i q ◁ r :=
  (Sec.del_sub i p q).symm.transfer (hp.del i)

end

end Sec

/-! ### Cheap fields and increments -/

open Rate Sec

variable {e : Env} {K : Set (V 4)} {x y : Hy (V 4)} {r : Rate} {m : ℕ}

/-- Near a standard point of the indicated region. -/
def Close (K : Set (V 4)) (x : Hy (V 4)) : Prop :=
  ∃ q ∈ K, ‖x - q‖ ≺ 1

theorem Close.move (hx : Close K x) (d : ‖y - x‖ ≺ 1) : Close K y := by
  obtain ⟨q, hq, h⟩ := hx
  have a : Ev (‖y - q‖ ≤ ‖y - x‖ + ‖x - q‖) :=
    Eventually.of_forall fun _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact ⟨q, hq, by ugrow [a,d,h]⟩

theorem close_iff_near : Close K x ↔ ∃ q ∈ K, Near (𝓝 q) x := by
  simp only [Close, near_nhds_iff, dist_eq_norm]

/-- A point for field evaluation. -/
structure Station (e : Env) (K : Set (V 4)) where
  pos : Sec e (V 4)
  costs : pos ◁ 1
  close {y : Hy (V 4)} : e.Nbh y → Close K (pos.run y)

theorem Station.ext {p q : Station e K} (h : p.pos = q.pos) : p = q := by
  cases p; cases q; cases h; rfl

/-- A field on a region (estimates valid near every standard point)
with m derivatives in reserve. -/
structure Local (e : Env) (K : Set (V 4)) (m : ℕ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  run : Hy (V 4 → E)
  jet {x : Hy (V 4)} : Close K x → JetAt e.z.cheap (e.n+1+m) 1 run x

namespace Local

theorem at_le (f : Local e K m E) (hx : Close K x) {k : ℕ} (hk : k ≤ e.n+1+m) :
    JetAt e.z.cheap k 1 f.run x :=
  (f.jet hx).of_le (.of_forall hk)

def eval (f : Local e K m E) (p : Station e K) : Sec e E where
  run t := f.run (p.pos.run t)
  good hy :=
    (p.pos.good hy).comp_left
      ((f.at_le (p.close hy) (Nat.le_add_right ..)).mono_budget (depth_compare e.z))
      (.const _)

theorem costs (f : Local e K m E) (p : Station e K) : f.eval p ◁ 1 := by
  refine ⟨fun hy => ?_⟩
  simp only [Env.amount_one]
  exact (p.costs.unit hy).comp_left (f.at_le (p.close hy) (by omega)) (.const _)

def d (f : Local e K (m+1) E) : Local e K m (V 4 →L[ℝ] E) where
  run := fderiv ℝ f.run
  jet hx := (f.jet hx).fderiv

theorem diff (f : Local e K m E) (hx : Close K x) :
    Ev (DifferentiableAt ℝ f.run x) :=
  (f.at_le hx (k := 1) (by omega)).cd.mono fun h => h.differentiableAt (by simp)

theorem chain {h : e.Extra} (f : Local (e.up h) K (m+1) E)
    (p : Station (e.up h) K) (i : Fin 4) :
    del i (f.eval p) ≗ lower (f.d.eval p) ◆ del i p.pos :=
  .of_exact fun _ hy =>
    ((f.diff (p.close hy)).and (p.pos.diff hy)).mono fun h =>
      pd_fun_comp h.1 h.2

def map (f : Local e K m E) (L : E →L[ℝ] F) : Local e K m F where
  run t := L (f.run t)
  jet hx := (f.jet hx).map L

end Local

structure Step (b : Sec e (V 4)) : Prop where
  costs : b ◁ 1
  small {y : Hy (V 4)} : e.Nbh y → ‖b.run y‖ ≺ 1

theorem Sec.Costs.step {b : Sec e (V 4)} (h : b ◁ Z) : Step b :=
  ⟨h.weaken, h.small⟩

def Station.shift (p : Station e K) {b : Sec e (V 4)} (h : Step b) :
    Station e K where
  pos := p.pos + b
  costs := p.costs.add h.costs
  close hy := (p.close hy).move (by simp only [add_run, add_sub_cancel_left]; exact h.small hy)

/-- The constant one half. -/
def Sec.half : Sec e ℝ := fixed (1/2)

theorem Sec.half_costs : (half : Sec e ℝ) ◁ 1 := Costs.fixed _

theorem Sec.half_add : (half : Sec e ℝ) + half = 1 :=
  ext_run fun _ => add_halves (1 : ℝ)

namespace Local

/-! Increment formula integrating an estimate on the derivative. -/

open MeasureTheory

private theorem ftc [CompleteSpace E] (f : V 4 → E) (p b : V 4) (a c : E)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (p + t • b)) :
    f (p + b) - f p - (a + (1/2 : ℝ) • c) =
      ∫ t in Icc (0 : ℝ) 1, fderiv ℝ f (p + t • b) b - (a + t • c) := by
  have hp (t : ℝ) : HasDerivAt (fun s => p + s • b) b t := by
    simpa using ((hasDerivAt_id' t).smul_const b).const_add p
  let g (t : ℝ) := f (p+t•b) - (t•a + (t^2/2) • c)
  have d (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt g (fderiv ℝ f (p + t • b) b - (a + t • c)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have df := ((hc t ht).differentiableAt one_ne_zero).hasFDerivAt
    refine (df.comp_hasDerivAt t (hp t)).sub ?_

    have ds : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      simpa using ((hasDerivAt_id' t).pow 2).div_const 2
    simpa using ((hasDerivAt_id' t).smul_const a).fun_add (ds.smul_const c)
  have gcont : ContinuousOn (fun t : ℝ => fderiv ℝ f (p + t • b) b - (a + t • c)) (Icc 0 1) := by
    intro t ht
    have hf := (hc t ht).fderiv_right (m := 0) (by simp)
    exact (((hf.continuousAt.comp (f := fun s : ℝ => p + s • b) (hp t).continuousAt).clm_apply
      continuousAt_const).sub
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (gcont.intervalIntegrable_of_Icc zero_le_one)]
  simp [g, sub_right_comm]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

/-- Integrate along a step from a station. If the derivative
is a given affine function up to a given price, then the increment
is the mean predicted by that function, up to the same price.
All price statements, as usual, include through `n` derivatives on
the panel.

The hypothesis can quantify over more than actual interval
parameters; it just needs the intermediate displacement to be a step. -/
theorem integrate (f : Local e K (m+1) T) (p : Station e K)
    {b : Sec e (V 4)} (hb : Step b) (a c : Sec e T)
    (h : ∀ (t : Sec e ℝ), t ◁ 1 → ∀ ht : Step (t • b),
      f.d.eval (p.shift ht) ◆ b - (a + t • c) ◁ r) :
    f.eval (p.shift hb) - f.eval p - (a + half (e := e) • c) ◁ r := by
  let g : Hy (V 4 → ℝ → T) := fun y t =>
    fderiv ℝ f.run (p.pos.run y + t • b.run y) (b.run y) - (a.run y + t • c.run y)
  let J := Icc (0 : ℝ) 1
  have g_ok (y : Hy (V 4)) (hy : e.Nbh y) (s : Hy ℝ) (hs : Ev (s ∈ J)) :
      Ev (ContDiffAt ℝ 1 f.run (p.pos.run y + s • b.run y)) ∧
      Ev (ContDiffAt ℝ e.n (Function.uncurry g) (y, s)) ∧
      JetAt e.z.cheap e.n (e.amount r) (fun z => g z s) y := by

    have s01 : Ev (0 ≤ s ∧ s ≤ 1) := hs
    have sm : ‖s‖ ≲[e.z.cheap] e.amount 1 := by simp only [Env.amount_one]; ugrow [s01]
    let t := Sec.constant sm
    have tc : t ◁ 1 := costs_constant _
    have ht : Step (t • b) := by
      refine ⟨tc.smul hb.costs, ?_⟩
      intro z hz
      change ‖s • b.run z‖ ≺ 1
      simp only [norm_smul]
      ugrow [s01, hb.small hz]
    have q := (p.shift ht).close hy
    refine ⟨?_, ?_, (h t tc ht).jet hy⟩
    · exact (f.at_le q (k := 1) (by omega)).cd.mono fun h => h.of_le (by simp)
    · have cc {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (u : Sec e B) :
          Ev (ContDiffAt ℝ e.n (fun z : V 4 × ℝ => u.run z.1) (y,s)) :=
        ((u.good hy).of_le (.of_forall (Nat.le_succ _))).cd.mono fun h =>
          h.comp (y,s) (f := Prod.fst) contDiffAt_fst
      filter_upwards [(f.d.at_le q (k := e.n) (by omega)).cd, cc p.pos, cc b, cc a, cc c]
        with i hf hp hb' ha hc
      have hf' : ContDiffAt ℝ e.n (fderiv ℝ f.run) (p.pos.run y + s • b.run y) := hf
      exact ((hf'.comp (y,s) (hp.add (contDiffAt_snd.smul hb'))).clm_apply hb').sub
        (ha.add (contDiffAt_snd.smul hc))

  let u := f.eval (p.shift hb) - f.eval p - (a + half (e := e) • c)
  have eq (y : Hy (V 4)) (hy : e.Nbh y) :
      Ev (u.run y = ∫ t in J, g y t) := by
    have cc : Ev (∀ t ∈ J, ContDiffAt ℝ 1 f.run (p.pos.run y + t • b.run y)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (g_ok y hy t ht).1
    exact cc.mono fun cc => ftc _ _ _ _ _ cc
  refine ⟨fun {y} hy => ?_⟩
  have j := JetAt.setIntegral_compact' (μ := volume) (f := g) (K := J)
    (.of_forall fun [UIdx] => isCompact_Icc)
    (fun t ht => (g_ok y hy t ht).2.1) (fun t ht => (g_ok y hy t ht).2.2)
  exact (j.mono (by ugrow [])).congr (e.through eq hy)

theorem increment (f : Local e K (m+1) T) (p : Station e K)
    {b : Sec e (V 4)} (h : Step b) (hb : b ◁ r) :
    f.eval (p.shift h) - f.eval p ◁ r := by
  have d : ∀ (t : Sec e ℝ), t ◁ 1 → ∀ ht : Step (t • b),
      f.d.eval (p.shift ht) ◆ b - (0 + t • 0) ◁ r := fun _ _ ht => by
    simpa only [smul_zero, zero_add, sub_zero, one_mul] using
      (f.d.costs (p.shift ht)).act hb
  simpa only [smul_zero, zero_add, sub_zero] using f.integrate p h 0 0 d

theorem increment_linear (f : Local e K (m+2) T) (p : Station e K)
    {b : Sec e (V 4)} (h : Step b) (hb : b ◁ r) :
    f.eval (p.shift h) - f.eval p - f.d.eval p ◆ b ◁ r*r := by
  have d : ∀ (t : Sec e ℝ), t ◁ 1 → ∀ ht : Step (t • b),
      f.d.eval (p.shift ht) ◆ b - ((f.d.eval p ◆ b) + t • 0) ◁ r*r := fun _ tc ht => by
    simpa only [smul_zero, add_zero, sub_act, one_mul] using
      (f.d.increment p ht (tc.smul hb)).act hb
  simpa only [smul_zero, add_zero] using f.integrate p h _ 0 d

theorem change (f : Local e K (m+1) T) {p q : Station e K}
    (hd : q.pos - p.pos ◁ r) (le : r ≤ Z := by decide) :
    f.eval q - f.eval p ◁ r := by
  have h := (hd.weaken le).step
  have eq : p.shift h = q := Station.ext (add_sub_cancel ..)
  exact eq ▸ (f.increment p h hd)

theorem change_linear (f : Local e K (m+2) T) {p q : Station e K}
    (hd : q.pos - p.pos ◁ r) (le : r ≤ Z := by decide) :
    f.eval q - f.eval p - f.d.eval p ◆ (q.pos - p.pos) ◁ r*r := by
  have h := (hd.weaken le).step
  have eq : p.shift h = q := Station.ext (add_sub_cancel ..)
  simpa only [eq] using f.increment_linear p h hd

end Local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Pilot
