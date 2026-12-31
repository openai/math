module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Set Filter
open scoped Topology

/-- Euler exponent p (the growing mode has exponent p−1 near, or −p far). -/
def Wedge.p (m : Wedge) : ℝ := (1 + √(9 + 16 * m.nu)) / 2

inductive ArmSide
  | near
  | far
deriving DecidableEq

namespace ArmSide

def sign : ArmSide → ℝ
  | .near => 1
  | .far => -1

/-- Exponent with respect to spatial factor (or inverse factor, far). -/
def growth (s : ArmSide) (m : Wedge) : ℝ :=
  match s with
  | .near => m.p - 1
  | .far => m.p

/-- Spatial multiplier, inverted on far side. -/
def factor (s : ArmSide) (x : ℝ) : ℝ :=
  match s with
  | .near => x
  | .far => x⁻¹

/-- Tag scaled energy; far side only intended at zero. -/
def tag (s : ArmSide) (q : ℝ) : ℝ :=
  match s with
  | .near => q
  | .far => 0

@[simp] theorem sign_near : near.sign = 1 := rfl
@[simp] theorem sign_far : far.sign = -1 := rfl
@[simp] theorem growth_near (m) : near.growth m = m.p - 1 := rfl
@[simp] theorem growth_far (m) : far.growth m = m.p := rfl
@[simp] theorem factor_near (x) : near.factor x = x := rfl
@[simp] theorem factor_far (x) : far.factor x = x⁻¹ := rfl
@[simp] theorem tag_near (q) : near.tag q = q := rfl
@[simp] theorem tag_far (q) : far.tag q = 0 := rfl

theorem factor_pos (s : ArmSide) {x} (hx : 0 < x) : 0 < s.factor x := by
  cases s
  · exact hx
  · exact inv_pos.mpr hx

end ArmSide

structure ArmData where
  /-- Domain for side, masses, scaled energy (dummy energy far), amplitude B. -/
  Small : ArmSide → Wedge → ℝ → ℝ → Prop
  /-- State with these parameters. -/
  arm : ArmSide → Wedge → ℝ → ℝ → State
  /-- Our angular factors: (θ*−θ, −w) = B • coeff. -/
  coeff : ArmSide → Wedge → ℝ → ℝ → ℝ × ℝ
  /-- Backward regularized time for radius factor r ∈ (0,1] (inverse factor far). -/
  time : ArmSide → Wedge → ℝ → ℝ → ℝ → ℝ

instance : Inhabited ArmData := ⟨⟨fun _ _ _ _ => False, 0, 0, 0⟩⟩

/-- Conclusion of the local ejection lemma. -/
structure ArmSpec (a : ArmData) : Prop where
  p_gt {m : Wedge} : m.Pos → 3 < m.p
  /- Local domain and analytic dependence throughout. -/
  zero (s) {m} : m.Pos → a.Small s m 0 0
  open_small (s) :
    IsOpen {x : Wedge × ℝ × ℝ | a.Small s x.1 x.2.1 x.2.2}
  mono {s m q B q' B'} : a.Small s m q B → |q'| ≤ |q| → |B'| ≤ |B| → a.Small s m q' B'
  analytic {s m q B} : a.Small s m q B →
    AnalyticAt ℝ (fun x : Wedge × ℝ × ℝ => a.arm s x.1 x.2.1 x.2.2) (m, q, B)
  analytic_coeff {s m q B} : a.Small s m q B →
    AnalyticAt ℝ (fun x : Wedge × ℝ × ℝ => a.coeff s x.1 x.2.1 x.2.2) (m, q, B)

  /- Properties at a point. -/
  valid {s m q B} : a.Small s m q B → m.Valid (a.arm s m q B)
  interior {s m q B} : a.Small s m q B → m.Interior (a.arm s m q B)
  q_eq {s m q B} : a.Small s m q B → (a.arm s m q B).q = s.tag q
  v_sign {s m q B} : a.Small s m q B → 0 < s.sign * (a.arm s m q B).v
  theta_eq {s m q B} : a.Small s m q B →
    (a.arm s m q B).theta = m.theta .A - B * (a.coeff s m q B).1
  w_eq {s m q B} : a.Small s m q B →
    m.w (a.arm s m q B) = -(B * (a.coeff s m q B).2)
  coeff_pos {s m q B} : a.Small s m q B →
    0 < (a.coeff s m q B).1 ∧ 0 < (a.coeff s m q B).2
  theta_lt {s m q B B'} : a.Small s m q B → a.Small s m q B' → B < B' →
    (a.arm s m q B').theta < (a.arm s m q B).theta
  arm_zero (s) {m} : m.Pos → a.arm s m 0 0 = m.euler s.sign
  coeff_zero (s) {m} : m.Pos → a.coeff s m 0 0 = (1, s.growth m / 2)

  /- Departing solutions for all negative regularized time. -/
  factor_le {s m q B t} : a.Small s m q B → t ≤ 0 →
    s.factor (m.R (a.arm s m q B) t) ≤ 1
  factor_limit {s m q B} : a.Small s m q B →
    Tendsto (fun t => s.factor (m.R (a.arm s m q B) t)) atBot (𝓝 0)
  flow {s m q B t} : a.Small s m q B → t ≤ 0 →
    let z := a.arm s m q B
    let r := s.factor (m.R z t)
    m.flow z t = a.arm s m (q * r ^ 2) (B * r ^ s.growth m)
  flow_limit {s m q B} : a.Small s m q B →
    Tendsto (m.flow (a.arm s m q B)) atBot (𝓝 (m.euler s.sign))
  exhaust (s) {m z} : m.Valid z → (s = .far → z.q = 0) →
    Tendsto (m.flow z) atBot (𝓝 (m.euler s.sign)) →
    ∀ᶠ t in atBot, ∃ B, a.Small s m (m.flow z t).q B ∧
      m.flow z t = a.arm s m (m.flow z t).q B

  /- Continuous hitting times. -/
  time_one {s m q B} : a.Small s m q B → a.time s m q B 1 = 0
  time_neg {s m q B r} : a.Small s m q B → r ∈ Ioo 0 1 → a.time s m q B r < 0
  factor_time {s m q B r} : a.Small s m q B → r ∈ Ioc 0 1 →
    s.factor (m.R (a.arm s m q B) (a.time s m q B r)) = r
  continuous_time (s) :
    ContinuousOn (fun x : (Wedge × ℝ × ℝ) × ℝ => a.time s x.1.1 x.1.2.1 x.1.2.2 x.2)
      ({x | a.Small s x.1 x.2.1 x.2.2} ×ˢ Ioc 0 1)

/-- Choose once and for all the parametrizations. -/
@[no_expose] def arms : ArmData := Classical.epsilon ArmSpec

abbrev EjectionSpec : Prop := ArmSpec arms

theorem ejectionSpec_of_exists (h : ∃ a, ArmSpec a) : EjectionSpec :=
  Classical.epsilon_spec h

namespace ArmSpec

variable {a : ArmData} (e : ArmSpec a) {s : ArmSide} {m : Wedge} {q B r : ℝ}
include e

theorem growth_pos (s : ArmSide) (hm : m.Pos) : 0 < s.growth m := by
  have hp := e.p_gt hm
  cases s
  · exact sub_pos.mpr (lt_trans (by norm_num) hp)
  · exact lt_trans (by norm_num) hp

theorem eventually_small (h : a.Small s m q B) :
    ∀ᶠ x : Wedge × ℝ × ℝ in 𝓝 (m, q, B), a.Small s x.1 x.2.1 x.2.2 :=
  (e.open_small s).mem_nhds h

theorem small_mul (h : a.Small s m q B) (hr : r ∈ Ioc 0 1) :
    a.Small s m (q * r ^ 2) (B * r ^ s.growth m) := by
  apply e.mono h
  · rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2)
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one hr.1.le hr.2 (e.growth_pos s (e.valid h).pos).le)

theorem time_nonpos (h : a.Small s m q B) (hr : r ∈ Ioc 0 1) :
    a.time s m q B r ≤ 0 := by
  rcases hr.2.lt_or_eq with hl | rfl
  · exact (e.time_neg h ⟨hr.1, hl⟩).le
  · exact (e.time_one h).le

theorem flow_time (h : a.Small s m q B) (hr : r ∈ Ioc 0 1) :
    m.flow (a.arm s m q B) (a.time s m q B r) = a.arm s m (q * r ^ 2) (B * r ^ s.growth m) := by
  rw [e.flow h (e.time_nonpos h hr), e.factor_time h hr]

end ArmSpec

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
