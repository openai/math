module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Laser scales

We take a single infinite frequency `K`. Use `poly` for polynomial and
`sub` for subpower losses in `K`. Thus `x ≺[ω.poly] 1` means *negligible*.

Two additional scales: `a = K⁻¹/⁴` (laser path expansion parameter) and
`σ = a²L` (modulation size), `L` separating some terms of the same power
degree. `slim` (losses which cannot hide `L`) allows logs of `K`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

structure Scale where
  K : Hy ℝ
  huge : Huge 0 K

namespace Scale
open scoped Ultra.Grow

variable (ω : Scale)

def a : Hy ℝ := ω.K ^ (-1/4 : ℝ)
def L : Hy ℝ := Real.exp (Real.log ω.K ^ (1/2 : ℝ))
def σ : Hy ℝ := ω.a ^ 2 * ω.L

abbrev poly := Budget.poly 0 ω.K
abbrev sub := Budget.subpow 0 ω.K
abbrev slim := Budget.subpow 0 ω.L

theorem K_pos : Ev (0 < ω.K) := ω.huge.pos
theorem K_sub : 1 ≺[ω.sub] ω.K := ω.huge.one_strict
theorem K_poly : ω.K ≐[ω.poly] 1 := ω.huge.same_poly

theorem a_pos : Ev (0 < ω.a) := ω.huge.rpow_pos _
theorem a_poly : ω.a ≐[ω.poly] 1 := ω.huge.same_poly_rpow (.const _)

theorem a_eq : Ev (ω.a = ω.K ^ (-1/4 : ℝ)) := .of_forall rfl
theorem a_pow : Ev (ω.a ^ 4 = ω.K⁻¹) := by ugrow [ω.a_eq, ω.K_pos]

theorem a_sub : ω.a ≺[ω.sub] 1 := by ugrow [ω.K_sub, ω.a_pow]

theorem L_huge : Huge 0 ω.L :=
  (ω.huge.log.rpow (.const (1/2)) (.of_forall (half_pos one_pos))).exp
theorem L_pos : Ev (0 < ω.L) := ω.L_huge.pos
theorem L_slim : 1 ≺[ω.slim] ω.L := ω.L_huge.one_strict

theorem log_L_sq : Ev (Real.log ω.L ^ 2 = Real.log ω.K) :=
  ω.huge.log.pos.mono fun h => by
    rw [L, Real.log_exp, ← Real.sqrt_eq_rpow, Real.sq_sqrt h.le]

theorem log_pos : Ev (0 < Real.log ω.K) := ω.huge.log.pos

theorem log_slim : Real.log ω.K ≐[ω.slim] 1 := by
  ugrow [ω.L_huge.log_subpow, ω.log_L_sq, ω.huge.log.one_lt]

theorem L_sub : ω.L ≐[ω.sub] 1 := by
  refine ⟨ω.sub.bound_one.mpr (ω.huge.subpow_ok_iff.mpr fun ε hε p => ?_),
    by change 1 ≲[ω.sub] ω.L; ugrow [ω.L_huge.one_lt]⟩
  have small := ω.L_huge.log _ (hε.map (fun x => x⁻¹))
  filter_upwards [ω.L_pos, ω.K_pos, ω.log_L_sq, p, small] with i h k g p s
  rw [abs_of_pos h, Real.rpow_def_of_pos k, ← Real.log_le_iff_le_exp h, ← g]
  ugrow [p, s]

theorem slim_le : ω.slim ≤ ω.sub :=
  (Budget.subpow_le_poly _ _).trans
    ((ω.L_huge.poly_le_iff (Budget.subpow_powers _ _)).mpr ω.L_sub.1)

theorem sub_le : ω.sub ≤ ω.poly := Budget.subpow_le_poly _ _

theorem L_poly : ω.L ≐[ω.poly] 1 := ⟨ω.L_sub.1.mono ω.sub_le, ω.L_sub.2.mono ω.sub_le⟩

theorem σ_pos : Ev (0 < ω.σ) := by
  unfold σ
  ugrow [ω.a_pos, ω.L_pos]

theorem σ_eq : Ev (ω.σ = ω.a ^ 2 * ω.L) := .of_forall rfl

theorem σ_sub : ω.σ ≐[ω.sub] ω.a ^ 2 := by
  ugrow [ω.σ_eq, ω.L_sub]

theorem σ_poly : ω.σ ≐[ω.poly] 1 := by
  ugrow [ω.σ_eq, ω.L_poly, ω.a_poly]

/-- Combined `ugrow` hints for scale arithmetic.
For general mixed budgets: `ugrow [ω.props, ω.slim_le, ω.sub_le]`.
For speed, prefer specifying just the facts needed by the proof. -/
theorem props :
    (1 ≺[ω.sub] ω.K) ∧
    (ω.K ≐[ω.poly] 1) ∧
    (1 ≺[ω.slim] ω.L) ∧
    (ω.L ≐[ω.sub] 1) ∧
    Ev (0 < ω.a ∧ 0 < ω.L ∧
      ω.a ^ 4 = ω.K⁻¹ ∧ ω.σ = ω.a ^ 2 * ω.L) :=
  ⟨ω.K_sub, ω.K_poly, ω.L_slim, ω.L_sub,
    ω.a_pos.and (ω.L_pos.and (ω.a_pow.and ω.σ_eq))⟩

/-! ## Testing with ordinary exponents -/

variable {x y : Hy ℝ}

theorem poly_iff :
    x ≲[ω.poly] y ↔ ∃ n : ℕ, Ev (|x| ≤ ω.K ^ n * |y|) := by
  rw [ω.huge.bound_poly_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨a, ha⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt a
    use n
    filter_upwards [ha, ω.huge.one_lt, h] with i e k h
    rw [← Real.rpow_natCast]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg y))
    exact Real.rpow_le_rpow_of_exponent_le k.le (e.le.trans hn.le)
  · rintro ⟨n, h⟩
    exact ⟨↑n, .const _, h.mono fun h => by rwa [Real.rpow_natCast]⟩

theorem negl_iff :
    x ≺[ω.poly] y ↔ ∀ n : ℕ, Ev (ω.K ^ n * |x| < |y|) := by
  rw [Budget.StrictBound, ω.poly_iff, not_exists]
  simp only [← ev_not, not_le]

theorem sub_iff :
    x ≲[ω.sub] y ↔ ∀ ε : ℝ, 0 < ε → Ev (|x| ≤ ω.K ^ ε * |y|) := by
  rw [ω.huge.bound_subpow_iff]
  refine ⟨fun h ε p => h ε (.const _) (.of_forall p), ?_⟩
  intro h ε hε p
  obtain ⟨c, hc⟩ := std_zero_iff.mp hε
  have cp : 0 < c := by
    obtain ⟨_, p, e⟩ := (p.and hc).exists_point
    exact e ▸ p
  filter_upwards [hc, h c cp] with i e g
  rwa [e]

theorem Kpow_poly (n : ℕ) : ω.K ^ n ≐[ω.poly] 1 := by
  simpa only [Real.rpow_natCast] using ω.huge.same_poly_rpow (.const ↑n)

theorem Krpow_poly (c : ℝ) : ω.K ^ c ≐[ω.poly] 1 :=
  ω.huge.same_poly_rpow (.const _)

theorem Krpow_sub {c d : ℝ} (h : c < d) : ω.K ^ c ≺[ω.sub] ω.K ^ d :=
  (ω.huge.rpow_lt_rpow (.const c) (.const d)).mpr (.of_forall h)

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
