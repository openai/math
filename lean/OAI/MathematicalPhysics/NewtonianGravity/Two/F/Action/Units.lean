module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.ActionSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
public import OAI.MathematicalPhysics.NewtonianGravity.UMonad
public import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action

open Ul
open scoped Gauge Pair

variable [World]

/-- Ambient tuning problem. Throughout the proof there is just one fixed
context; we make it implicit. -/
class Context where
  c : Cal
  valid : c.Valid
  H₀ : Ul ℝ
  h₀ : Ul ℝ
  Hpos : 0 < H₀
  H_unit : H₀ ≍⟦c.g⟧ 1
  h_le : h₀ ≼⟦c.g⟧ 1

export Context (c valid H₀ h₀ Hpos H_unit h_le)

variable [Context]

scoped notation:80 x:81 "²" => x ^ (2 : ℕ)
scoped notation:80 x:81 "³" => x ^ (3 : ℕ)
scoped notation "δ" => Cal.s c
scoped notation:50 x " ≼' " y:50 => Gauge.LE c.g x y
scoped notation:50 x " ≺' " y:50 => Gauge.LT c.g x y
scoped notation:50 x " ≍' " y:50 => Gauge.Eqv c.g x y

theorem tiny : δ 1 ≺' 1 := valid.small.lt_one zero_lt_one

theorem tiny_nat : δ 1 ≺⟦⊥⟧ 1 := tiny.mono bot_le
theorem gsmall : SmallGauge c.g := ⟨_, (c.s.pos 1).ne', tiny⟩
theorem nat_small : SmallGauge (⊥ : Gauge (Ul ℝ)) := ⟨_, (c.s.pos 1).ne', tiny_nat⟩

/-! ## Wind estimates -/

/-- Wind derivative, defined using the profile on relative bindings. -/
@[ultra] def dw (e : Ul ℝ) : Ul ℝ := ud (c.profile e) 0 1 / e

section

variable {e e' : Ul ℝ}

theorem dw_pos (he : 0 < e) (he₁ : e ≺' 1) : 0 < dw e :=
  div_pos (valid.profile he he₁).d_pos he

theorem dw_rel (he : 0 < e) (he₁ : e ≺' 1) :
    ((sqrt e)³)⁻¹ ≍' dw e * e := by
  rw [dw, div_mul_cancel₀ _ he.ne']
  exact (valid.profile he he₁).d.symm

theorem profile_good (he : 0 < e) (he₁ : e ≺' 1) :
    Good c.g ⊤ (c.profile e) 0 (dw e * e) :=
  (valid.profile he he₁).good.mono (dw_rel he he₁).1

omit [Context] in
theorem ud_real (f : Ul ℝ → Ul ℝ) (x t : Ul ℝ) :
    ud f x t = ud f x 1 * t := by
  rw [mul_comm]
  simpa only [smul_eq_mul, mul_one] using ud_smul_input f x 1 t

theorem ud_profile (he : e ≠ 0) (t : Ul ℝ) :
    ud (c.profile e) 0 t = dw e * e * t := by
  rw [dw, div_mul_cancel₀ _ he, ud_real]

theorem profile_zero (e : Ul ℝ) : c.profile e 0 = c.wind e := by
  rw [Cal.profile, add_zero, mul_one]

theorem profile_diff (he : e ≠ 0) (e' : Ul ℝ) :
    c.profile e ((e' - e) / e) = c.wind e' := by
  rw [Cal.profile, mul_add, mul_div_cancel₀ _ he, mul_one, add_sub_cancel]

theorem profile_rem (he : 0 < e) (he₁ : e ≺' 1)
    {t : Ul ℝ} (ht : t ≺' 1) :
    c.profile e t - (c.wind e + dw e * e * t) ≼' dw e * e * t² := by
  have h := (profile_good he he₁).taylor_one le_top (v := t) (by trop [ht])
  rw [zero_add, ud_profile he.ne', profile_zero] at h
  trop [h]

theorem wind_rem (he : 0 < e) (he₁ : e ≺' 1)
    (hd : e' - e ≺' e) :
    c.wind e' - (c.wind e + dw e * (e' - e)) ≼' dw e * (e' - e)² / e := by
  have h := profile_rem he he₁ (t := (e' - e) / e) (by trop [hd])
  rw [profile_diff he.ne', mul_assoc _ _ (_ / _), mul_div_cancel₀ _ he.ne'] at h
  trop [h]

private theorem profile_shift (he : e ≠ 0) (e' : Ul ℝ) :
    c.profile e' = fun t => c.profile e ((e' - e) / e + (e' / e) * t) := by
  funext t
  rw [Cal.profile, Cal.profile, ← add_assoc, mul_add e, mul_add e, mul_div_cancel₀ _ he,
    ← mul_assoc, mul_div_cancel₀ _ he, mul_one, add_sub_cancel, mul_add, mul_one]

private theorem dw_shift (he : 0 < e) (he₁ : e ≺' 1)
    (hd : e' - e ≺' e) :
    dw e' = ud (c.profile e) ((e' - e) / e) 1 / e := by
  rw [dw, profile_shift he.ne' e']
  udiff [profile_good he he₁]
  · have he' : e' ≠ 0 := by trop [hd]
    rw [mul_zero, add_zero, zero_add, zero_mul, zero_add, mul_one,
      ud_real, ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ he']
  all_goals trop [hd]

theorem dw_diff (he : 0 < e) (he₁ : e ≺' 1)
    (hd : e' - e ≺' e) :
    dw e' - dw e ≼' dw e * (e' - e) / e := by
  have h := ((profile_good he he₁).ud (m := ⊤) le_top 1).lip le_top
    (y := (e' - e) / e) (by trop [hd])
  rw [dw_shift he he₁ hd]
  conv_lhs => rhs; rw [dw]
  rw [← sub_div]
  trop [h]

end

/-! ## Units -/

/-- Entrance center unit. -/
def Ly := -c.Wyz c.base / c.Wyyz c.base

/-- Terminal center unit. -/
def Lz := c.Wyyz c.base * Ly² / c.Wzz c.base

/-- Action unit. -/
def Lf := c.Wzz c.base * Lz²

/-- Terminal binding unit. -/
def Lj := Lf / (Ly * c.Wyj c.base)

/-- Relative-spin unit. -/
def Lu := Lf / (Ly² * c.Wyyu c.base)

/-- Entrance binding unit. -/
def Li := sqrt (Lf / dw c.i)

/-- Quartic jet, in normalized units. -/
def quart := c.Wzz c.base * c.Wyyyy c.base / (c.Wyyz c.base)²

theorem quart_small : quart ≺⟦⊥⟧ 1 := valid.delta

theorem i_small : c.i ≺' 1 := by grade tiny [valid.i]
theorem dwi_pos : 0 < dw c.i := dw_pos valid.i_pos i_small
theorem dwi_unit : dw c.i ≍' δ (-1) := by
  trop [dw_rel valid.i_pos i_small, valid.i_pos, valid.i]

theorem Ly_unit : Ly ≍' δ 1 := by
  grade tiny [valid.yz, valid.yyz] unfolding [Ly]

theorem Lz_unit : Lz ≍' δ 2 := by
  grade tiny [valid.yyz, valid.zz, Ly_unit] unfolding [Lz]

theorem Lf_unit : Lf ≍' δ 4 := by
  grade tiny [valid.zz, Lz_unit] unfolding [Lf]

theorem Lj_unit : Lj ≍' δ Exp.w := by
  grade tiny [valid.yj, Ly_unit, Lf_unit] unfolding [Lj]

theorem Lu_unit : Lu ≍' δ 2 := by
  grade tiny [valid.yyu, Ly_unit, Lf_unit] unfolding [Lu]

theorem Lf_pos : 0 < Lf :=
  mul_pos valid.zz_pos (sq_pos_of_ne_zero (by grade tiny [Lz_unit]))

theorem Lj_pos : 0 < Lj := div_pos Lf_pos valid.sign

theorem Li_unit : Li ≍' δ 2.5 := by
  unfold Li
  trop [dwi_pos, dwi_unit, Lf_pos, Lf_unit]

theorem Li_sq : Li² = Lf / dw c.i := by
  have hp : 0 ≤ Lf / dw c.i := (div_pos Lf_pos dwi_pos).le
  unfold Li
  transfer [hp]
  exact Real.sq_sqrt

-- Convenient conjunction for estimates.
theorem units :
    Ly ≍' δ 1 ∧ Li ≍' δ 2.5 ∧ Lz ≍' δ 2 ∧ Lj ≍' δ Exp.w ∧
    Lu ≍' δ 2 ∧ Lf ≍' δ 4 :=
  ⟨Ly_unit, Li_unit, Lz_unit, Lj_unit, Lu_unit, Lf_unit⟩

-- In these units the defining coefficients are ±1, except the quartic.
theorem unit_eqns :
    c.Wyz c.base = -Lf / (Ly * Lz) ∧
    c.Wyj c.base = Lf / (Ly * Lj) ∧
    c.Wzz c.base = Lf / Lz² ∧
    c.Wyyz c.base = Lf / (Ly² * Lz) ∧
    c.Wyyu c.base = Lf / (Ly² * Lu) ∧
    c.Wyyyy c.base = quart * Lf / Ly ^ (4 : ℕ) := by
  grade tiny [valid.yz, valid.yj, valid.zz, valid.yyz, valid.yyu]
    unfolding [Ly, Lz, Lf, Lj, Lu, quart]

/-! ## Rescaled passage -/

section
open Window

-- Single-sided equations first. Later the two sides will be combined
-- with the entrance shear, to eliminate y and i simultaneously.

def spin (H : Ul ℝ) := c.u + Lu * H

def mark (H Y r z j : Ul ℝ) : Ul Window :=
  pair (spin H) (pair (pair (Ly * Y) (c.i + Li * r)) (pair (Lz * z) (Lj * j)))

omit [Context] in
theorem basis_bound {g : Gauge (Ul ℝ)} :
    un eu ≼⟦g⟧ 1 ∧ un ey ≼⟦g⟧ 1 ∧ un ei ≼⟦g⟧ 1 ∧ un ez ≼⟦g⟧ 1 ∧ un ej ≼⟦g⟧ 1 := by
  pgrade [] unfolding [eu, ey, ei, ez, ej]

section
omit [Context]

variable {g : Gauge (Ul ℝ)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Ul E → Ul ℝ} {x v : Ul E} {w : Ul ℝ}

@[elab_without_expected_type]
theorem value (h : Good g ⊤ f x w) : f x ≼⟦g⟧ w := by
  trop [h.val]

theorem du (h : Good g ⊤ f x w) (hv : un v ≼⟦g⟧ 1) :
    Good g ⊤ (fun y => ud f y v) x w :=
  (h.ud le_top v).mono (by trop [hv])

end

theorem Wy_good : Good c.g ⊤ c.Wy c.base 1 := du valid.W basis_bound.2.1
theorem Wi_good : Good c.g ⊤ c.Wi c.base 1 := du valid.W basis_bound.2.2.1
theorem Wz_good : Good c.g ⊤ c.Wz c.base 1 := du valid.W basis_bound.2.2.2.1
theorem Wj_good : Good c.g ⊤ c.Wj c.base 1 := du valid.W basis_bound.2.2.2.2

variable {H Y r z j : Ul ℝ}

-- Conjunction as input and also as a Grade hint.
def FinArgs (H Y r z j : Ul ℝ) : Prop :=
  H ≼' 1 ∧ Y ≼' 1 ∧ r ≼' 1 ∧ z ≼' 1 ∧ j ≼' 1

theorem mark_near (hb : FinArgs H Y r z j) :
    un (mark H Y r z j - c.base) ≼' δ 1 := by
  pgrade tiny [units, hb] unfolding [mark, spin, Cal.base]

theorem mark_close (hb : FinArgs H Y r z j) :
    un (mark H Y r z j - c.base) ≺' 1 :=
  (mark_near hb).trans_lt tiny

private theorem mark_taylor {f : Ul Window → Ul ℝ}
    (hf : Good c.g ⊤ f c.base 1) (hb : FinArgs H Y r z j) :
    let x := c.base
    let a := Lu * H
    let b := Ly * Y
    let e := Li * r
    let p := Lz * z
    let q := Lj * j
    ud f x eu ≼' 1 ∧ ud f x ey ≼' 1 ∧ ud f x ei ≼' 1 ∧
    ud f x ez ≼' 1 ∧ ud f x ej ≼' 1 ∧
    ud2 f x ey eu ≼' 1 ∧ ud2 f x ey ey ≼' 1 ∧ ud2 f x ey ei ≼' 1 ∧
    ud2 f x ey ez ≼' 1 ∧ ud2 f x ey ej ≼' 1 ∧
    ud3 f x ey ey ey ≼' 1 ∧
    f (mark H Y r z j) -
      (f x + b * ud f x ey + (b² / 2) * ud2 f x ey ey + (b³ / 6) * ud3 f x ey ey ey +
        ((a * ud f x eu + e * ud f x ei + p * ud f x ez + q * ud f x ej) +
          b * (a * ud2 f x ey eu + e * ud2 f x ey ei +
            p * ud2 f x ey ez + q * ud2 f x ey ej))) ≼' δ 4 := by
  intro x a b e p q
  obtain ⟨hu, hy, hi, hz, hj⟩ := basis_bound (g := c.g)
  have hyf := du hf hy
  refine ⟨value (du hf hu), value hyf, value (du hf hi),
    value (du hf hz), value (du hf hj),
    value (du hyf hu), value (du hyf hy), value (du hyf hi),
    value (du hyf hz), value (du hyf hj), value (du (du hyf hy) hy), ?_⟩
  let v := a • eu + e • ei + p • ez + q • ej
  have h₁ : b ≼' δ 1 := by grade tiny [units, hb] unfolding [b]
  have h₂ : un v ≼' δ 2 := by pgrade tiny [units, hb] unfolding [v, a, e, p, q, eu, ei, ez, ej]
  have ht := hf.taylor_cusp le_top hy (h₁.trans_lt tiny)
    (h₂.trans_lt (by grade tiny []))
  have hm : c.base + b • ey + v = mark H Y r z j := by
    pgrade [] unfolding [Cal.base, v, a, b, e, p, q, mark, spin, eu, ey, ei, ez, ej]
  have ht' := ht.trans (show _ ≼' δ 4 by grade tiny [h₁, h₂])
  rw [hm] at ht'
  simp only [ud2, v, ud_add_input, ud_smul_input, smul_eq_mul] at ht'
  exact un_le.mp ht'

private theorem zy {x : Ul Window} (h : un (x - c.base) ≺' 1) :
    ud c.Wz x ey = ud c.Wy x ez :=
  ud2_symm ((valid.W h).toUCont.of_le le_top) ez ey

private theorem zyy :
    ud2 c.Wz c.base ey ey = c.Wyyz c.base := by
  refine Eq.trans ?_ (ud2_symm (Wy_good.ucont.of_le le_top) ez ey)
  exact ud_eq_of_monad gsmall (du Wz_good basis_bound.2.1).internal
    (du Wy_good basis_bound.2.2.2.1).internal (fun _ h => zy h) ey

theorem mark_Wi (hb : FinArgs H Y r z j) :
    c.Wi (mark H Y r z j) - (c.Wi c.base + Ly * Y * ud c.Wi c.base ey) ≼' δ 2 := by
  grade tiny [mark_taylor Wi_good hb, units, hb]

theorem mark_Wj (hb : FinArgs H Y r z j) :
    c.Wj (mark H Y r z j) - (c.Wj c.base + Lf / Lj * Y) ≼' δ 2 := by
  have he : ud c.Wj c.base ey = c.Wyj c.base := ud2_symm (valid.W.ucont.of_le le_top) ej ey
  grade tiny [mark_taylor Wj_good hb, units, hb, he, unit_eqns]

def zOff (H : Ul ℝ) : Ul ℝ :=
  c.Wz c.base + Lu * H * ud c.Wz c.base eu

theorem mark_Wz (hb : FinArgs H Y r z j) :
    c.Wz (mark H Y r z j) - (zOff H + Lf / Lz * (z - Y + Y² / 2)) ≼' δ 2.3 := by
  have he : ud c.Wz c.base ey = c.Wyz c.base ∧ ud c.Wz c.base ez = c.Wzz c.base :=
    ⟨ud2_symm (valid.W.ucont.of_le le_top) ez ey, rfl⟩
  grade tiny [mark_taylor Wz_good hb, units, hb, he, zyy, unit_eqns] unfolding [zOff]

def yOff (H r YY : Ul ℝ) : Ul ℝ :=
  c.Wy c.base + Lu * H * ud c.Wy c.base eu +
    Li * r * ud c.Wy c.base ei + Ly² * YY / 2 * ud2 c.Wy c.base ey ey

theorem mark_Wy (hb : FinArgs H Y r z j) :
    c.Wy (mark H Y r z j) -
      (yOff H r (Y²) + Lf / Ly * (H * Y - z + j + Y * z + quart / 6 * Y³))
      ≼' δ 3.3 := by
  have he :
      ud c.Wy c.base ey = 0 ∧
      ud c.Wy c.base ez = c.Wyz c.base ∧
      ud c.Wy c.base ej = c.Wyj c.base ∧
      ud2 c.Wy c.base ey eu = c.Wyyu c.base ∧
      ud2 c.Wy c.base ey ez = c.Wyyz c.base ∧
      ud3 c.Wy c.base ey ey ey = c.Wyyyy c.base :=
    ⟨valid.yy, rfl, rfl, rfl, rfl, rfl⟩
  grade tiny [mark_taylor Wy_good hb, units, hb, he, unit_eqns] unfolding [yOff]

end

/-! ## Unreduced half-action gradients -/

/-- Exterior and interior normalized variables. The exterior variables
(reusing `Window`) are the spin offset, the short base and the long base. -/
abbrev Total := Window × Pair

-- Exterior coordinates
scoped notation:max "H⟦" q "⟧" => Ul.fst (q : Ul Window)
scoped notation:max "s⟦" q "⟧" => Ul.fst (Ul.fst (Ul.snd (q : Ul Window)))
scoped notation:max "l⟦" q "⟧" => Ul.snd (Ul.fst (Ul.snd (q : Ul Window)))
scoped notation:max "u⟦" q "⟧" => Ul.fst (Ul.snd (Ul.snd (q : Ul Window)))
scoped notation:max "m⟦" q "⟧" => Ul.snd (Ul.snd (Ul.snd (q : Ul Window)))

-- Interior coordinates
scoped notation:max "y⟦" x "⟧" => Ul.fst (Ul.snd (x : Ul Total))
scoped notation:max "r⟦" x "⟧" => Ul.snd (Ul.snd (x : Ul Total))

section
variable (x : Ul Total)

def back : Ul Window :=
  mark H⟦x.fst⟧ (-y⟦x⟧) r⟦x⟧ (-s⟦x.fst⟧) l⟦x.fst⟧

def fwd : Ul Window :=
  mark H⟦x.fst⟧ y⟦x⟧ r⟦x⟧ u⟦x.fst⟧ m⟦x.fst⟧

/-- Centered entrance wind. -/
def inWind (r : Ul ℝ) : Ul ℝ :=
  c.profile c.i (Li / c.i * r) - c.wind c.i

def Ey : Ul ℝ := Ly / Lf * (-c.Wy (back x) + c.Wy (fwd x))

def Ei : Ul ℝ := Li / Lf * (c.Wi (back x) + c.Wi (fwd x) - 2 * c.Wi c.base + inWind r⟦x⟧)

def Ps : Ul ℝ := -Lz / Lf * (c.Wz (back x) - zOff H⟦x.fst⟧)
def Pl : Ul ℝ := Lj / Lf * (c.Wj (back x) - c.Wj c.base)
def Pu : Ul ℝ := Lz / Lf * (c.Wz (fwd x) - zOff H⟦x.fst⟧)
def Pm : Ul ℝ := Lj / Lf * (c.Wj (fwd x) - c.Wj c.base)

-- Model coefficients: Ey is approximately R*y − D.
def linR (q : Ul Window) := 2 * H⟦q⟧ - s⟦q⟧ + u⟦q⟧
def linD (q : Ul Window) := s⟦q⟧ + u⟦q⟧ + l⟦q⟧ - m⟦q⟧

end

theorem inWind_eq (r : Ul ℝ) :
    inWind r - 2 * c.Wi c.base = c.turn c.k (c.i + Li * r) := by
  rw [inWind, Cal.profile, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ valid.i_pos.ne']
  have h := valid.wind
  rw [Cal.turn] at h ⊢
  rw [← add_sub_assoc] at h
  rw [← sub_eq_zero.mp h, sub_add_eq_sub_sub_swap]

variable {x : Ul Total}

theorem back_args (hx : un x ≼' 1) :
    FinArgs H⟦x.fst⟧ (-y⟦x⟧) r⟦x⟧ (-s⟦x.fst⟧) l⟦x.fst⟧ := by pgrade [hx]

theorem fwd_args (hx : un x ≼' 1) :
    FinArgs H⟦x.fst⟧ y⟦x⟧ r⟦x⟧ u⟦x.fst⟧ m⟦x.fst⟧ := by pgrade [hx]

private theorem Ei_est (hx : un x ≼' 1) :
    Ei x - r⟦x⟧ ≼' δ 0.5 := by
  have hr : r⟦x⟧ ≼' 1 := by pgrade [hx]
  have h : Li / c.i * r⟦x⟧ ≺' 1 := by grade tiny [Li_unit, valid.i, hr]
  have hd : dw c.i = Lf / Li² := by rw [Li_sq, div_div_cancel₀ Lf_pos.ne']
  unfold Ei back fwd
  grade tiny [units, valid.i, hr, mark_Wi (back_args hx), mark_Wi (fwd_args hx),
    profile_rem valid.i_pos i_small h, hd] unfolding [inWind]

private theorem rest_est (hx : un x ≼' 1) :
    Ey x - (linR x.fst * y⟦x⟧ - linD x.fst + quart / 3 * y⟦x⟧³) ≼' δ 0.3 ∧
    Ps x - (s⟦x.fst⟧ - y⟦x⟧ - y⟦x⟧² / 2) ≼' δ 0.3 ∧
    Pl x - -y⟦x⟧ ≼' δ 0.3 ∧
    Pu x - (u⟦x.fst⟧ - y⟦x⟧ + y⟦x⟧² / 2) ≼' δ 0.3 ∧
    Pm x - y⟦x⟧ ≼' δ 0.3 := by
  have hb := back_args hx
  have hf := fwd_args hx
  have hy := mark_Wy hb
  rw [neg_sq] at hy
  unfold Ey Ps Pl Pu Pm back fwd
  grade tiny [units, hy, mark_Wy hf, mark_Wz hb, mark_Wz hf, mark_Wj hb, mark_Wj hf]
    unfolding [linR, linD]

/-! ## Jet bounds

Interpolate the small errors in the coarse gauge; this gives the needed
estimates also in the natural gauge.
-/

theorem back_close (hx : un x ≼' 1) : un (back x - c.base) ≺' 1 :=
  mark_close (back_args hx)

theorem fwd_close (hx : un x ≼' 1) : un (fwd x - c.base) ≺' 1 :=
  mark_close (fwd_args hx)

theorem u_le : c.u ≼' 1 := by trop [valid.u]

theorem back_good (hx : un x ≼' 1) : Good c.g ⊤ back x 1 := by
  unfold back mark spin
  ujet
  · exact hx
  · trop [tiny, units, valid.i, u_le]

theorem fwd_good (hx : un x ≼' 1) : Good c.g ⊤ fwd x 1 := by
  unfold fwd mark spin
  ujet
  · exact hx
  · trop [tiny, units, valid.i, u_le]

theorem inWind_good {r : Ul ℝ} (hr : r ≼' 1) :
    Good c.g ⊤ inWind r (δ (-1)) := by
  have hg := profile_good valid.i_pos i_small
  have hv := value hg
  rw [profile_zero] at hv
  unfold inWind
  ujet [hg]
  all_goals trop [tiny, hv, hr, valid.i, Li_unit, dwi_unit]

private theorem off_good (hx : un x ≼' 1) :
    Good c.g ⊤ (fun x : Ul Total => zOff H⟦x.fst⟧) x 1 := by
  unfold zOff
  ujet
  · exact hx
  · trop [tiny, Lu_unit, value Wz_good, value (du Wz_good basis_bound.1)]

private structure Rough (x : Ul Total) : Prop where
  ey : Good c.g ⊤ Ey x (δ (-4))
  ei : Good c.g ⊤ Ei x (δ (-4))
  ps : Good c.g ⊤ Ps x (δ (-4))
  pl : Good c.g ⊤ Pl x (δ (-4))
  pu : Good c.g ⊤ Pu x (δ (-4))
  pm : Good c.g ⊤ Pm x (δ (-4))

private theorem rough (hx : un x ≼' 1) : Rough x := by
  have hb : Good c.g ⊤ back x 1 := back_good hx
  have hf : Good c.g ⊤ fwd x 1 := fwd_good hx
  have cb := back_close hx
  have cf := fwd_close hx
  have hz : Good c.g ⊤ (fun x => zOff H⟦x.fst⟧) x 1 := off_good hx
  constructor
  · unfold Ey
    ujet [hb, hf, Wy_good]
    · exact cb
    · exact cf
    · trop [tiny, Ly_unit, Lf_unit]
  · unfold Ei
    ujet [hb, hf, Wi_good, inWind_good (r := r⟦x⟧) (by pgrade [hx])]
    · exact cb
    · exact cf
    · exact hx
    · trop [tiny, value Wi_good, Li_unit, Lf_unit]
  · unfold Ps
    ujet [hb, Wz_good, hz]
    · exact cb
    · trop [tiny, Lz_unit, Lf_unit]
  · unfold Pl
    ujet [hb, Wj_good]
    · exact cb
    · trop [tiny, Lj_unit, Lf_unit, value Wj_good]
  · unfold Pu
    ujet [hf, Wz_good, hz]
    · exact cf
    · trop [tiny, Lz_unit, Lf_unit]
  · unfold Pm
    ujet [hf, Wj_good]
    · exact cf
    · trop [tiny, Lj_unit, Lf_unit, value Wj_good]

/-- Common infinitesimal tolerance for leading errors. -/
def tol := δ 0.2 + |quart|

theorem tol_small : tol ≺⟦⊥⟧ 1 := by
  unfold tol
  trop [tiny_nat, quart_small]

def Leading (f : Ul Total → Ul ℝ) (x : Ul Total) (p : Ul Total → Ul ℝ) : Prop :=
  Good ⊥ ⊤ f x 1 ∧ Good ⊥ ⊤ (fun z => f z - p z) x tol

omit [Context] in
theorem bounded_shift {g : Gauge (Ul ℝ)} {E : Type} [NormedAddCommGroup E]
    {x z : Ul E} (hx : un x ≼⟦g⟧ 1)
    (hz : un (z - x) ≺⟦g⟧ 1) : un z ≼⟦g⟧ 1 := by
  rw [← sub_add_cancel z x]
  trop [hx, hz]

private theorem sharpen {f p : Ul Total → Ul ℝ} (a : ℚ) (hx : un x ≼' 1)
    (hf : Good c.g ⊤ f x (δ (-4))) (hp : Good c.g ⊤ p x 1)
    (h : ∀ z, un z ≼' 1 → f z - p z ≼' δ a) :
    Good c.g ⊤ (fun z => f z - p z) x (δ a) :=
  (hf.sub (hp.mono (by grade tiny []))).improve_scale valid.small
    (fun z hz => un_le.mpr (h z (bounded_shift hx hz)))

private theorem leading {f p : Ul Total → Ul ℝ} (hx : un x ≼⟦⊥⟧ 1)
    (hf : ∀ z, Rough z → Good c.g ⊤ f z (δ (-4)))
    (h : ∀ z, un z ≼' 1 → f z - p z ≼' δ 0.3)
    (hp : Good ⊥ ⊤ p x 1) : Leading f x p := by
  have herr : Good ⊥ ⊤ (fun z => f z - p z) x tol := by
    intro z hz
    have hb := (bounded_shift hx hz).mono (show ⊥ ≤ c.g from bot_le)
    have e := (sharpen 0.3 hb (hf z (rough hb)) ((hp.shift hz).gauge bot_le) h).jets
    exact ⟨e.toUCont, fun j hj => by unfold tol; trop [e.bound j hj, tiny]⟩
  refine ⟨?_, herr⟩
  simpa only [sub_add_cancel] using (herr.mono tol_small.le).add hp

theorem Ei_precise (hx : un x ≼' 1) :
    Good c.g ⊤ (fun z => Ei z - r⟦z⟧) x (δ 0.5) := by
  exact sharpen 0.5 hx (rough hx).ei (Good.id hx).snd.snd (fun _ => Ei_est)

section
variable (hx : un x ≼⟦⊥⟧ 1)
include hx

private theorem Ey0_leading :
    Leading Ey x (fun z => linR z.fst * y⟦z⟧ - linD z.fst + quart / 3 * y⟦z⟧³) := by
  refine leading hx (fun _ hr => hr.ey) (fun _ h => (rest_est h).1) ?_
  unfold linR linD
  ujet
  · exact hx
  · trop [quart_small]

theorem Ey_leading :
    Leading Ey x (fun z => linR z.fst * y⟦z⟧ - linD z.fst) := by
  have h : Good ⊥ ⊤ (fun z => quart / 3 * y⟦z⟧³) x tol := by
    ujet
    · exact hx
    · unfold tol
      trop
  refine ⟨(Ey0_leading hx).1, ?_⟩
  simpa only [← sub_sub, sub_add_cancel] using (Ey0_leading hx).2.add h

theorem Ei_leading : Leading Ei x (fun z => r⟦z⟧) :=
  leading hx (fun _ hr => hr.ei)
    (fun _ h => (Ei_est h).trans (by grade tiny [])) (Good.id hx).snd.snd

theorem Ps_leading : Leading Ps x (fun z => s⟦z.fst⟧ - y⟦z⟧ - y⟦z⟧² / 2) := by
  refine leading hx (fun _ hr => hr.ps) (fun _ h => (rest_est h).2.1) ?_
  ujet
  · exact hx
  all_goals trop

theorem Pl_leading : Leading Pl x (fun z => -y⟦z⟧) :=
  leading hx (fun _ hr => hr.pl) (fun _ h => (rest_est h).2.2.1) (Good.id hx).snd.fst.neg

theorem Pu_leading : Leading Pu x (fun z => u⟦z.fst⟧ - y⟦z⟧ + y⟦z⟧² / 2) := by
  refine leading hx (fun _ hr => hr.pu) (fun _ h => (rest_est h).2.2.2.1) ?_
  ujet
  · exact hx
  all_goals trop

theorem Pm_leading : Leading Pm x (fun z => y⟦z⟧) :=
  leading hx (fun _ hr => hr.pm) (fun _ h => (rest_est h).2.2.2.2) (Good.id hx).snd.fst

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
