module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Setup of the two asymptotic parameters for the FullSha proof.
First choose `u = k.u` large enough in terms of fixed data such as the
dimension. With `u` fixed, let `n = s.n` grow. The radix `s.r` is `2^n`,
and the main parameter `s.P` is `(2^n)^(u^3)`.

* `k : Knob`, filter `huge` (`k.u` grows).
* `s : Stage k`, filter `k.life` (`s.n` grows).
Thus typically asymptotics interleave `∀ᶠ k in huge, ∀ᶠ s in k.life, ...`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open Filter

@[ext]
structure Knob where
  u : ℕ
  umin : 1000000000000 ≤ u

@[ext]
structure Stage (k : Knob) where
  n : ℕ
  hn : 1 ≤ n

def huge : Filter Knob := .comap Knob.u atTop
def Knob.life (k : Knob) : Filter (Stage k) := .comap Stage.n atTop

lemma Knob.tendsto_u : Tendsto Knob.u huge atTop := tendsto_comap
lemma Knob.tendsto_n (k : Knob) : Tendsto Stage.n k.life atTop := tendsto_comap

instance : huge.NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨i, hi⟩ := mem_atTop_sets.mp ht
  exact ⟨⟨max i _, le_max_right _ _⟩, hi _ (le_max_left _ _)⟩

instance (k : Knob) : k.life.NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨i, hi⟩ := mem_atTop_sets.mp ht
  exact ⟨⟨max i _, le_max_right _ _⟩, hi _ (le_max_left _ _)⟩

namespace Knob
variable (k : Knob)

lemma hu : 2 ≤ k.u := le_trans (by decide) k.umin
lemma u_pos : 0 < k.u := lt_of_lt_of_le (by decide) k.hu
instance : NeZero k.u := ⟨k.u_pos.ne'⟩

def a : ℝ := 1 / (k.u : ℝ)

lemma a_pos : 0 < k.a := one_div_pos.mpr (Nat.cast_pos.mpr k.u_pos)

end Knob

namespace Stage

opaque pwrFn : { f : ℕ → ℕ → ℕ // ∀ x y, f x y = x ^ y } := ⟨_, fun _ _ => rfl⟩

/-- Opaque natural exponentiation. Avoids costly definitional reductions at large exponents. -/
def pwr (x y : ℕ) : ℕ := pwrFn.val x y

lemma pwr_eq (x y : ℕ) : pwr x y = x ^ y := pwrFn.property x y

variable {k : Knob} (s : Stage k)

/-- Radix `2^n`. -/
def r : ℕ := pwr 2 s.n
/-- `r^i`. -/
def dy (i : ℕ) : ℕ := pwr s.r i
/-- Main asymptotic parameter (integer). -/
def base : ℕ := s.dy (k.u ^ 3)
/-- `base^i`. -/
def pow (i : ℕ) : ℕ := pwr s.base i

def P : ℝ := s.base

def L : ℝ := Real.log s.P ^ (0.01 : ℝ)

def θ : ℝ := s.P ^ ((0.6 : ℝ) - k.a)

def m : ℕ := s.pow 100
def D : ℕ := s.pow (k.u ^ 4)
def W : ℕ := s.pow 30000

lemma r_eq : s.r = 2 ^ s.n := pwr_eq ..
lemma dy_eq (i) : s.dy i = s.r ^ i := pwr_eq ..
lemma base_eq : s.base = s.r ^ (k.u ^ 3) := s.dy_eq _
lemma pow_eq (i) : s.pow i = s.base ^ i := pwr_eq ..

lemma pow_eq_dy (i) : s.pow i = s.dy (i * k.u ^ 3) := by
  rw [pow_eq, base_eq, dy_eq, pow_mul']

lemma n_pos : 0 < s.n := s.hn

lemma one_lt_r : 1 < s.r := by
  rw [r_eq]
  exact one_lt_pow₀ (by decide) s.n_pos.ne'

lemma r_le_base : s.r ≤ s.base := by
  rw [base_eq]
  exact Nat.le_self_pow (pow_ne_zero _ k.u_pos.ne') _

lemma one_lt_base : 1 < s.base := s.one_lt_r.trans_le s.r_le_base

lemma r_pos : 0 < s.r := lt_trans Nat.zero_lt_one s.one_lt_r
lemma base_pos : 0 < s.base := lt_trans Nat.zero_lt_one s.one_lt_base

lemma dy_pos (i) : 0 < s.dy i := (s.dy_eq i).symm ▸ Nat.pow_pos s.r_pos
lemma pow_pos (i) : 0 < s.pow i := (s.pow_eq i).symm ▸ Nat.pow_pos s.base_pos

lemma m_pos : 0 < s.m := s.pow_pos _
lemma D_pos : 0 < s.D := s.pow_pos _
lemma W_pos : 0 < s.W := s.pow_pos _

instance : NeZero s.n := ⟨s.n_pos.ne'⟩
instance : NeZero s.r := ⟨s.r_pos.ne'⟩
instance (i) : NeZero (s.dy i) := ⟨(s.dy_pos i).ne'⟩
instance : NeZero s.base := ⟨s.base_pos.ne'⟩
instance (i) : NeZero (s.pow i) := ⟨(s.pow_pos i).ne'⟩
instance : NeZero s.m := ⟨s.m_pos.ne'⟩
instance : NeZero s.D := ⟨s.D_pos.ne'⟩
instance : NeZero s.W := ⟨s.W_pos.ne'⟩

lemma one_lt_P : 1 < s.P := Nat.one_lt_cast.mpr s.one_lt_base

lemma P_pos : 0 < s.P := Nat.cast_pos.mpr s.base_pos

lemma log_P_pos : 0 < Real.log s.P := Real.log_pos s.one_lt_P

lemma L_pos : 0 < s.L := Real.rpow_pos_of_pos s.log_P_pos _

lemma θ_pos : 0 < s.θ := Real.rpow_pos_of_pos s.P_pos _

lemma cast_base : (s.base : ℝ) = s.P := rfl

lemma cast_pow (i) : (s.pow i : ℝ) = s.P ^ (i : ℝ) := by
  rw [pow_eq, Nat.cast_pow, cast_base, Real.rpow_natCast]

lemma cast_dy (i) : (s.dy i : ℝ) = s.P ^ ((i : ℝ) / (k.u : ℝ) ^ 3) := by
  rw [dy_eq, Nat.cast_pow, P, base_eq, Nat.cast_pow, ← Real.rpow_natCast_mul
    (Nat.cast_nonneg _), Nat.cast_pow, mul_div_cancel₀, Real.rpow_natCast]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr k.u_pos.ne')

lemma cast_r : (s.r : ℝ) = s.P ^ (1 / (k.u : ℝ) ^ 3) := by
  simpa only [dy_eq, pow_one, Nat.cast_one] using s.cast_dy 1

lemma cast_m : (s.m : ℝ) = s.P ^ (100 : ℝ) := by
  simpa only [m, Nat.cast_ofNat] using s.cast_pow 100

lemma cast_D : (s.D : ℝ) = s.P ^ ((k.u : ℝ) ^ 4) := by
  rw [D, cast_pow, Nat.cast_pow]

lemma cast_W : (s.W : ℝ) = s.P ^ (30000 : ℝ) := by
  simpa only [W, Nat.cast_ofNat] using s.cast_pow 30000

lemma log_P_eq :
    Real.log s.P = (k.u : ℝ) ^ 3 * ((s.n : ℝ) * Real.log 2) := by
  rw [P, base_eq, r_eq, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow]

lemma log_r :
    Real.log (s.r : ℝ) = Real.log s.P / (k.u : ℝ) ^ 3 := by
  rw [cast_r, Real.log_rpow s.P_pos]
  ring

lemma cast_n :
    (s.n : ℝ) = Real.log s.P / ((k.u : ℝ) ^ 3 * Real.log 2) := by
  rw [log_P_eq, eq_div_iff (mul_ne_zero (pow_ne_zero _
    (Nat.cast_ne_zero.mpr k.u_pos.ne')) (Real.log_pos (by norm_num)).ne')]
  ring

lemma one_lt_log_P : 1 < Real.log s.P := by
  rw [log_P_eq]
  calc
    _ < (2 : ℝ) ^ 3 * (1 * (1 - (2 : ℝ)⁻¹)) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact_mod_cast k.hu
      · exact_mod_cast s.hn
      · exact Real.one_sub_inv_le_log_of_pos (by norm_num)

lemma one_lt_L : 1 < s.L := Real.one_lt_rpow s.one_lt_log_P (by norm_num)

private lemma expθ_pos (k : Knob) : 0 < (0.6 : ℝ) - k.a := by
  rw [Knob.a, sub_pos, div_lt_iff₀ (Nat.cast_pos.mpr k.u_pos)]
  have : (2 : ℝ) ≤ k.u := by exact_mod_cast k.hu
  linarith

lemma one_lt_θ : 1 < s.θ := Real.one_lt_rpow s.one_lt_P (expθ_pos k)

end Stage

namespace Knob
variable (k : Knob)

lemma tendsto_cast_u : Tendsto (fun k => (k.u : ℝ)) huge atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_u

lemma tendsto_r : Tendsto Stage.r k.life atTop := by
  refine Tendsto.congr' ?_ ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (2 : ℕ))).comp k.tendsto_n)
  exact Eventually.of_forall fun s => s.r_eq.symm

lemma tendsto_base : Tendsto Stage.base k.life atTop :=
  tendsto_atTop_mono Stage.r_le_base k.tendsto_r

lemma tendsto_P : Tendsto Stage.P k.life atTop :=
  tendsto_natCast_atTop_atTop.comp k.tendsto_base

lemma tendsto_log_P : Tendsto (fun s => Real.log s.P) k.life atTop :=
  Real.tendsto_log_atTop.comp k.tendsto_P

lemma tendsto_L : Tendsto Stage.L k.life atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp k.tendsto_log_P

lemma tendsto_θ : Tendsto Stage.θ k.life atTop :=
  (tendsto_rpow_atTop (Stage.expθ_pos k)).comp k.tendsto_P

end Knob

namespace Stage
variable {k : Knob} (s : Stage k)

lemma dy_two (i) : s.dy i = 2 ^ (i * s.n) := by rw [dy_eq, r_eq, pow_mul']

lemma base_two : s.base = 2 ^ (k.u ^ 3 * s.n) := s.dy_two _

lemma pow_two_eq (i) : s.pow i = 2 ^ (i * k.u ^ 3 * s.n) := by
  rw [pow_eq_dy, dy_two]

lemma dy_add (i j) : s.dy (i + j) = s.dy i * s.dy j := by
  rw [dy_eq, dy_eq, dy_eq, pow_add]

lemma pow_add_eq (i j) : s.pow (i + j) = s.pow i * s.pow j := by
  rw [pow_eq, pow_eq, pow_eq, pow_add]

lemma dy_dvd {i j} (h : i ≤ j) : s.dy i ∣ s.dy j := by
  rw [dy_eq, dy_eq]; exact pow_dvd_pow _ h

lemma pow_dvd_of_le {i j} (h : i ≤ j) : s.pow i ∣ s.pow j := by
  rw [pow_eq, pow_eq]; exact pow_dvd_pow _ h

lemma base_dvd_pow {i} (h : i ≠ 0) : s.base ∣ s.pow i := by
  rw [pow_eq]; exact dvd_pow_self _ h

lemma r_dvd_base : s.r ∣ s.base := by
  rw [base_eq]; exact dvd_pow_self _ (pow_ne_zero _ k.u_pos.ne')

lemma r_dvd_D : s.r ∣ s.D :=
  s.r_dvd_base.trans (s.base_dvd_pow (pow_ne_zero _ k.u_pos.ne'))

end Stage

/-! ### Positivity -/

open Lean Meta Qq Mathlib.Meta.Positivity

meta def singlePosExt (thm : Name) : PositivityExt where
  eval {u _α} _zα pα? e :=
    match pα? with
    | none => pure .none
    | some _pα => withNewMCtxDepth do
      let c := mkConst thm
      let (args, _, ty) ← forallMetaTelescope (← inferType c)
      unless ← withReducibleAndInstances <| isDefEq ty q(0 < $e) do
        return .none
      let pr ← instantiateMVars (mkAppN c args)
      return if pr.hasMVar then .none else .positive pr

@[positivity Knob.u _]
meta def Knob.u_posExt : PositivityExt := singlePosExt ``Knob.u_pos

@[positivity Knob.a _]
meta def Knob.a_posExt : PositivityExt := singlePosExt ``Knob.a_pos

@[positivity @Stage.n _ _]
meta def Stage.n_posExt : PositivityExt := singlePosExt ``Stage.n_pos

@[positivity @Stage.r _ _]
meta def Stage.r_posExt : PositivityExt := singlePosExt ``Stage.r_pos

@[positivity @Stage.dy _ _ _]
meta def Stage.dy_posExt : PositivityExt := singlePosExt ``Stage.dy_pos

@[positivity @Stage.base _ _]
meta def Stage.base_posExt : PositivityExt := singlePosExt ``Stage.base_pos

@[positivity @Stage.pow _ _ _]
meta def Stage.pow_posExt : PositivityExt := singlePosExt ``Stage.pow_pos

@[positivity @Stage.P _ _]
meta def Stage.P_posExt : PositivityExt := singlePosExt ``Stage.P_pos

@[positivity @Stage.L _ _]
meta def Stage.L_posExt : PositivityExt := singlePosExt ``Stage.L_pos

@[positivity @Stage.θ _ _]
meta def Stage.θ_posExt : PositivityExt := singlePosExt ``Stage.θ_pos

@[positivity @Stage.m _ _]
meta def Stage.m_posExt : PositivityExt := singlePosExt ``Stage.m_pos

@[positivity @Stage.D _ _]
meta def Stage.D_posExt : PositivityExt := singlePosExt ``Stage.D_pos

@[positivity @Stage.W _ _]
meta def Stage.W_posExt : PositivityExt := singlePosExt ``Stage.W_pos

@[positivity Real.log (@Stage.P _ _)]
meta def Stage.log_P_posExt : PositivityExt := singlePosExt ``Stage.log_P_pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
