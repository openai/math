module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Normed instances and twist convention for complexified fields

`open scoped Cx` enables the instances; we use exactly the `Gauge.cx`
norm of the real probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx

set_option autoImplicit false

public section
noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def probeIso : Cx E ≃ₗ[ℝ] (ℂ →L[ℝ] E) := LinearMap.toContinuousLinearMap

theorem probeIso_apply (x : Cx E) (w : ℂ) : probeIso x w = x w := by rfl

scoped instance (priority := low) normed : NormedAddCommGroup (Cx E) :=
  NormedAddCommGroup.induced _ _ probeIso probeIso.injective

theorem norm_eq (x : Cx E) : ‖x‖ = ‖probeIso x‖ := rfl

scoped instance (priority := low) : NormedSpace ℝ (Cx E) :=
  .mk fun r x => by rw [norm_eq, map_smul, norm_smul, ← norm_eq]

theorem ball_iff {x : Cx E} {r : ℝ} : Gauge.ofNorm.cx x r ↔ ‖x‖ ≤ r := by
  constructor
  · intro h
    exact (probeIso x).opNorm_le_bound h.1 fun w => Gauge.cx_apply h w
  · intro h
    refine Gauge.ofNorm_valid.cx_unit_iff.mpr fun w hw => ?_
    exact le_trans ((probeIso x).le_opNorm w)
      (le_trans (mul_le_of_le_one_right (norm_nonneg x) hw) h)

scoped instance (priority := low) : NormedSpace ℂ (Cx E) :=
  .mk fun _ _ => ball_iff.mp (Gauge.ofNorm_valid.cx_smul _ (ball_iff.mpr (le_refl _)))

scoped instance (priority := low) [CompleteSpace E] : CompleteSpace (Cx E) :=
  let e : Cx E ≃ₗᵢ[ℝ] (ℂ →L[ℝ] E) := ⟨probeIso, fun _ => rfl⟩
  e.toIsometryEquiv.completeSpace

theorem ofNorm_cx : (Gauge.ofNorm (E := E)).cx = Gauge.ofNorm :=
  Gauge.ext fun _ _ => ball_iff

theorem norm_probe_le (x : Cx E) (w : ℂ) : ‖x w‖ ≤ ‖x‖ * ‖w‖ := (probeIso x).le_opNorm w

theorem norm_le {x : Cx E} {r : ℝ} (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖x w‖ ≤ r) : ‖x‖ ≤ r :=
  ball_iff.mp (Gauge.ofNorm_valid.cx_unit_iff.mpr h)

theorem norm_re_le (x : Cx E) : ‖x.re‖ ≤ ‖x‖ :=
  Gauge.ofNorm_valid.cx_re (ball_iff.mpr (le_refl _))

theorem norm_im_le (x : Cx E) : ‖x.im‖ ≤ ‖x‖ :=
  Gauge.ofNorm_valid.cx_im (ball_iff.mpr (le_refl _))

theorem norm_pair_le (u v : E) : ‖pair u v‖ ≤ ‖u‖ + ‖v‖ :=
  ball_iff.mp (Gauge.ofNorm_valid.cx_pair (le_refl _) (le_refl _))

theorem norm_single (u : E) : ‖single u‖ = ‖u‖ :=
  le_antisymm (ball_iff.mp (Gauge.ofNorm_valid.cx_single.mpr (le_refl _)))
    (Gauge.ofNorm_valid.cx_single.mp (ball_iff.mpr (le_refl _)))

end

@[expose] section

variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ## Evaluation -/

/-- Evaluation of a complexified function. -/
def «at» (x : Cx (α → E)) (t : α) : Cx E := map (LinearMap.proj t) x

@[simp] theorem at_apply (x : Cx (α → E)) (t : α) (w : ℂ) : x.at t w = x w t := rfl

def pack (x : α → Cx E) : Cx (α → E) :=
  ofLinear (LinearMap.pi fun t => (x t).toLinear)

@[simp] theorem pack_apply (x : α → Cx E) (w : ℂ) (t : α) : pack x w t = x t w := rfl
@[simp] theorem at_pack (x : α → Cx E) : (pack x).at = x := rfl
@[simp] theorem pack_at (x : Cx (α → E)) : pack x.at = x := rfl

/-- Complexification commutes with function spaces. -/
def piEquiv : Cx (α → E) ≃ₗ[ℂ] (α → Cx E) where
  toFun := Cx.at
  invFun := pack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := pack_at
  right_inv := at_pack

theorem ext_at {x y : Cx (α → E)} (h : ∀ t, x.at t = y.at t) : x = y :=
  piEquiv.injective (funext h)

/-- Multiply by a complex valued function. -/
def modulate (r : α → ℂ) : Cx (α → E) →ₗ[ℂ] Cx (α → E) where
  toFun x := pack fun t => r t • x.at t
  map_add' _ _ := rfl
  map_smul' c x := ext_at fun t => smul_comm (r t) c (x.at t)

@[simp] theorem at_modulate (r : α → ℂ) (x : Cx (α → E)) (t : α) :
    (modulate r x).at t = r t • x.at t := rfl

theorem modulate_apply (r : α → ℂ) (x : Cx (α → E)) (w : ℂ) (t : α) :
    modulate r x w t = x (w * r t) t := rfl

@[simp] theorem modulate_one (x : Cx (α → E)) : modulate 1 x = x :=
  ext_at fun t => one_smul ℂ (x.at t)

theorem modulate_mul (r s : α → ℂ) (x : Cx (α → E)) :
    modulate (r * s) x = modulate r (modulate s x) :=
  ext_at fun t => mul_smul (r t) (s t) (x.at t)

/-! ## Twist convention -/

section
variable [Add α]

/-- The shift by `P` multiplies by `z`. -/
def Twist (P : α) (z : ℂ) (x : Cx (α → E)) : Prop :=
  ∀ w t, x w (t + P) = x (w * z) t

variable {P : α} {z : ℂ} {x y : Cx (α → E)}

theorem twist_iff : Twist P z x ↔ ∀ t, x.at (t + P) = z • x.at t :=
  ⟨fun h t => ext fun w => h w t, fun h w t => DFunLike.congr_fun (h t) w⟩

theorem Twist.at_add (h : Twist P z x) (t : α) : x.at (t + P) = z • x.at t := twist_iff.mp h t

theorem twist_one_iff : Twist P 1 x ↔ ∀ w, Function.Periodic (x w) P := by
  simp only [Twist, mul_one, Function.Periodic]

theorem twist_zero (P : α) (z : ℂ) : Twist P z (0 : Cx (α → E)) := fun _ _ => rfl

theorem Twist.add (h : Twist P z x) (h' : Twist P z y) : Twist P z (x + y) :=
  fun w t => congrArg₂ (· + ·) (h w t) (h' w t)

theorem Twist.sub (h : Twist P z x) (h' : Twist P z y) : Twist P z (x - y) :=
  fun w t => congrArg₂ (· - ·) (h w t) (h' w t)

theorem Twist.real_smul (h : Twist P z x) (c : ℝ) : Twist P z (c • x) :=
  fun w t => congrArg (c • ·) (h w t)

theorem Twist.smul (h : Twist P z x) (c : ℂ) : Twist P z (c • x) := by
  intro w t
  rw [smul_apply, smul_apply, h, mul_right_comm]

theorem Twist.modulate (h : Twist P z x) {r : α → ℂ} {a : ℂ}
    (hr : ∀ t, r (t + P) = r t * a) : Twist P (z * a) (modulate r x) := by
  intro w t
  rw [modulate_apply, modulate_apply, h, hr]
  exact congrArg (x · t) (by ac_rfl)

end

section
variable [AddGroup α] {P : α} {z : ℂ} {x : Cx (α → E)}

theorem Twist.nsmul (h : Twist P z x) (n : ℕ) : Twist (n • P) (z ^ n) x := by
  induction n with
  | zero => intro w t; simp
  | succ n ih => intro w t; rw [succ_nsmul', ← add_assoc, ih, h, pow_succ, mul_assoc]

theorem Twist.inv (h : Twist P z x) : Twist (-P) z⁻¹ x := by
  intro w t
  by_cases hz : z = 0
  · have vanish (w : ℂ) (a : α) : x w a = 0 := by
      rw [← sub_add_cancel a P, h, hz, mul_zero, map_zero, Pi.zero_apply]
    rw [vanish, vanish]
  · conv_rhs => rw [← sub_add_cancel t P, h, mul_assoc, inv_mul_cancel₀ hz, mul_one,
      sub_eq_add_neg]

theorem Twist.zsmul (h : Twist P z x) (n : ℤ) : Twist (n • P) (z ^ n) x := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast]; exact h.nsmul _
  | negSucc n => rw [negSucc_zsmul, zpow_negSucc]; exact (h.nsmul _).inv

end

/-! ## Phase -/

/-- Carrier for unit twist (continuous branch near (z=1)). -/
def phase (P : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((↑(t / P) : ℂ) * ((z.arg : ℂ) * Complex.I))

variable {P : ℝ} {z : ℂ}

@[simp] theorem phase_ne (P : ℝ) (z : ℂ) (t : ℝ) : phase P z t ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem norm_phase (P : ℝ) (z : ℂ) (t : ℝ) : ‖phase P z t‖ = 1 := by
  simp [phase, Complex.norm_exp]

@[simp] theorem phase_one (P : ℝ) : phase P 1 = 1 := funext fun t => by simp [phase]

theorem phase_add (P : ℝ) (z : ℂ) (t s : ℝ) :
    phase P z (t + s) = phase P z t * phase P z s := by
  unfold phase
  rw [add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_shift (hp : P ≠ 0) (hz : ‖z‖ = 1) (t : ℝ) :
    phase P z (t + P) = phase P z t * z := by
  have e : phase P z P = z := by
    rw [phase, div_self hp, Complex.ofReal_one, one_mul]
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  rw [phase_add, e]

variable {z' : ℂ} {x : Cx (ℝ → E)}

theorem Twist.phase (h : Twist P z x) (hp : P ≠ 0) (hz : ‖z'‖ = 1) :
    Twist P (z * z') (Cx.modulate (phase P z') x) :=
  h.modulate (phase_shift hp hz)

theorem Twist.inv_phase (h : Twist P z x) (hp : P ≠ 0) (hz : ‖z'‖ = 1) :
    Twist P (z * z'⁻¹) (Cx.modulate (Cx.phase P z')⁻¹ x) :=
  h.modulate fun t => by rw [Pi.inv_apply, Pi.inv_apply, phase_shift hp hz, mul_inv]

@[simp] theorem phase_cancel (x : Cx (ℝ → E)) (P : ℝ) (z : ℂ) :
    modulate (phase P z) (modulate (phase P z)⁻¹ x) = x :=
  ext_at fun t => smul_inv_smul₀ (phase_ne P z t) (x.at t)

@[simp] theorem inv_phase_cancel (x : Cx (ℝ → E)) (P : ℝ) (z : ℂ) :
    modulate (phase P z)⁻¹ (modulate (phase P z) x) = x :=
  ext_at fun t => inv_smul_smul₀ (phase_ne P z t) (x.at t)

end
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
