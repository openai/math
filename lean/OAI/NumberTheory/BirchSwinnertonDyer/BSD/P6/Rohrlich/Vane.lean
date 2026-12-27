module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Shelter

/-! Cusp shifts and phase arithmetic. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Function.Periodic UpperHalfPlane
open scoped MatrixGroups Real

variable {q : ℕ}

structure Vane (a : (ZMod q)ˣ) where
  A : ℤ
  D : ℤ
  B : ℤ
  eqA : (A : ZMod q) = a
  eqD : (D : ZMod q) = a⁻¹.val
  det : A*D - B*q = 1

instance [NeZero q] (a : (ZMod q)ˣ) : Nonempty (Vane a) := by
  let A : ℤ := a.val.val
  let D : ℤ := a⁻¹.val.val
  have ea : (A : ZMod q) = a := by simp [A]
  have ed : (D : ZMod q) = a⁻¹.val := by simp [D]
  have dvd : (q:ℤ) ∣ A*D-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ea, ed]
  obtain ⟨B,h⟩ := dvd
  exact ⟨⟨A,D,B,ea,ed,by linear_combination h⟩⟩

namespace Vane
variable {a : (ZMod q)ˣ} (v : Vane a) (g : Tilt q) (N : ℕ)

def γ : SL(2,ℤ) := ⟨!![v.A,v.B;q,v.D], by simpa using v.det⟩

def shift (u : ℤ) : Vane (a * g.tiltUnit N u) where
  A := v.A * (1 + N*g.S*u)
  D := v.D * (1 - N*g.S*u)
  B := v.B - v.A*v.D * g.sq_dvd.choose * N^2 * u^2
  eqA := by
    push_cast
    rw [v.eqA]
    rfl
  eqD := by
    push_cast
    rw [v.eqD, mul_inv]
    rfl
  det := by
    have e : (g.S:ℤ)^2 = q * (g.sq_dvd.choose:ℤ) := by exact_mod_cast g.sq_dvd.choose_spec
    linear_combination v.det - v.A*v.D*N^2*u^2*e

lemma reduce_shift (u : ℤ) : reduce N (v.shift g N u).γ = reduce N v.γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduce, shift, γ]

variable [NeZero q]

def w {y : ℝ} (hy : 0 < y) : ℍ :=
  (-(v.D:ℝ)/q) +ᵥ point (1/((q:ℝ)^2 * y)) (by have := NeZero.pos q; positivity)

lemma γ_w {y : ℝ} (hy : 0 < y) :
    v.γ • v.w hy = ((v.A:ℝ)/q) +ᵥ point y hy := by
  have qne : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have yne : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  ext
  rw [coe_specialLinearGroup_apply]
  simp [γ, w, point]
  rw [show (q:ℂ) * (-v.D / q + (y:ℂ)⁻¹ * ((q:ℂ)^2)⁻¹ * Complex.I) + v.D =
    Complex.I / (q*y) by field_simp; ring, div_eq_iff (by simp [qne,yne])]
  have e : (v.A:ℂ)*v.D-v.B*q = 1 := by exact_mod_cast v.det
  linear_combination (norm := (field_simp; ring)) -e/q - Complex.I_sq/q

lemma apply_w {F : ℍ → ℂ} (per : Period 1 F) {y : ℝ} (hy : 0 < y) :
    F (v.γ • v.w hy) = F (((a.val.val:ℝ)/q) +ᵥ point y hy) := by
  have : (q:ℤ) ∣ v.A - a.val.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [v.eqA]
  obtain ⟨k,hk⟩ := this
  have hp : Function.Periodic (fun x : ℝ => F (x +ᵥ point y hy)) 1 := by
    intro x
    dsimp only
    rw [add_comm,add_vadd]
    exact per _
  have e : (v.A:ℝ) - a.val.val = q*k := by exact_mod_cast hk
  rw [γ_w, show (v.A:ℝ)/q = a.val.val/q + k*1 by
    have := NeZero.pos q
    linear_combination (norm := (field_simp; ring)) e/q]
  exact hp.int_mul k _

def wave (t : ZMod q) (n : ℕ) {y : ℝ} (hy : 0 < y) :=
  ZMod.stdAddChar (a.val * -t) * qParam N (v.w hy)^n

private lemma wave_exp (t : ZMod q) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    v.wave N t n hy = Complex.exp
      (2 * π * Complex.I * (v.A * -(t.val:ℂ)) / q +
        n * (2 * π * Complex.I * (v.w hy : ℂ) / N)) := by
  have e : a.val * -t = ((v.A * -(t.val:ℤ) : ℤ) : ZMod q) := by simp [v.eqA]
  rw [wave, e, ZMod.stdAddChar_coe,Complex.exp_add,Complex.exp_nat_mul,qParam]
  push_cast
  rfl

lemma wave_shift [NeZero N] (t : ZMod q) (n : ℕ) {y : ℝ} (hy : 0 < y) (u : ℤ) :
    (v.shift g N u).wave N t n hy =
      ZMod.stdAddChar ((u : ZMod g.R) * g.slope N n t a) * v.wave N t n hy := by
  have e : g.slope N n t a =
      ((n*v.D - N*t.val*v.A : ℤ) : ZMod g.R) := by
    rw [← map_intCast g.red]
    simp [Tilt.slope, v.eqA, v.eqD]
  rw [wave_exp,wave_exp,e,← Int.cast_mul,ZMod.stdAddChar_coe,← Complex.exp_add]
  congr 1
  simp only [w, shift, coe_vadd]
  push_cast
  have hr : (g.R:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have eq : (g.R:ℂ)*g.S = q := by exact_mod_cast g.mul
  linear_combination (norm := (field_simp; ring))
    (2*π*Complex.I*u*(n*v.D-N*t.val*v.A))/(q*g.R)*eq

lemma wave_norm (t : ZMod q) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖v.wave N t n hy‖ = Real.exp (-(2*π/(N*q^2*y))) ^ n := by
  have im : (v.w hy : ℂ).im = 1/(q^2*y) := by
    simp only [w,point,coe_vadd,Complex.add_im,Complex.ofReal_im,
      zero_add,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,zero_mul, add_zero]
  rw [wave,norm_mul,norm_pow,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_qParam,
    im, show -2*π*(1/(q^2*y))/N = -(2*π/(N*q^2*y)) by field_simp]

end Vane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
