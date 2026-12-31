module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderProfiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam

/-!
# Trigonometric expansions

Request multiplication by stamp profiles or sigmoid probe weights via
finite sums over harmonics, i.e., temporal delays. Cp3, Cp4, Vi.
The harmonic coefficients themselves are complex rationals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
public section
noncomputable section

open Real (pi cos sin)
open Complex (I)

@[expose] section

/-- Frequencies on band scale (units π) and tile or pitch scale (units 2π). -/
abbrev Mode := ℤ × ℤ

def mode (k : Mode) (t y : ℝ) : ℂ :=
  Complex.exp (↑(pi * (k.1 * t + 2 * k.2 * y)) * I)

lemma mode_zero (t y) : mode 0 t y = 1 := by simp [mode]

lemma mode_add (k l) (t y) :
    mode (k+l) t y = mode k t y * mode l t y := by
  rw [mode, mode, mode, ← Complex.exp_add]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  ring

def Gaussian (z : ℂ) : Prop :=
  (∃ r : ℚ, z.re = r) ∧ ∃ r : ℚ, z.im = r

namespace Gaussian

lemma cast (q : ℚ) : Gaussian ↑q :=
  ⟨⟨q, by simp⟩, ⟨0, by simp⟩⟩

lemma zero : Gaussian 0 := by simpa using cast 0
lemma one : Gaussian 1 := by simpa using cast 1

lemma add {x y} : Gaussian x → Gaussian y → Gaussian (x+y) := by
  rintro ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
  exact ⟨⟨a+c, by simp [ha, hc]⟩, b+d, by simp [hb, hd]⟩

lemma neg {x} : Gaussian x → Gaussian (-x) := by
  rintro ⟨⟨a, ha⟩, b, hb⟩
  exact ⟨⟨-a, by simp [ha]⟩, -b, by simp [hb]⟩

lemma mul {x y} : Gaussian x → Gaussian y → Gaussian (x*y) := by
  rintro ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
  exact ⟨⟨a*c-b*d, by simp [ha,hb,hc,hd]⟩, a*d+b*c, by simp [ha,hb,hc,hd]⟩

end Gaussian

end

private def ringGI : Subring ℂ where
  carrier := {z | Gaussian z}
  zero_mem' := Gaussian.zero
  one_mem' := Gaussian.one
  add_mem' := Gaussian.add
  neg_mem' := Gaussian.neg
  mul_mem' := Gaussian.mul

private abbrev Poly := AddMonoidAlgebra ringGI Mode

private def character (t y : ℝ) : Multiplicative Mode →* ℂ where
  toFun a := mode a.toAdd t y
  map_one' := mode_zero t y
  map_mul' _ _ := mode_add ..

private def ev (t y : ℝ) : Poly →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom ringGI.subtype (character t y) (fun _ _ => mul_comm _ _)

private lemma ev_single (k : Mode) (c) (t y) :
    ev t y (AddMonoidAlgebra.single k c) = c * mode k t y :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

private def modes (p : Poly) := insert 0 p.coeff.support

private lemma formula (p : Poly) (t y) :
    ∑ k ∈ modes p, (p.coeff k : ℂ) * mode k t y = ev t y p := by
  change _ = ∑ k ∈ p.coeff.support, (p.coeff k : ℂ) * mode k t y
  symm
  refine Finset.sum_subset (Finset.subset_insert ..) fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.mp hk]
  exact zero_mul _

private def halfP : Poly :=
  AddMonoidAlgebra.single 0 ⟨1/2, show Gaussian _ from by
    simpa using Gaussian.cast (1/2)⟩

private def iP : Poly :=
  AddMonoidAlgebra.single 0 ⟨I, show Gaussian _ from
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩⟩

private lemma ev_half (t y) : ev t y halfP = 1/2 := by
  rw [halfP, ev_single, mode_zero, mul_one]

private lemma ev_i (t y) : ev t y iP = I := by
  rw [iP, ev_single, mode_zero, mul_one]

private def basisP (k : Mode) : Poly := AddMonoidAlgebra.single k 1

private lemma ev_basis (k) (t y) : ev t y (basisP k) = mode k t y := by
  rw [basisP, ev_single]
  exact one_mul _

private def cosP (k : Mode) : Poly :=
  (basisP k + basisP (-k)) * halfP

private def sinP (k : Mode) : Poly :=
  (basisP (-k) - basisP k) * iP * halfP

private lemma mode_neg (k : Mode) (t y) :
    mode (-k) t y = Complex.exp (-(↑(pi * (k.1 * t + 2 * k.2 * y)) : ℂ) * I) := by
  simp only [mode, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg,
    ← neg_add, Complex.ofReal_neg]

private lemma ev_cos (k) (t y) :
    ev t y (cosP k) = cos (pi * (k.1 * t + 2 * k.2 * y)) := by
  rw [cosP, map_mul, map_add, ev_basis, ev_basis, ev_half, mode_neg, mode,
    Complex.ofReal_cos, Complex.cos, mul_one_div]

private lemma ev_sin (k) (t y) :
    ev t y (sinP k) = sin (pi * (k.1 * t + 2 * k.2 * y)) := by
  rw [sinP, map_mul, map_mul, map_sub, ev_basis, ev_basis, ev_i, ev_half, mode_neg, mode,
    Complex.ofReal_sin, Complex.sin, mul_one_div]

private def stampP (m : ℕ) : Poly :=
  ((halfP + cosP (1,0) * halfP) * (halfP - cosP (0,1) * halfP)) ^ m

def stampModes (m : ℕ) : Finset Mode := modes (stampP m)
def stampCoeff (m : ℕ) (k : Mode) : ℂ := (stampP m).coeff k

lemma gaussian_stampCoeff (m k) : Gaussian (stampCoeff m k) :=
  ((stampP m).coeff k).2

lemma zero_mem_stampModes (m) : 0 ∈ stampModes m := Finset.mem_insert_self ..

lemma sum_stampModes (m t y) :
    ∑ k ∈ stampModes m, stampCoeff m k * mode k t y = stamp m t y := by
  unfold stampModes stampCoeff
  rw [formula, stampP]
  simp only [map_pow, map_mul, map_add, map_sub, ev_half, ev_cos, stamp]
  rw [pow_mul, mul_pow _ _ 2, Real.cos_sq, Real.sin_sq_eq_half_sub]
  rw [show 2*(pi*t/2) = pi*t by ring, show 2*(pi*y) = pi*(2*y) by ring]
  push_cast
  simp only [one_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add, mul_one_div]

private def sigP : ℕ → Poly
  | 0 => (1 + sinP (0,1)) * halfP
  | n+1 => 3 * sigP n^2 - 2 * sigP n^3

private def probeP (n : ℕ) (s : Bool) : Poly :=
  if s then sigP n else 1 - sigP n

def probeModes (n : ℕ) (s : Bool) : Finset Mode := modes (probeP n s)
def probeCoeff (n : ℕ) (s : Bool) (k : Mode) : ℂ := (probeP n s).coeff k

lemma gaussian_probeCoeff (n s k) : Gaussian (probeCoeff n s k) :=
  ((probeP n s).coeff k).2

lemma zero_mem_probeModes (n s) : 0 ∈ probeModes n s := Finset.mem_insert_self ..

lemma sum_probeModes (n s y) :
    ∑ k ∈ probeModes n s, probeCoeff n s k * mode k 0 y = probeWeight n s y := by
  unfold probeModes probeCoeff
  rw [formula, probeP]
  have : ev 0 y (sigP n) = sigmoid n ((1 + sin (2*pi*y)) / 2) := by
    induction n with
    | zero =>
      change _ = (↑((1 + sin (2*pi*y)) / 2) : ℂ)
      rw [sigP, map_mul, map_add, map_one, ev_sin, ev_half]
      rw [show 2*pi*y = pi*(2*y) by ring]
      push_cast
      simp only [mul_zero, mul_one, zero_add, mul_one_div]
    | succ n ih =>
      rw [sigP, map_sub, map_mul, map_mul, map_ofNat, map_ofNat,
        map_pow, map_pow, ih, sigmoid_succ]
      push_cast
      rfl
  unfold probeWeight
  split
  · exact this
  rw [map_sub, map_one, this, Complex.ofReal_sub, Complex.ofReal_one]

/-! ## Exact modulation

Dyadic choices ensure that the modulations obtainable from plain
temporal delays give precisely the desired tones (with no additional
constant phases).
-/

namespace Grid

variable (x : Grid)

@[expose] def stampRate (y : ℕ) (k : Mode) : ℝ :=
  pi * (k.1 / x.radius y + 2 * k.2 / x.width y)
@[expose] def heteroRate (y : ℕ) : ℝ := pi / (2 * x.width y)
@[expose] def probeRate (y : ℕ) (k : Mode) : ℝ := pi * (2 * k.2 / x.spacing y)

private lemma exp_period {a b : ℝ} (n : ℤ) (e : a = b + n * (2*pi)) :
    Complex.exp (a * I) = Complex.exp (b * I) := by
  rw [e]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable {y : ℕ} (hy : 0 < y)
include hy

private lemma wide_offset (q : ℝ) :
    ∃ n : ℤ, x.wide y q = q / x.radius y - 2 * n := by
  have h : 2 ∣ 2 ^ (x.edge * y) :=
    dvd_pow_self 2 (Nat.mul_pos x.edge_pos hy).ne'
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [wide, sub_div, one_div, radius, inv_inv]
  congr 1
  exact_mod_cast hn

private lemma fine_offset (q : ℝ) :
    ∃ n : ℤ, x.fine y q = q / x.width y - 4 * n := by
  have h₂ : 2 ≤ x.tile := le_trans (by have := x.b_pos; omega) x.tile_ge
  have h : 4 ∣ 2 ^ (x.tile * y) :=
    Nat.pow_dvd_pow 2 (h₂.trans (Nat.le_mul_of_pos_right _ hy))
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := x.four_dvd_half hy
  refine ⟨(n : ℤ)-m, ?_⟩
  rw [fine, point_zero, sub_div, sub_div, radius_eq,
      mul_div_cancel_right₀ _ (x.width_pos y).ne', one_div, width, inv_inv, hm]
  have : (2:ℝ) ^ (x.tile*y) = 4 * n := by exact_mod_cast hn
  push_cast
  rw [this, mul_sub]

lemma phase_stampRate (k q) :
    Complex.exp (↑(q * x.stampRate y k) * I) = mode k (x.wide y q) (x.fine y q) := by
  obtain ⟨a, ha⟩ := x.wide_offset hy q
  obtain ⟨b, hb⟩ := x.fine_offset hy q
  rw [mode, ha, hb, stampRate]
  apply exp_period (k.1 * a + 4 * k.2 * b)
  push_cast
  ring

lemma phase_heteroRate (q) :
    Complex.exp (↑(q * x.heteroRate y) * I) = hetero (x.fine y q) := by
  obtain ⟨b, hb⟩ := x.fine_offset hy q
  rw [hetero, hb, heteroRate]
  apply exp_period b
  rw [div_mul_eq_div_div]
  ring

omit hy in
lemma phase_probeRate (k q) :
    Complex.exp (↑(q * x.probeRate y k) * I) = mode k 0 ((q-1) / x.spacing y) := by
  rw [mode, probeRate]
  apply exp_period (k.2 * 2 ^ (x.pitch * y))
  rw [spacing, div_inv_eq_mul, div_inv_eq_mul]
  push_cast
  ring

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
