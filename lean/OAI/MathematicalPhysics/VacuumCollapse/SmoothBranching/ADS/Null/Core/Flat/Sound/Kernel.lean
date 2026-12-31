module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound.Sums
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A discrete dispersive kernel estimate and sampled endpoint via TT*

For TT* in the core harmonic analysis. We want to allow a spatial
frequency cube of width k ≲ p (the wave frequency), not necessarily
the full annulus.

With a taper adapted to that width, we estimate the kernel by
k p / |t| using one discrete integration by parts. In particular
this doesn't require constructing smooth multipliers or applying
Poisson summation at the sharp scale. A logarithmic factor is within
budget.

We allow an extra carrier frequency for generality (to use the same
estimate also for non-wave components).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Micro Ultra RM
open scoped Real FastInstances FastInstances.Normed

open scoped ComplexConjugate

/-! ## Elementary geometry -/

variable {n : ℕ}

theorem rad_cost (x : Hy (V n)) : Ev (0 ≤ rad x) ∧ (rad x ≐ ‖x‖) := by
  have : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖) :=
    .of_forall ⟨norm_le_rad x, rad_le x⟩
  ugrow [this]

theorem rad_gap_cost (x y : Hy (V n)) : rad x - rad y ≲ ‖x - y‖ := by
  have : Ev (|rad x - rad y| ≤ rad (x - y)) := .of_forall (abs_rad_sub_rad_le x y)
  ugrow [this, rad_cost (x - y)]

theorem velocity_cost (σ : Hy Sense) (x : Hy (V 3)) :
    Ev (‖velocity σ x‖ ≤ 1 / 2) :=
  .of_forall ((norm_le_rad _).trans (velocity_rad_le ..))

theorem velocity_gap (σ : Hy Sense) (x y : Hy (V 3)) :
    ‖x‖ * ‖velocity σ x - velocity σ y‖ ≲ ‖x - y‖ := by
  have : Ev (rad x * rad (velocity σ x - velocity σ y) ≤ rad (x - y)) :=
    .of_forall (velocity_sub_le ..)
  ugrow [this, rad_cost x, rad_cost (velocity σ x - velocity σ y), rad_cost (x - y)]

/-- Dispersion relation (signed). -/
def cone (σ : Sense) (x : V 3) : ℝ := -(σ.val / 2) * rad x

theorem cone_cost (σ : Hy Sense) (x : Hy (V 3)) :
    cone σ x ≲ ‖x‖ := by
  have : Ev (|σ.val| = 1) := .of_forall σ.abs_val
  unfold cone
  ugrow [this, rad_cost x]

private theorem secant_eq (σ : Sense) (x y : V 3) :
    rad x * (cone σ y - cone σ x + velocity σ x ⬝ᵥ (y - x)) =
      σ.val / 4 * ((rad y - rad x) ^ 2 - rad (y - x) ^ 2) := by
  rw [cone, cone, mul_add, ← smul_eq_mul (rad x) (_ ⬝ᵥ _), ← smul_dotProduct,
    rad_smul_velocity, smul_dotProduct, smul_eq_mul]
  rw [rad_sq (y-x), sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x,
    ← rad_sq y, ← rad_sq x]
  ring

theorem secant (σ : Hy Sense) (x y : Hy (V 3)) :
    ‖x‖ * (cone σ y - cone σ x + velocity σ x ⬝ᵥ (y - x)) ≲ ‖y - x‖ ^ 2 := by
  have : Ev (rad x * (cone σ y - cone σ x + velocity σ x ⬝ᵥ (y - x)) =
      σ.val / 4 * ((rad y - rad x) ^ 2 - rad (y - x) ^ 2)) :=
    .of_forall (secant_eq ..)
  have hσ : Ev (|σ.val| = 1) := .of_forall σ.abs_val
  ugrow [this, hσ, rad_cost x, rad_cost (y - x), rad_gap_cost y x]

theorem coord_cost (x : Hy (V n)) (i : Hy (Fin n)) : x i ≲ ‖x‖ := by
  have : Ev (|x i| ≤ ‖x‖) := .of_forall (norm_le_pi_norm x i)
  ugrow [this]

theorem exists_axis (x : V 3) : ∃ i, |x i| = ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (|x ·|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (x i))).mpr fun j => hi j (Finset.mem_univ _))⟩

def axis (x : V 3) : Fin 3 := (exists_axis x).choose

theorem axis_eq (x : V 3) : |x (axis x)| = ‖x‖ :=
  (exists_axis x).choose_spec

/-- Inversion on a transverse plane. -/
private theorem inverse_cost (σ : Hy Sense) (x y : Hy (V 3)) (i : Hy (Fin 3))
    (hx : Ev (0 < ‖x‖)) (hi : Ev (|x i| = ‖x‖ ∧ x i = y i)) :
    ‖x - y‖ ≲ ‖velocity σ x - velocity σ y‖ * ‖y‖ := by
  have eq : Ev ((σ.val / 2) • (x - y) = (rad x - rad y) • velocity σ x +
      rad y • (velocity σ x - velocity σ y)) := by
    apply Ev.of_forall
    intro
    rw [sub_smul, smul_sub, smul_sub, rad_smul_velocity, rad_smul_velocity]
    abel
  have hσ : Ev (|σ.val| = 1) := .of_forall σ.abs_val
  have big : 1 ≲ velocity σ x i := by
    have : Ev (rad x * velocity σ x i = σ.val / 2 * x i) :=
      .of_forall (congrFun (rad_smul_velocity σ x) i)
    ugrow [hσ, hi, hx, this, rad_cost x]
  have : Ev ((rad x - rad y) * velocity σ x i +
      rad y * (velocity σ x - velocity σ y) i = 0) := by
    filter_upwards [eq, hi] with _ eq hi
    have := congrFun eq i
    rw [Pi.smul_apply, Pi.sub_apply, hi.2, sub_self, smul_zero] at this
    exact this.symm
  have gap : rad x - rad y ≲ ‖velocity σ x - velocity σ y‖ * ‖y‖ := by
    ugrow [big, this, rad_cost y, coord_cost (velocity σ x - velocity σ y) i]
  vgrow [eq, hσ, gap, rad_cost y, velocity_cost σ x]

theorem chord {x y : Hy ℝ} (h : Ev (|x - y| ≤ Real.pi)) :
    x - y ≲ ‖cis x - cis y‖ := by
  have : Ev (2 / Real.pi * |(x - y) / 2| ≤ |Real.sin ((x - y) / 2)| ∧
      ‖cis x - cis y‖ = |2 * Real.sin ((x - y) / 2)|) := by
    filter_upwards [h] with _ h
    constructor
    · apply Real.mul_abs_le_abs_sin
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
    · have e : cis x - cis y = (cis (x-y) - 1) * cis y := by
        rw [sub_mul, one_mul, ← cis_add, sub_add_cancel]
      rw [e, norm_mul, norm_cis, mul_one, cis, Complex.norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs]
  ugrow [this, Real.pi_pos]

theorem chord_hi (x y : Hy ℝ) : ‖cis x - cis y‖ ≲ x - y := by
  have : Ev (‖cis x - cis y‖ ≤ |x - y|) := .of_forall (norm_cis_sub_le x y)
  ugrow [this]

/-! ## The estimate -/

set_option genSizeOf false
set_option genInjectivity false

/-- For TT*. The offset allows moving an entire cube out to the annulus. -/
structure Wave where
  sign : Sense
  carrier : V 3

namespace Wave

def xi (w : Wave) (j : Λ 3) := freq j + w.carrier

def freqTime (w : Wave) (j : Λ 3) : ℝ := cone w.sign (w.xi j)

def speed (w : Wave) (j : Λ 3) : V 3 := velocity w.sign (w.xi j)

def tone (w : Wave) (t : ℝ) (x : V 3) (j : Λ 3) :=
  cis (freq j ⬝ᵥ x + t * w.freqTime j)

theorem norm_tone (w : Wave) (t x j) : ‖w.tone t x j‖ = 1 := norm_cis _

theorem tone_sub (w : Wave) (t x t' x' j) :
    w.tone (t - t') (x - x') j = w.tone t x j * conj (w.tone t' x' j) := by
  unfold tone
  rw [conj_cis, ← cis_add, dotProduct_sub]
  congr 1
  ring

def kernel (w : Wave) (s : Finset (Λ 3)) (W : Λ 3 → ℝ) (t : ℝ) (x : V 3) :=
  ∑ j ∈ s, W j * w.tone t x j

end Wave

/-- Unit lattice step. -/
def step (i : Fin 3) : Λ 3 := Pi.single i 1

/-- Requirements on taper. s also includes an extra layer beyond support. -/
structure Taper [Request] [Design] [Scene] (p k : Hy ℝ) (w : Hy Wave)
    (s : Hy (Finset (Λ 3))) (W : Hy (Λ 3 → ℝ)) : Prop where
  cube : Cube s k
  big : Ev (0 < p) ∧ (1 ≺ p)
  annulus {j : Hy (Λ 3)} : Ev (j ∈ s) → ‖w.xi j‖ ≐ p
  range : Ev (∀ j, 0 ≤ W j ∧ W j ≤ 1)
  lip (j : Hy (Λ 3)) (i : Hy (Fin 3)) : W (j - step i) - W j ≲[faint] k⁻¹
  support : Ev (∀ j, W j ≠ 0 → j ∈ s ∧ ∀ i, j + step i ∈ s)

namespace Kernel

/-! ### Discrete integration by parts

If D is the forward phase difference (in multiplicative form, minus one)
and F = λ + ∑|D|² with a positive floor λ, we can substitute
(λ + ∑|D|²)/F for 1 and recognize one D factor times the tone
as a forward difference. Summing moves it to a (signed)
backward difference on W·conj(D)/F.
-/

/-- Forward difference of the phase angle in direction i. -/
def tilt (w : Wave) (t : ℝ) (x : V 3) (j : Λ 3) (i : Fin 3) :=
  freq (step i) ⬝ᵥ x + t * (w.freqTime (j + step i) - w.freqTime j)

def D (w : Wave) (t : ℝ) (x : V 3) (j : Λ 3) (i : Fin 3) :=
  cis (tilt w t x j i) - 1

def denom (l : ℝ) (d : Fin 3 → ℂ) :=
  l + ∑ i, ‖d i‖ ^ 2

def coef (l : ℝ) (d : Fin 3 → ℂ) (i : Fin 3) :=
  conj (d i) / (denom l d : ℂ)

theorem tone_diff (w : Wave) (t x j i) :
    w.tone t x (j + step i) - w.tone t x j = D w t x j i * w.tone t x j := by
  unfold Wave.tone D tilt
  rw [sub_mul, one_mul, ← cis_add, freq_add, add_dotProduct]
  congr 2
  ring

theorem denom_min (l : ℝ) (d) : l ≤ denom l d :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem divisor_eq {l : ℝ} (hl : 0 < l) (d) :
    (l : ℂ) / denom l d + ∑ i, coef l d i * d i = 1 := by
  simp only [coef, div_mul_eq_mul_div, Complex.conj_mul', ← Finset.sum_div, ← add_div]
  have ne : (denom l d : ℂ) ≠ 0 := by
    exact_mod_cast (hl.trans_le (denom_min l d)).ne'
  rw [div_eq_one_iff_eq ne]
  simp [denom]

private theorem shift (s : Finset (Λ 3)) (u : Λ 3) (f g : Λ 3 → ℂ)
    (h : ∀ j, f j ≠ 0 → j ∈ s ∧ j + u ∈ s) :
    ∑ j ∈ s, f j * (g (j + u) - g j) = ∑ j ∈ s, (f (j-u) - f j) * g j := by
  classical
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, sub_left_inj]
  let t := s.filter fun j => f j ≠ 0
  have ht : t ⊆ s := Finset.filter_subset ..
  have ht' : t.image (· + u) ⊆ s := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact (h k (Finset.mem_filter.mp hk).2).2
  rw [← Finset.sum_subset ht]
  · rw [← Finset.sum_subset ht']
    · rw [Finset.sum_image (by intro x _ y _ e; exact add_right_cancel e)]
      simp only [add_sub_cancel_right]
    · intro j hj hn
      have : f (j-u) = 0 := by
        by_contra ne
        exact hn (Finset.mem_image.mpr
          ⟨j-u, Finset.mem_filter.mpr ⟨(h _ ne).1, ne⟩, sub_add_cancel ..⟩)
      rw [this, zero_mul]
  · intro j hj hn
    have : f j = 0 := by
      by_contra ne
      exact hn (Finset.mem_filter.mpr ⟨hj, ne⟩)
    rw [this, zero_mul]

/-- Coefficient left after IBP. -/
def remainder (l : ℝ) (d : Λ 3 → Fin 3 → ℂ) (W : Λ 3 → ℝ) (j : Λ 3) : ℂ :=
  W j * ((l : ℂ) / denom l (d j)) +
  ∑ i, (W (j - step i) * coef l (d (j - step i)) i - W j * coef l (d j) i)

theorem ibp (w : Wave) (t x) {s : Finset (Λ 3)} {W : Λ 3 → ℝ}
    (hw : ∀ j, W j ≠ 0 → j ∈ s ∧ ∀ i, j + step i ∈ s)
    {l : ℝ} (hl : 0 < l) :
    w.kernel s W t x =
      ∑ j ∈ s, remainder l (D w t x) W j * w.tone t x j := by
  let g := w.tone t x
  let d := D w t x
  calc
    _ = ∑ j ∈ s, (W j * ((l : ℂ) / denom l (d j)) * g j +
        ∑ i, W j * coef l (d j) i * (g (j + step i) - g j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have e (i) : W j * coef l (d j) i * (g (j + step i) - g j) =
          W j * (coef l (d j) i * d j i) * g j := by
        rw [show g (j + step i) - g j = d j i * g j from tone_diff ..]
        ring
      simp_rw [e]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, divisor_eq hl, mul_one]
    _ = _ := by
      simp only [remainder, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm, Finset.sum_comm (s := s)]
      refine Finset.sum_congr rfl fun i _ => shift s (step i)
        (fun j => W j * coef l (d j) i) g ?_
      intro j hj
      have ne : W j ≠ 0 := by
        intro e
        apply hj
        simp [e]
      exact ⟨(hw _ ne).1, (hw _ ne).2 i⟩

/-! ### Estimates for the residue -/

variable [Request] [Design] [Scene]

section

variable {l : Hy ℝ} (hl : Ev (0 < l))

include hl

omit [Request] [Design] [Scene] in
theorem floor (d : Hy (Fin 3 → ℂ)) : Ev (0 < denom l d ∧ l ≤ denom l d) :=
  hl.mono fun h => ⟨h.trans_le (denom_min ..), denom_min ..⟩

omit [Request] [Design] [Scene] in
theorem divisor (d : Hy (Fin 3 → ℂ)) (i : Hy (Fin 3)) :
    ‖d i‖ ≲ √(denom l d) := by
  have : Ev (‖d i‖ ^ 2 ≤ denom l d) := by
    filter_upwards [hl] with _ hl
    exact le_add_of_nonneg_of_le hl.le
      (Finset.single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  ugrow [this]

omit [Request] [Design] [Scene] in
theorem coef_size (d : Hy (Fin 3 → ℂ)) (i : Hy (Fin 3)) :
    ‖coef l d i‖ ≲ (√(denom l d))⁻¹ := by
  unfold coef
  vgrow [divisor hl d i, floor hl d]

private theorem coef_gap (hsm : l ≲ 1) {d e : Hy (Fin 3 → ℂ)}
    (h : ∀ i : Hy (Fin 3), ‖d i - e i‖ ≲ l) (i : Hy (Fin 3)) :
    ‖coef l d i - coef l e i‖ ≲[faint] l / denom l e := by
  have gap : denom l e - denom l d ≲[faint] l * √(denom l d) := by
    let q : Hy (Fin 3 → ℝ) := fun i => (‖e i‖ - ‖d i‖) * (‖e i‖ + ‖d i‖)
    have hq : Mass Finset.univ q (l * √(denom l d)) := by
      refine (Mass.finite_type _).pay (l * √(denom l d)) ?_ (by ugrow [])
      intro i _
      have : Ev (|‖e i‖ - ‖d i‖| ≤ ‖d i - e i‖) := by
        apply Ev.of_forall
        intro
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le ..
      unfold q
      ugrow [this, h i, hl, hsm, floor hl d, divisor hl d i]
    have : Ev (denom l e - denom l d = ∑ i, q i) := by
      apply Ev.of_forall
      intro
      rw [denom, denom, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold q; ring
    ugrow [hq.sum, this]
  have : Ev ((coef l d i - coef l e i) * (denom l e : ℂ) =
      conj (d i - e i) + coef l d i * ((denom l e - denom l d : ℝ) : ℂ)) := by
    filter_upwards [floor hl d, floor hl e] with _ hd he
    have nd : (denom l d : ℂ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have ne : (denom l e : ℂ) ≠ 0 := by exact_mod_cast he.1.ne'
    rw [sub_mul, map_sub, Complex.ofReal_sub, mul_sub, coef, coef,
      div_mul_cancel₀ _ nd, div_mul_cancel₀ _ ne]
    ring
  vgrow [this, h i, gap, floor hl d, floor hl e, coef_size hl d i]

end

private theorem remainder_cost {l k : Hy ℝ} (hl : Ev (0 < l)) (hsm : l ≲ 1)
    {d : Hy (Λ 3 → Fin 3 → ℂ)} {W : Hy (Λ 3 → ℝ)} (j : Hy (Λ 3))
    (hd : ∀ i r : Hy (Fin 3), ‖d (j - step i) r - d j r‖ ≲ l)
    (hw : ∀ z : Hy (Λ 3), W z ≲ 1)
    (hlip : ∀ i : Hy (Fin 3), W (j - step i) - W j ≲[faint] k⁻¹) :
    ‖remainder l d W j‖ ≲[faint] l / denom l (d j) + (k ^ 2 * l)⁻¹ := by
  let B : Hy ℝ := l / denom l (d j) + (k ^ 2 * l)⁻¹
  have h : Mass Finset.univ
      (fun i => ‖W (j - step i) * coef l (d (j - step i)) i - W j * coef l (d j) i‖) B := by
    refine (Mass.finite_type _).pay B ?_ (by ugrow [])
    intro i _
    let z : Hy (Λ 3) := j - step i
    have c := coef_gap hl hsm (d := d z) (hd i) i
    have : Ev (W z * coef l (d z) i - W j * coef l (d j) i =
        W z * (coef l (d z) i - coef l (d j) i) +
        ((W z - W j : ℝ) : ℂ) * coef l (d j) i) := by
      apply Ev.of_forall
      intro
      rw [Complex.ofReal_sub]
      ring
    unfold B
    vgrow [this, c, coef_size hl (d j) i, floor hl (d j), hl, hlip i, hw z]
  unfold B at h
  unfold remainder
  vgrow [h.norm_sum, hw j, hl, floor hl (d j)]

/-! ### Phase estimates -/

omit [Request] [Design] [Scene] in
theorem step_freq (i : Fin 3) : freq (step i) = Pi.single i (2 * Real.pi) := by
  funext j
  simp only [freq_apply, step, Pi.single_apply]
  split <;> simp

omit [Request] [Design] [Scene] in
theorem step_size (i : Hy (Fin 3)) : ‖freq (step i)‖ ≲ 1 := by
  have : Ev (‖freq (step i)‖ = ‖(2 * Real.pi : ℝ)‖) := by
    apply Ev.of_forall; intro
    rw [step_freq, Pi.norm_single]
  ugrow [this]

/-- Tangent-plane prediction for forward phase difference. -/
def predictor (w : Wave) (t : ℝ) (x : V 3) (j : Λ 3) (i : Fin 3) :=
  freq (step i) ⬝ᵥ x - t * (w.speed j i * (2 * Real.pi))

/-- Floor. -/
def fleck (p t : ℝ) : ℝ := |t| / p

/-- Regularized squared divisor. -/
def F (p : ℝ) (w : Wave) (t : ℝ) (x : V 3) (j : Λ 3) :=
  denom (fleck p t) (D w t x j)

variable {p k : Hy ℝ} {w : Hy Wave} {s : Hy (Finset (Λ 3))} {W : Hy (Λ 3 → ℝ)}
  {j y : Hy (Λ 3)} (hw : Taper p k w s W)

include hw

theorem predict (hj : Ev (j ∈ s)) (hy : ‖freq y - freq j‖ ≲ 1)
    (t : Hy ℝ) (x : Hy (V 3)) (i : Hy (Fin 3)) :
    tilt w t x y i - predictor w t x j i ≲ fleck p t := by
  have sec (q : Hy (Λ 3)) (hq : ‖freq q - freq j‖ ≲ 1) :
      w.freqTime q - w.freqTime j + w.speed j ⬝ᵥ (freq q - freq j) ≲ p⁻¹ := by
    have : Ev (w.xi q - w.xi j = freq q - freq j ∧
        cone w.sign (w.xi q) - cone w.sign (w.xi j) +
          velocity w.sign (w.xi j) ⬝ᵥ (w.xi q - w.xi j) =
        cone w.sign (w.xi q) - cone w.sign (w.xi j) +
          velocity w.sign (w.xi j) ⬝ᵥ (freq q - freq j)) := by
      apply Ev.of_forall; intro; simp [Wave.xi]
    unfold Wave.freqTime Wave.speed
    vgrow [this.left, this.right, secant w.sign (w.xi j) (w.xi q), hw.annulus hj, hw.big, hq]
  have hy' : ‖freq (y + step i) - freq j‖ ≲ 1 := by
    have : Ev (freq (y + step i) - freq j = (freq y - freq j) + freq (step i)) := by
      apply Ev.of_forall; intro; rw [freq_add]; abel
    vgrow [this, hy, step_size i]
  have : Ev (tilt w t x y i - predictor w t x j i =
      t * ((w.freqTime (y + step i) - w.freqTime j +
        w.speed j ⬝ᵥ (freq (y + step i) - freq j)) -
        (w.freqTime y - w.freqTime j + w.speed j ⬝ᵥ (freq y - freq j)))) := by
    apply Ev.of_forall
    intro
    rw [freq_add, dotProduct_sub, dotProduct_add, dotProduct_sub, step_freq, dotProduct_single,
      tilt, predictor]
    ring
  unfold fleck
  ugrow [this, sec _ hy, sec _ hy']

theorem D_gap (hj : Ev (j ∈ s)) (t : Hy ℝ) (x : Hy (V 3)) (i r : Hy (Fin 3)) :
    ‖D w t x (j - step i) r - D w t x j r‖ ≲ fleck p t := by
  have h : ‖freq (j - step i) - freq j‖ ≲ 1 := by
    have : Ev (freq (j - step i) - freq j = -freq (step i)) := by
      apply Ev.of_forall; intro; rw [freq_sub]; abel
    vgrow [this, step_size i]
  let a : Hy ℝ := tilt w t x (j - step i) r
  let b : Hy ℝ := tilt w t x j r
  let c : Hy ℝ := predictor w t x j r
  have hb : ‖freq j - freq j‖ ≲ 1 := by simpa using (show (0:Hy ℝ) ≲ 1 from by ugrow [])
  have e₁ : Ev (a - b = (a - c) - (b - c)) := .of_forall (sub_sub_sub_cancel_right ..).symm
  have e₂ : Ev (‖D w t x (j-step i) r - D w t x j r‖ = ‖cis a - cis b‖) := by
    apply Ev.of_forall; intro; rw [D, D, sub_sub_sub_cancel_right]
  ugrow [e₁, e₂, chord_hi a b, predict hw hj h t x r, predict hw hj hb t x r]

variable {t : Hy ℝ} (ht : Ev (t ≠ 0 ∧ |t| ≤ 2))

include ht

theorem fleck_size : Ev (0 < fleck p t) ∧ (fleck p t ≲ 1) := by
  unfold fleck
  ugrow [ht, hw.big]

theorem F_pos (x : Hy (V 3)) (j : Hy (Λ 3)) :
    Ev (0 < F p w t x j ∧ fleck p t ≤ F p w t x j) :=
  floor (fleck_size hw ht).1 _

theorem near_one (hj : Ev (j ∈ s)) (x : Hy (V 3)) (i : Hy (Fin 3)) :
    ‖cis (predictor w t x j i) - 1‖ ≲ √(F p w t x j) := by
  have hp := predict hw hj (y := j) (by
    simpa using (show (0:Hy ℝ) ≲ 1 from by ugrow [])) t x i
  have big : ‖D w t x j i‖ ≲ √(F p w t x j) :=
    divisor (fleck_size hw ht).1 _ i
  have : Ev (cis (predictor w t x j i) - 1 = D w t x j i -
      (cis (tilt w t x j i) - cis (predictor w t x j i))) := by
    apply Ev.of_forall; intro; unfold D; abel
  vgrow [this, chord_hi (tilt w t x j i) (predictor w t x j i), hp,
    big, F_pos hw ht x j, fleck_size hw ht]

theorem angular (hj : Ev (j ∈ s)) (hy : Ev (y ∈ s)) (x : Hy (V 3))
    (h : Ev (∀ i, |w.speed j i - w.speed y i| ≤ 1 / 4)) :
    t * ‖w.speed j - w.speed y‖ ≲ √(F p w t x j) + √(F p w t x y) := by
  let i : Hy (Fin 3) := axis (w.speed j - w.speed y)
  let a : Hy ℝ := predictor w t x j i
  let b : Hy ℝ := predictor w t x y i
  have e : Ev (|a - b| = |t| * ‖w.speed j - w.speed y‖ * (2 * Real.pi) ∧
      |a-b| ≤ Real.pi) := by
    filter_upwards [ht,h] with _ ht h
    have ea : |a - b| = |t| * |w.speed j i - w.speed y i| * (2 * Real.pi) := by
      rw [show a - b = - (t * (w.speed j i - w.speed y i) * (2 * Real.pi)) from by
        unfold a b predictor; ring]
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [ea]
    constructor
    · rw [show |w.speed j i - w.speed y i| = _ from axis_eq (w.speed j - w.speed y)]
    · calc
        _ ≤ 2 * (1/4) * (2*Real.pi) := by
          gcongr
          · exact ht.2
          · exact h i
        _ = _ := by ring
  have : Ev (cis a - cis b = (cis a - 1) - (cis b - 1)) :=
    .of_forall (sub_sub_sub_cancel_right ..).symm
  vgrow [e, Real.pi_pos, this, chord e.right, near_one hw ht hj x i, near_one hw ht hy x i]

/-! ### Summing the residue

Split the spatial frequencies by an axial coordinate and velocity boxes.
On each transverse plane the inverse regularized divisor F⁻¹
is summable with cost λ⁻² (lattice harmonic sums costing faint).
-/

private def bit (x : ℝ) : Bool × Bool :=
  (decide (0 ≤ x), decide (|x| ≤ 1 / 4))

omit hw ht [Request] [Design] [Scene] in
private theorem bit_gap {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (he : bit x = bit y) : |x - y| ≤ 1 / 4 := by
  simp [-one_div, bit] at he
  have h : |x - y| = abs (|x| - |y|) := by
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h, abs_of_nonneg (he.1.mp h)]
    · rw [abs_of_neg (not_le.mp h), abs_of_neg (not_le.mp (mt he.1.mpr h)),
        neg_sub_neg, abs_sub_comm]
  rw [h, abs_le]
  by_cases hx' : |x| ≤ 1 / 4
  · constructor <;> linarith only [hx', he.2.mp hx', abs_nonneg x, abs_nonneg y]
  · constructor <;> linarith only [hx, hy, not_le.mp hx', not_le.mp (mt he.2.mpr hx')]

private def shade (w : Wave) (j : Λ 3) : Fin 3 × (Fin 3 → Bool × Bool) :=
  (axis (w.xi j), fun i => bit (w.speed j i))

omit hw ht [Request] [Design] [Scene] in
private theorem shade_gap {w : Wave} {j y : Λ 3} (h : shade w j = shade w y) (i : Fin 3) :
    |w.speed j i - w.speed y i| ≤ 1 / 4 := by
  have h' (j) : |w.speed j i| ≤ 1 / 2 :=
    (coord_le_rad ..).trans (velocity_rad_le ..)
  exact bit_gap (h' j) (h' y) (congrFun (congrArg Prod.snd h) i)

theorem residue_sum (x : Hy (V 3)) :
    Mass s (fun j => fleck p t / F p w t x j) (k * (fleck p t)⁻¹) := by
  apply Mass.cases_finite (shade w)
  intro c _
  apply (hw.cube.subset ?_).plane c.1
  · intro j y hj hy he hf
    obtain ⟨hj, ej⟩ := estrand hj
    obtain ⟨hy, ey⟩ := estrand hy
    have v := angular hw ht hj hy x (by
      filter_upwards [ej, ey] with _ ej ey
      exact shade_gap (ej.trans ey.symm))
    let i : Hy (Fin 3) := c.1
    have hi : Ev (|w.xi j i| = ‖w.xi j‖ ∧ w.xi j i = w.xi y i) := by
      filter_upwards [ej, he] with _ ej he
      constructor
      · unfold i; rw [← ej]; exact axis_eq _
      · change j i = y i at he
        simp only [Wave.xi, Pi.add_apply, freq_apply, he]
    have inv : ‖w.xi j - w.xi y‖ ≲ ‖w.speed j - w.speed y‖ * ‖w.xi y‖ :=
      inverse_cost w.sign _ _ i (by ugrow [hw.annulus hj, hw.big]) hi
    have e₁ : Ev (fleck p t = |t| / p) := .of_forall rfl
    have e₂ : Ev (‖w.xi j - w.xi y‖ = ‖freq j - freq y‖) := by
      apply Ev.of_forall; intro; simp [Wave.xi]
    have : fleck p t * ‖freq j - freq y‖ ≲ √(F p w t x j) + √(F p w t x y) := by
      ugrow [v, inv, e₁, e₂, hw.annulus hy, hw.big]
    ugrow [this, F_pos hw ht x j, F_pos hw ht x y, fleck_size hw ht, hf]
  · apply Ev.of_forall; intro; exact strand_subset ..

/-- Discrete dispersive estimate. -/
theorem kernel_decay (x : Hy (V 3)) :
    ‖w.kernel s W t x‖ ≲[faint] k * p / |t| := by
  have hc : Mass s (fun _ => (k ^ 2 * fleck p t)⁻¹) (k * (fleck p t)⁻¹) :=
    hw.cube.count.pay ((k ^ 2 * fleck p t)⁻¹) (by intros; ugrow []) (by ugrow [])
  let r : Hy (Λ 3 → ℂ) := remainder (fleck p t) (D w t x) W
  have hr : Mass s (fun j => ‖r j * w.tone t x j‖) (k * (fleck p t)⁻¹) := by
    refine ((residue_sum hw ht x).plus hc).dom ?_
    intro j hj
    have m : ‖r j‖ ≲[faint] fleck p t / F p w t x j + (k ^ 2 * fleck p t)⁻¹ :=
      remainder_cost (fleck_size hw ht).1 (fleck_size hw ht).2 j (D_gap hw hj t x)
        (fun z => by ugrow [hw.range.all z]) (hw.lip j)
    have : Ev (‖w.tone t x j‖ = 1) := .of_forall (Wave.norm_tone ..)
    vgrow [this, m]
  have : Ev (w.kernel s W t x = ∑ j ∈ s, r j * w.tone t x j) := by
    filter_upwards [hw.support, (fleck_size hw ht).1] with _ h hp
    exact ibp _ _ _ h hp
  have e : Ev (fleck p t = |t| / p) := .of_forall rfl
  vgrow [this, hr.norm_sum, e]

omit ht in
theorem kernel_trivial (t : Hy ℝ) (x : Hy (V 3)) :
    ‖w.kernel s W t x‖ ≲[faint] k ^ 3 := by
  unfold Wave.kernel
  apply Mass.norm_sum
  apply hw.cube.count.dom
  intro j _
  have : Ev (‖w.tone t x j‖ = 1) := .of_forall (Wave.norm_tone ..)
  vgrow [this, hw.range.all j]

end Kernel

namespace Tents

private def hood (u : Finset (Λ 3)) (r : ℝ) : Finset (Λ 3) :=
  u.biUnion fun y => (freqBall 3 (2*r)).image (· + y)

private theorem mem_hood {u : Finset (Λ 3)} {r : ℝ} {j : Λ 3} :
    j ∈ hood u r ↔ ∃ y ∈ u, ‖freq j - freq y‖ ≤ 2*r := by
  rw [hood, Finset.mem_biUnion]
  constructor
  · rintro ⟨y, hy, hj⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨y, hy, by rw [freq_add, add_sub_cancel_right]; exact mem_freqBall.mp hz⟩
  · rintro ⟨y, hy, hj⟩
    rw [← freq_sub] at hj
    exact ⟨y, hy, Finset.mem_image.mpr ⟨j-y, mem_freqBall.mpr hj, sub_add_cancel ..⟩⟩

private def tent (u : Finset (Λ 3)) (r : ℝ) (j : Λ 3) :=
  max 0 (1 - Metric.infDist (freq j) (freq '' (u : Set (Λ 3))) / r)

private theorem tent_lip {r : ℝ} (hr : 0 < r) (u : Finset (Λ 3)) (j y : Λ 3) :
    |tent u r j - tent u r y| ≤ ‖freq j - freq y‖ / r := by
  unfold tent
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
  gcongr
  simpa [Real.dist_eq, dist_eq_norm] using
    (Metric.lipschitz_infDist_pt (freq '' (u : Set (Λ 3)))).dist_le_mul (freq j) (freq y)

private theorem tent_support {r : ℝ} (hr : 0 < r) (hr' : 2 * Real.pi ≤ r)
    {u : Finset (Λ 3)} (hu : u.Nonempty) {j : Λ 3} (h : tent u r j ≠ 0) :
    j ∈ hood u r ∧ ∀ i, j + step i ∈ hood u r := by
  have h' : Metric.infDist (freq j) (freq '' (u : Set (Λ 3))) < r := by
    by_contra! e
    exact h (max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr e)))
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := (Metric.infDist_lt_iff (hu.to_set.image freq)).mp h'
  rw [dist_eq_norm] at he
  refine ⟨mem_hood.mpr ⟨y, hy, by linarith⟩, fun i => mem_hood.mpr ⟨y, hy, ?_⟩⟩
  rw [freq_add, add_sub_right_comm]
  refine (norm_add_le ..).trans ?_
  rw [Kernel.step_freq, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

variable [Request] [Design] [Scene]

/-- Extend an annular cube by a tent, retaining an annular cube. -/
theorem extend {p k : Hy ℝ} {u : Hy (Finset (Λ 3))} (hu : Cube u k)
    (hp : Ev (0 < p ∧ 0 < k)) (hk : 1 ≺[faint] k) (hb : k ≲[faint] p)
    (hn : Ev u.Nonempty) (w : Hy Wave)
    (ann : ∀ j : Hy (Λ 3), Ev (j ∈ u) → ‖w.xi j‖ ≐ p) :
    ∃ (s : Hy (Finset (Λ 3))) (W : Hy (Λ 3 → ℝ)),
      Taper p k w s W ∧ Ev (∀ j ∈ u, j ∈ s ∧ W j = 1) := by
  -- Use a radius strictly smaller than p, but as large as k up to budget.
  let r : Hy ℝ := k / (1 + k/p) / Real.log m⁻¹
  have hslow : Ev (0 < Real.log m⁻¹) ∧ (1 ≺ Real.log m⁻¹) ∧
      (Real.log m⁻¹ ≲[faint] 1) :=
    ⟨BudgetPrice.huge.log.pos, by ugrow [BudgetPrice.huge.log.one_strict],
      BudgetPrice.huge.log_subpow⟩
  have hr : Ev (0 < r ∧ 2 * Real.pi ≤ r) ∧ (r ≺ p) ∧ (r ≐[faint] k) := by
    unfold r
    ugrow [hk, hb, hp, hslow]
  have pick (j : Hy (Λ 3)) (hj : Ev (j ∈ hood u r)) :
      ∃ y : Hy (Λ 3), Ev (y ∈ u) ∧ Ev (‖freq j - freq y‖ ≤ 2*r) := by
    obtain ⟨y, hy⟩ := ev_exists.mp (hj.mono mem_hood.mp)
    exact ⟨y, hy.left, hy.right⟩
  refine ⟨hood u r, tent u r, ⟨⟨hu.toSpanOK, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j j' hj hj'
    obtain ⟨y, hy, h⟩ := pick j hj
    obtain ⟨y', hy', h'⟩ := pick j' hj'
    have : Ev (freq j - freq j' = (freq j - freq y) - (freq j' - freq y') +
        (freq y - freq y')) := by apply Ev.of_forall; intro; abel
    vgrow [this, h, h', hr, hu.diam y y' hy hy']
  · ugrow [hp, hb, hk]
  · intro j hj
    obtain ⟨y, hy, h⟩ := pick j hj
    have : Ev (w.xi j = (freq j - freq y) + w.xi y) := by
      apply Ev.of_forall; intro; unfold Wave.xi; abel
    vgrow! [this, h, hr, ann y hy]
  · filter_upwards [hr.1] with _ hr j
    exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg
      Metric.infDist_nonneg hr.1.le))⟩
  · intro j i
    have : Ev (|tent u r (j - step i) - tent u r j| ≤ ‖freq (step i)‖ / r) := by
      filter_upwards [hr.1] with _ hr
      apply (tent_lip hr.1 u (j-step i) j).trans
      rw [freq_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
    ugrow [this, Kernel.step_size i, hr]
  · filter_upwards [hr.1, hn] with _ hr hn j hj
    exact tent_support hr.1 hr.2 hn hj
  · filter_upwards [hr.1] with _ hr j hj
    refine ⟨mem_hood.mpr ⟨j, hj, by rw [sub_self, norm_zero]; linarith [hr.1]⟩, ?_⟩
    rw [tent, Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hj)]
    simp

end Tents

/-! ## Application to a packet

This is the discrete TT* argument for the localized endpoint
(space supremum in L² of time). We prove it for sampling, at
one time and spatial point per time bin. -/

namespace Wave

/-- Temporal offset. -/
def gap (w : Wave) (a : Note) := freq a.1 0 - w.freqTime (zone a)

/-- Integer indexing unit-width slabs of modulation. -/
def slab (w : Wave) (a : Note) := ⌊w.gap a⌋

/-- Residual phase frequency (bounded). -/
def delta (w : Wave) (a : Note) := w.gap a - w.slab a

theorem delta_bound (w : Wave) (a : Note) : 0 ≤ w.delta a ∧ w.delta a ≤ 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _), by
    unfold delta slab; linarith [Int.lt_floor_add_one (w.gap a)]⟩

theorem joint (w : Wave) {a b : Note} (hz : zone a = zone b)
    (hs : w.slab a = w.slab b) : a.1 = b.1 := by
  have e : 2 * Real.pi * ((a.1 0 : ℝ) - b.1 0) = w.delta a - w.delta b := by
    rw [delta, delta, gap, gap, hs, hz, freq_apply, freq_apply]
    ring
  have : |(a.1 0 : ℝ) - b.1 0| < 1 := by
    have : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    rw [← mul_lt_mul_iff_right₀ (zero_lt_one.trans this), mul_one,
      ← abs_of_pos (zero_lt_one.trans this), ← abs_mul, e]
    rw [abs_of_pos (zero_lt_one.trans this)]
    rw [abs_lt]
    constructor <;> linarith [w.delta_bound a, w.delta_bound b]
  have : |a.1 0 - b.1 0| < 1 := by exact_mod_cast this
  funext i
  rw [abs_lt] at this
  exact Fin.cases (by omega : a.1 0 = b.1 0) (fun j => congrFun hz j) i

theorem modulate (w : Wave) (t : ℝ) (x : V 3) (a : Note) :
    osc a.1 (vecT t x) =
      cis (t * w.slab a) * w.tone t x (zone a) * cis (t * w.delta a) := by
  rw [osc_vecT, osc, tone, ← cis_add, ← cis_add, ← cis_add, delta, gap, zone]
  congr 1
  ring

end Wave

/-- Wave used to pay for an elliptic piece as well.
The carrier just ensures spatial frequency comparable to p. -/
private def model (p : ℝ) : Option Sense → Wave
  | some σ => ⟨σ, 0⟩
  | none => ⟨.pos, Pi.single 0 (512 * p)⟩

private theorem rad_le_two (x : V 3) : rad x ≤ 2 * ‖x‖ := by
  refine (rad_le _).trans ?_
  gcongr
  rw [Real.sqrt_le_iff]
  norm_num

private theorem model_loc {p : ℝ} {a : Note} (ha : a ∈ notes p) :
    let w := model p (waveSign a.2)
    p / 2 ≤ ‖w.xi (zone a)‖ ∧ ‖w.xi (zone a)‖ ≤ 768 * p := by
  have hb : ‖freq (zone a)‖ ≤ 256 * p := by
    rw [zone, ← freq_space]
    exact (space_norm_le _).trans ((norm_le_rad _).trans
      (modes_rad_bound (mem_notes.mp ha).1))
  have hp : 0 ≤ p := by linarith [norm_nonneg (freq (zone a))]
  cases e : waveSign a.2 with
  | none =>
    change p / 2 ≤ ‖freq (zone a) + Pi.single 0 (512 * p)‖ ∧ _
    have hl : ‖(Pi.single 0 (512 * p) : V 3)‖ = 512 * p := by
      rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    constructor
    · have h := norm_sub_le (freq (zone a) + Pi.single 0 (512 * p)) (freq (zone a))
      rw [add_sub_cancel_left, hl] at h
      linarith
    · exact (norm_add_le (freq (zone a)) (Pi.single 0 (512 * p))).trans (by linarith)
  | some σ =>
    simp only [Wave.xi, model, add_zero]
    have h : p ≤ rad (freq (zone a)) := by
      rw [zone, ← freq_space]; exact (mem_notes.mp ha).2 (by simp [e])
    have hl := rad_le_two (freq (zone a))
    constructor <;> linarith

private theorem model_gap (A : Ledger) {a : Note} (ha : a ∈ A.page) {R : ℝ} (hR : 0 < R) :
    |(model A.p (waveSign a.2)).gap a| ≤ 2048 * A.d R a := by
  cases e : waveSign a.2 with
  | some σ =>
    have he : (model A.p (some σ)).gap a = defect σ (freq a.1) := by
      simp only [Wave.gap, Wave.freqTime, model, cone, Wave.xi, add_zero, defect, zone, freq_space]
      ring
    rw [he]
    simp only [Ledger.d, massWeight, e]
    linarith [inv_pos.mpr hR, abs_nonneg (defect σ (freq a.1))]
  | none =>
    have hz : ‖(model A.p none).xi (zone a)‖ ≤ 768 * A.p := by
      rw [← e]
      exact (model_loc ha).2
    have ht : |freq a.1 0| ≤ 256 * A.p :=
      (coord_le_rad ..).trans (modes_rad_bound (mem_notes.mp ha).1)
    let w := model A.p none
    have h : |w.freqTime (zone a)| ≤ 768 * A.p := by
      rw [Wave.freqTime, cone, abs_mul, abs_neg, abs_div, Sense.abs_val,
        abs_of_nonneg (rad_nonneg _)]
      norm_num
      have := rad_le_two (w.xi (zone a))
      unfold w at *
      linarith
    simp only [Ledger.d, e]
    exact (abs_sub ..).trans (by unfold w at *; linarith [abs_nonneg (freq a.1 0)])

section

variable [Request] [Design] [Scene]
  {C : Hy Cell} {k : Hy ℝ} {A : Hy Ledger} {u : Hy (Finset Note)}

private theorem packet_taper (hu : Packet C k A u) {a : Hy Note} (ha : Ev (a ∈ u)) :
    ∃ (w : Hy Wave) (s : Hy (Finset (Λ 3))) (W : Hy (Λ 3 → ℝ)),
      Taper A.p k w s W ∧
      Ev (∀ b ∈ u, zone b ∈ s ∧ W (zone b) = 1) ∧
      ∀ b : Hy Note, Ev (b ∈ u) → ↑(w.slab b) ≲ A.d C.R b := by
  let w : Hy Wave := model A.p (waveSign a.2)
  have hw (b : Hy Note) (hb : Ev (b ∈ u)) : Ev (w = model A.p (waveSign b.2)) := by
    filter_upwards [ha, hb, hu.pure] with _ ha hb pure
    rw [← pure _ ha _ hb]
  have ann (j : Hy (Λ 3)) (hj : Ev (j ∈ image u zone)) : ‖w.xi j‖ ≐ A.p := by
    obtain ⟨b, hb, he⟩ := eimage hj
    have : Ev (A.p / 2 ≤ ‖w.xi j‖ ∧ ‖w.xi j‖ ≤ 768 * A.p) := by
      filter_upwards [he, hw b hb, hu.mem hb] with _ he hw hm
      rw [← he, hw]
      exact model_loc hm
    ugrow [this]
  have hp : Ev (0 < A.p ∧ 0 < k) := by ugrow [hu.high.fast, hu.width.fast]
  have hk : 1 ≺[faint] k := by ugrow [hu.base.radius, hu.width.fast]
  obtain ⟨s, W, hs, he⟩ := Tents.extend hu.cube hp hk hu.below
    (ha.mono fun ha => ⟨zone a, to_image _ ha⟩) w ann
  refine ⟨w, s, W, hs, he.mono (fun h b hb => h _ (to_image _ hb)), ?_⟩
  intro b hb
  have : Ev (|w.gap b| ≤ 2048 * A.d C.R b ∧
      0 ≤ w.gap b - w.slab b ∧ w.gap b - w.slab b ≤ 1) := by
    filter_upwards [hw b hb, hu.mem hb, hu.base.radius] with _ hw hm hR
    rw [hw]
    exact ⟨model_gap A hm hR.1, Wave.delta_bound ..⟩
  ugrow [this, hu.d_min b]

end

/-- A sample in each of N time bins. -/
structure Shots where
  N : ℕ
  t : ℕ → ℝ
  x : ℕ → V 3

def binCenter (N i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / N - 1

def Shots.ids (S : Shots) := Finset.range S.N

def Shots.X (S : Shots) (i : ℕ) := vecT (S.t i) (S.x i)

/-- Sampling parameters for our estimates. -/
structure Uniform [Request] [Design] [Scene] (C : Hy Cell) (S : Hy Shots) : Prop where
  pos : Ev (0 < (S.N : ℝ))
  fine : C.P ≲[faint] S.N
  size : ↑S.N ≲[coarse] 1
  spacing : Ev (∀ i ∈ S.ids,
    |S.t i| ≤ 1 ∧ |S.t i - binCenter S.N i| ≤ (S.N : ℝ)⁻¹)

namespace Uniform

variable [Request] [Design] [Scene]
  {C : Hy Cell} {S : Hy Shots} (hS : Uniform C S)
  {i j : Hy ℕ}

include hS

theorem times (hi : Ev (i ∈ S.ids)) (hj : Ev (j ∈ S.ids)) :
    Ev (|S.t i - S.t j| ≤ 2) ∧
    (1 + |(i : ℝ) - j| ≐ 1 + |S.t i - S.t j| * S.N) := by
  have h₁ := hi.mp (hS.spacing.all i)
  have h₂ := hj.mp (hS.spacing.all j)
  constructor
  · filter_upwards [h₁, h₂] with _ h₁ h₂
    exact (abs_sub ..).trans (by linarith [h₁.1, h₂.1])
  · have : Ev ((S.t i - S.t j) * S.N =
        ((S.t i - binCenter S.N i) - (S.t j - binCenter S.N j)) * S.N +
        2 * ((i : ℝ) - j)) := by
      filter_upwards [hS.pos] with _ hp
      unfold binCenter
      field_simp
      ring
    ugrow [this, hS.pos, h₁, h₂]

theorem index_size (hi : Ev (i ∈ S.ids)) : ↑i ≲[coarse] 1 := by
  have : Ev (0 ≤ (i : ℝ) ∧ (i : ℝ) ≤ S.N) := by
    filter_upwards [hi] with _ hi
    exact ⟨by positivity, by exact_mod_cast (Finset.mem_range.mp hi).le⟩
  ugrow [this, hS.size]

end Uniform

namespace Dual

/-- Sum over samples, dual to evaluating a free wave there. -/
def free (S : Shots) (w : Wave) (c : ℕ → ℂ) (j : Λ 3) :=
  ∑ i ∈ S.ids, c i * w.tone (S.t i) (S.x i) j

def booth (S : Shots) (w : Wave) (s : Finset (Λ 3)) (W : Λ 3 → ℝ) (i j : ℕ) :=
  w.kernel s W (S.t i - S.t j) (S.x i - S.x j)

theorem tt (S : Shots) (w : Wave) (s : Finset (Λ 3)) (W : Λ 3 → ℝ) (c : ℕ → ℂ) :
    ((∑ j ∈ s, W j * ‖free S w c j‖ ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ S.ids ×ˢ S.ids, c z.1 * conj (c z.2) * booth S w s W z.1 z.2 := by
  unfold booth Wave.kernel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.mul_conj', Finset.sum_product, free, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Wave.tone_sub, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

variable [Request] [Design] [Scene]
  {C : Hy Cell} {k : Hy ℝ} {A : Hy Ledger} {u : Hy (Finset Note)}
  {S : Hy Shots} {c : Hy (ℕ → ℂ)} {B : Hy ℝ}

/- Sharply estimate the TT* sum on each sample-index difference;
because of kernel decay these estimates sum acceptably. -/

theorem free_energy (hu : Packet C k A u) (hS : Uniform C S)
    {w : Hy Wave} {s : Hy (Finset (Λ 3))} {W : Hy (Λ 3 → ℝ)}
    (hw : Taper A.p k w s W) (hc : Energy S.ids (fun i => ‖c i‖) B) :
    Energy s (fun j => √(W j) * ‖free S w c j‖) (B * √(S.N * (k * A.p))) := by
  let d : ℕ × ℕ → ℤ := fun z => (z.1 : ℤ) - z.2
  let pairs : Hy (Finset (ℕ × ℕ)) := S.ids ×ˢ S.ids
  let R : Hy ℝ := S.N * (k * A.p)
  have poly (n : Hy ℤ) (hn : Ev (n ∈ image pairs d)) : ↑n ≲[coarse] 1 := by
    obtain ⟨z, hz, en⟩ := eimage hn
    have h : Ev (z.1 ∈ S.ids ∧ z.2 ∈ S.ids) := hz.mono Finset.mem_product.mp
    have : Ev ((n : ℝ) = (z.1 : ℝ) - z.2) := by
      filter_upwards [en] with _ en
      rw [← en]
      unfold d
      push_cast; rfl
    ugrow [this, hS.index_size h.left, hS.index_size h.right]
  have m := Mass.shift (s := image pairs d)
    (fun i j hi hj => by ugrow [poly i hi, poly j hj]) 0
  have decay (n : Hy ℤ) (z : Hy (ℕ × ℕ)) (hz : Ev (z ∈ strand pairs d n)) :
      ‖booth S w s W z.1 z.2‖ ≲[faint] (1 + |(n : ℝ) - 0|)⁻¹ * R := by
    obtain ⟨hz, en⟩ := estrand hz
    have h : Ev (z.1 ∈ S.ids ∧ z.2 ∈ S.ids) := hz.mono Finset.mem_product.mp
    have e : Ev ((n : ℝ) - 0 = (z.1 : ℝ) - z.2) := by
      filter_upwards [en] with _ en
      rw [← en, sub_zero]
      unfold d; push_cast; rfl
    have time := hS.times h.left h.right
    unfold booth R
    by_cases close : |(n : ℝ) - 0| ≲ 1
    · ugrow [Kernel.kernel_trivial hw (S.t z.1 - S.t z.2) (S.x z.1 - S.x z.2),
        hu.width.fast, hu.below, hS.fine, close]
    · have ne : Ev (S.t z.1 - S.t z.2 ≠ 0) := by ugrow [e, close, time]
      ugrow [Kernel.kernel_decay hw (ne.and time.1) (S.x z.1 - S.x z.2), time, e, close, hS.pos]
  have totalBound : Mass pairs
      (fun z => ‖c z.1 * conj (c z.2) * booth S w s W z.1 z.2‖) (B ^ 2 * R) := by
    refine ((m.scale (B ^ 2 * R)).project_image ?_).weaken (by ugrow [])
    intro n _
    have hpair : Ev (∀ z ∈ strand pairs d n, z.1 ∈ S.ids ∧ z.2 ∈ S.ids ∧
        (z.1 : ℤ) - z.2 = n) := by
      apply Ev.of_forall
      intro _ z hz
      obtain ⟨hz, e⟩ := mem_strand.mp hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
      exact ⟨h₁,h₂,e⟩
    have c₁ := hc.pull Prod.fst (hpair.mono fun h z hz => (h z hz).1) (by
      filter_upwards [hpair] with _ h x hx y hy e
      exact Prod.ext e (by have := (h _ hx).2.2; have := (h _ hy).2.2; omega))
    have c₂ := hc.pull Prod.snd (hpair.mono fun h z hz => (h z hz).2.1) (by
      filter_upwards [hpair] with _ h x hx y hy e
      exact Prod.ext (by have := (h _ hx).2.2; have := (h _ hy).2.2; omega) e)
    refine (c₁.test c₂).pay ((1 + |(n : ℝ) - 0|)⁻¹ * R) ?_ (by ugrow [])
    intro z hz
    vgrow [decay n z hz]
  have : Ev (((rss s (fun j => √(W j) * ‖free S w c j‖) ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ pairs, c z.1 * conj (c z.2) * booth S w s W z.1 z.2) := by
    filter_upwards [hw.range] with _ hr
    rw [rss_sq, ← tt]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hr j).1]
  unfold R at totalBound
  unfold Energy
  vgrow [this, totalBound.norm_sum, hS.pos, hu.high.fast, hu.width.fast]

/-- Actual sampled dual. -/
def listenShot (S : Shots) (c : ℕ → ℂ) (a : Note) :=
  ∑ i ∈ S.ids, c i * osc a.1 (S.X i)

/- Within a slab, reduce this to the free dual by Duhamel
(telescoping the modulation phase along the samples). -/

def modulated (S : Shots) (c : ℕ → ℂ) (n : ℤ) (i : ℕ) :=
  c i * cis (S.t i * n)

def tail (S : Shots) (c : ℕ → ℂ) (n : ℤ) (j i : ℕ) :=
  if j ≤ i then modulated S c n i else 0

def changeTone (S : Shots) (w : Wave) (j : ℕ) (a : Note) :=
  cis (S.t j * w.delta a) - cis (S.t (j-1) * w.delta a)

omit [Request] [Design] [Scene] in
theorem telescoping (S : Shots) (w : Wave) (c : ℕ → ℂ) {a : Note} {n : ℤ} (h : w.slab a = n) :
    listenShot S c a =
      free S w (modulated S c n) (zone a) * cis (S.t 0 * w.delta a) +
      ∑ j ∈ S.ids, free S w (tail S c n j) (zone a) * changeTone S w j a := by
  simp only [listenShot, free, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [tail, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : S.ids.filter (· ≤ i) = Finset.range (i+1) := by
    unfold Shots.ids at *
    ext j
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  rw [this, ← Finset.mul_sum, ← mul_add]
  have e : cis (S.t 0 * w.delta a) + ∑ j ∈ Finset.range (i+1), changeTone S w j a =
      cis (S.t i * w.delta a) := by
    clear hi this
    induction i with
    | zero => simp [changeTone]
    | succ i ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, changeTone, Nat.add_sub_cancel]
      abel
  rw [e, Shots.X, Wave.modulate, h, modulated]
  ring

theorem change_cost (hS : Uniform C S) (w : Hy Wave) {j : Hy ℕ} (hj : Ev (j ∈ S.ids))
    (a : Hy Note) :
    ‖changeTone S w j a‖ ≲ (S.N : ℝ)⁻¹ := by
  have hj' : Ev (j-1 ∈ S.ids ∧ 0 ≤ (j : ℝ) - ((j-1 : ℕ) : ℝ) ∧
      (j : ℝ) - ((j-1 : ℕ) : ℝ) ≤ 1) := by
    filter_upwards [hj] with _ hj
    rw [Shots.ids, Finset.mem_range] at *
    generalize j = i at *
    cases i <;> simp <;> omega
  have : Ev (‖changeTone S w j a‖ ≤ |(S.t j - S.t (j-1)) * w.delta a| ∧
      0 ≤ w.delta a ∧ w.delta a ≤ 1) := by
    apply Ev.of_forall; intro; rw [sub_mul]
    exact ⟨norm_cis_sub_le .., Wave.delta_bound ..⟩
  ugrow [this, hS.times hj hj'.left, hj'.right, hS.pos]

omit [Request] [Design] [Scene] in
private theorem minkowski {I J : Type} (s : Finset I) (t : Finset J) (f : I → J → ℂ) :
    rss s (fun i => ‖∑ j ∈ t, f i j‖) ≤ ∑ j ∈ t, rss s (fun i => ‖f i j‖) := by
  classical
  induction t using Finset.induction with
  | empty => simp [rss]
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply le_trans _ (rss_add_le ..)
    refine rss_mono (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [Finset.sum_insert hj]
    exact norm_add_le ..

private theorem sum_energy {I J : Type} {s : Hy (Finset I)} {t : Hy (Finset J)}
    {f : Hy (I → J → ℂ)} {g : Hy (J → ℝ)}
    (hg : Mass t g B) (h : ∀ j : Hy J, Ev (j ∈ t) → Energy s (fun i => ‖f i j‖) (g j)) :
    Energy s (fun i => ‖∑ j ∈ t, f i j‖) B := by
  have : Ev (0 ≤ rss s (fun i => ‖∑ j ∈ t, f i j‖) ∧
      rss s (fun i => ‖∑ j ∈ t, f i j‖) ≤ ∑ j ∈ t, rss s (fun i => ‖f i j‖)) :=
    .of_forall ⟨rss_nonneg .., minkowski ..⟩
  unfold Energy
  ugrow [this, (hg.dom (g := fun j => rss s (fun i => ‖f i j‖)) h).sum]

private theorem slab_cost (hu : Packet C k A u) (hS : Uniform C S)
    {w : Hy Wave} {s : Hy (Finset (Λ 3))} {W : Hy (Λ 3 → ℝ)}
    (hw : Taper A.p k w s W)
    (hu' : Ev (∀ a ∈ u, zone a ∈ s ∧ W (zone a) = 1))
    (hc : Energy S.ids (fun i => ‖c i‖) B) (n : Hy ℤ) :
    Energy (strand u w.slab n) (fun a => ‖listenShot S c a‖)
      (B * √(S.N * (k * A.p))) := by
  let v : Hy (Finset Note) := strand u w.slab n
  let R : Hy ℝ := B * √(S.N * (k * A.p))
  have base (c' : Hy (ℕ → ℂ)) (h : Ev (∀ i, ‖c' i‖ ≤ ‖c i‖)) :
      Energy v (fun a => ‖free S w c' (zone a)‖) R := by
    have maps : Ev (∀ a ∈ v, zone a ∈ s) :=
      hu'.mono fun h a ha => (h a (mem_strand.mp ha).1).1
    have inj : Ev (Set.InjOn zone v) := by
      filter_upwards [hu.inj] with _ hi a ha b hb e
      obtain ⟨ha, ea⟩ := mem_strand.mp ha
      obtain ⟨hb, eb⟩ := mem_strand.mp hb
      exact hi ha hb (w.joint e (ea.trans eb.symm))
    have hc' : Energy S.ids (fun i => ‖c' i‖) B := hc.dom fun i _ => by ugrow [h.all i]
    refine ((free_energy hu hS hw hc').pull zone maps inj).dom ?_
    intro a ha
    have : Ev (W (zone a) = 1) :=
      (ha.and hu').mono fun e => (e.2 a (mem_strand.mp e.1).1).2
    ugrow [this]
  have first := base (modulated S c n) (by
    apply Ev.of_forall; intro _ i; simp [modulated])
  have rest : Energy v (fun a =>
      ‖∑ j ∈ S.ids, free S w (tail S c n j) (zone a) * changeTone S w j a‖) R := by
    have card : ↑(S.ids.card) ≲[faint] S.N := by
      simpa [Shots.ids] using (show ↑S.N ≲[faint] S.N from by ugrow [])
    refine sum_energy (((Mass.count card).scale (R / S.N)).weaken (by ugrow [])) ?_
    intro j hj
    have f := base (tail S c n j) (by
      apply Ev.of_forall; intro _ i; unfold tail; split <;> simp [modulated])
    refine f.pay ((S.N : ℝ)⁻¹) ?_ (by ugrow [])
    intro a _
    vgrow [change_cost hS w hj a]
  refine (first.plus rest).dom ?_
  intro a ha
  have : Ev (listenShot S c a = free S w (modulated S c n) (zone a) *
      cis (S.t 0 * w.delta a) +
      ∑ j ∈ S.ids, free S w (tail S c n j) (zone a) * changeTone S w j a) :=
    (estrand ha).2.mono (telescoping S w c)
  have e : Ev (‖cis (S.t 0 * w.delta a)‖ = 1) := .of_forall (norm_cis _)
  vgrow [this, e]

theorem packet_cost (hu : Packet C k A u) (hS : Uniform C S)
    (hc : Energy S.ids (fun i => ‖c i‖) B) :
    Energy u (fun a => ‖listenShot S c a‖ / √(A.d C.R a))
      (B * √(S.N * (k * A.p))) := by
  apply Energy.vac
  intro a ha
  obtain ⟨w, s, W, hw, hu', hslab⟩ := packet_taper hu ha
  have poly (n : Hy ℤ) (hn : Ev (n ∈ image u w.slab)) : ↑n ≲[coarse] 1 := by
    obtain ⟨b, hb, e⟩ := eimage hn
    have : Ev ((w.slab b : ℝ) = n) := e.mono (congrArg _)
    ugrow [this, hslab b hb, hu.d_size hb, (high_span hu.base hu.high).hi]
  have m := Mass.shift (s := image u w.slab)
    (fun i j hi hj => by ugrow [poly i hi, poly j hj]) 0
  let R : Hy ℝ := B * √(S.N * (k * A.p))
  change Energy u _ R
  refine Energy.iff_sq.mpr (((m.scale (R ^ 2)).project_image ?_).weaken (by ugrow []))
  intro n _
  refine (slab_cost hu hS hw hu' hc n).sq.pay ((1 + |(n : ℝ)|)⁻¹) ?_ ?_
  · intro b hb
    obtain ⟨hb, e⟩ := estrand hb
    have : Ev ((w.slab b : ℝ) = n) := e.mono (congrArg _)
    ugrow [this, hslab b hb, hu.d_min b]
  · unfold R
    ugrow []

theorem band_cost (hu : Band C k A u) (hS : Uniform C S)
    (hc : Energy S.ids (fun i => ‖c i‖) B) :
    Energy u (fun a => ‖listenShot S c a‖ / √(A.d C.R a))
      (B * √(S.N * (k * A.p))) :=
  Energy.cases_finite Prod.snd fun i _ => packet_cost (hu.packet i) hS hc

end Dual

/-- The sampled endpoint estimate on a band. -/
theorem Band.sample
    [Request] [Design] [Scene] {C : Hy Cell} {k : Hy ℝ} {A : Hy Ledger} {u : Hy (Finset Note)}
    (hu : Band C k A u) {S : Hy Shots} (hS : Uniform C S)
    (g : Hy (Note → ℂ)) {G : Hy ℝ}
    (hg : ∀ a : Hy Note, Ev (a ∈ u) → ‖g a‖ ≲[faint] A.b a * G) :
    Energy S.ids (fun i => ‖∑ a ∈ u, osc a.1 (S.X i) * g a‖)
      (√(S.N * (k * A.p)) * fee C A u * G) := by
  let f : Hy (ℕ → ℂ) := fun i => ∑ a ∈ u, osc a.1 (S.X i) * g a
  let c : Hy (ℕ → ℂ) := fun i => conj (f i)
  let L : Hy ℝ := rss S.ids (fun i => ‖f i‖)
  have hc : Energy S.ids (fun i => ‖c i‖) L := by
    simpa only [c, Complex.norm_conj] using Energy.self S.ids (fun i => ‖f i‖)
  have cost := ((Dual.band_cost hu hS hc).test hu.toLeaf.credits).scale G
  have h : Mass u (fun a => ‖Dual.listenShot S c a * g a‖) _ :=
    cost.dom fun a ha => by vgrow [hg a ha, hu.toLeaf.d_min a]
  have : Ev (((L ^ 2 : ℝ) : ℂ) = ∑ a ∈ u, Dual.listenShot S c a * g a) := by
    apply Ev.of_forall
    intro
    unfold L Dual.listenShot
    rw [rss_sq]
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact (Complex.conj_mul' _).symm
  change L ≲[faint] _
  vgrow [this, h.norm_sum]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound
