module

public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.Basic
public import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.NI

/-!
# Nearly-internal L² estimates

Ultrametric version (L² defined on all functions, inequalities for NI functions).
Cauchy–Schwarz follows simply by scaling and max/add. We include pullback lemmas for products and
affine interval embeddings.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace NearlyInternalMeasure
open scoped FastCol

variable [Scale] {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀]

@[fun_prop] theorem NearlyInternalOn.cabs {s : Set X} {f : X → 𝓒}
    (hf : NearlyInternalOn f s) : NearlyInternalOn (fun x => cabs (f x)) s :=
  ni_cabs.after hf

namespace CMeasure

variable (μ : CMeasure X) (ν : CMeasure Y)

/-! ## Monotonicity with respect to norms -/

theorem norm_intR_le {f g : X → 𝓡} {A : ℝ}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base)
    (hgn : ∀ x ∈ μ.base, 0 ≤ g x) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ‖f x‖ ≤ A * ‖g x‖) :
    ‖μ.intR f‖ ≤ A * ‖μ.intR g‖ :=
  μ.functional.norm_le μ.mono hf hg hgn ha h

theorem norm_intR_le' {f g : X → 𝓡}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base)
    (hgn : ∀ x ∈ μ.base, 0 ≤ g x)
    (h : ∀ x ∈ μ.base, ‖f x‖ ≤ ‖g x‖) :
    ‖μ.intR f‖ ≤ ‖μ.intR g‖ := by
  simpa using μ.norm_intR_le hf hg hgn zero_le_one (by simpa using h)

theorem norm_intC_le {f : X → 𝓒} {g : X → 𝓡} {A : ℝ}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base)
    (hgn : ∀ x ∈ μ.base, 0 ≤ g x) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ‖f x‖ ≤ A * ‖g x‖) :
    ‖μ.intC f‖ ≤ A * ‖μ.intR g‖ := by
  rw [norm_eq_max, cre_intC, cim_intC]
  exact max_le
    (μ.norm_intR_le hf.cre hg hgn ha fun x hx => (norm_cre_le _).trans (h x hx))
    (μ.norm_intR_le hf.cim hg hgn ha fun x hx => (norm_cim_le _).trans (h x hx))

theorem norm_intC_le_cabs {f : X → 𝓒} (hf : NearlyInternalOn f μ.base) :
    ‖μ.intC f‖ ≤ ‖μ.intR (fun x => cabs (f x))‖ := by
  simpa only [one_mul] using
    μ.norm_intC_le hf (NearlyInternalOn.cabs hf) (fun _ _ => cabs_nonneg _) zero_le_one (by simp)

/-! ## Cauchy–Schwarz -/

/-- Bound x by a geometric mean iff bounded by all the rescaled maxima.
Here the maxima are written as sums in 𝓡: there's no cancellation
between nonnegative summands. This makes the condition linear. -/
private theorem geometric {x y z : 𝓡} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ‖x‖ ^ 2 ≤ ‖y‖ * ‖z‖ ↔ ∀ c : 𝓡, 0 < c → ‖x‖ ≤ ‖c * y + c⁻¹ * z‖ := by
  constructor
  · intro h c hc
    have i := mul_nonneg hc.le hy
    have j := mul_nonneg (inv_nonneg.mpr hc.le) hz
    apply le_of_sq_le_sq _ (norm_nonneg _)
    calc
      _ ≤ ‖y‖ * ‖z‖ := h
      _ = ‖c * y‖ * ‖c⁻¹ * z‖ := by
        rw [← norm_mul, ← norm_mul, mul_mul_mul_comm c, mul_inv_cancel₀ hc.ne', one_mul]
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul (norm_mono i (le_add_of_nonneg_right j))
          (norm_mono j (le_add_of_nonneg_left i)) (norm_nonneg _) (norm_nonneg _)
  · intro h
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · rw [← hx, sq, zero_mul]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    -- Use c's of norm just above ‖z‖/‖x‖ so that c⁻¹*z is too small.
    have lim : Tendsto (fun b => b * ‖y‖) (𝓝[>] (‖z‖ / ‖x‖)) (𝓝 (‖z‖ / ‖x‖ * ‖y‖)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt
    rw [sq, ← le_div_iff₀ hx, mul_comm ‖y‖, mul_div_right_comm]
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with b (hb : ‖z‖ / ‖x‖ < b)
    have pos := (div_nonneg (norm_nonneg _) hx.le).trans_lt hb
    have win := (h _ (cpowN_pos (Real.log b))).trans (IsUltrametricDist.norm_add_le_max ..)
    rw [norm_mul, norm_mul, norm_inv, norm_cpowN_log pos, le_max_iff] at win
    exact win.resolve_right ((inv_mul_lt_iff₀ pos).mpr ((div_lt_iff₀ hx).mp hb)).not_ge

/-- A flexible version of Cauchy–Schwarz: comparisons with geometric
means of nonnegative functions survive integration. -/
theorem norm_intR_sq_le {f g k : X → 𝓡}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) (hk : NearlyInternalOn k μ.base)
    (hgn : ∀ x ∈ μ.base, 0 ≤ g x) (hkn : ∀ x ∈ μ.base, 0 ≤ k x)
    (h : ∀ x ∈ μ.base, ‖f x‖ ^ 2 ≤ ‖g x‖ * ‖k x‖) :
    ‖μ.intR f‖ ^ 2 ≤ ‖μ.intR g‖ * ‖μ.intR k‖ := by
  rw [geometric (μ.intR_nonneg hg hgn) (μ.intR_nonneg hk hkn)]
  intro c hc
  rw [← μ.intR_const_mul, ← μ.intR_const_mul, ← μ.intR_add]
  apply μ.norm_intR_le' hf
    (((NearlyInternalOn.const _).mul hg).add ((NearlyInternalOn.const _).mul hk))
  · exact fun x hx => add_nonneg (mul_nonneg hc.le (hgn x hx))
      (mul_nonneg (inv_nonneg.mpr hc.le) (hkn x hx))
  · exact fun x hx => (geometric (hgn x hx) (hkn x hx)).mp (h x hx) c hc

theorem norm_intC_sq_le {f : X → 𝓒} {g k : X → 𝓡}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) (hk : NearlyInternalOn k μ.base)
    (hgn : ∀ x ∈ μ.base, 0 ≤ g x) (hkn : ∀ x ∈ μ.base, 0 ≤ k x)
    (h : ∀ x ∈ μ.base, ‖f x‖ ^ 2 ≤ ‖g x‖ * ‖k x‖) :
    ‖μ.intC f‖ ^ 2 ≤ ‖μ.intR g‖ * ‖μ.intR k‖ :=
  (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_intC_le_cabs hf) 2).trans
    (μ.norm_intR_sq_le (NearlyInternalOn.cabs hf) hg hk hgn hkn (by simpa only [norm_cabs] using h))

/-! ## L² -/

/-- Integral in 𝓡 of the absolute square. NI in parameters. -/
def energy (f : X → 𝓒) : 𝓡 := μ.intR (fun x => cabs (f x) ^ 2)

theorem energy_nonneg {f} (hf : NearlyInternalOn f μ.base) : 0 ≤ μ.energy f :=
  μ.intR_nonneg ((NearlyInternalOn.cabs hf).pow _) fun _ _ => sq_nonneg _

theorem l2_nonneg (f) : 0 ≤ μ.l2 f := by unfold l2; exact Real.sqrt_nonneg _

theorem sq_l2 (f) : μ.l2 f ^ 2 = ‖μ.intC (fun x => star (f x) * f x)‖ := by
  unfold l2; exact Real.sq_sqrt (norm_nonneg _)

theorem norm_energy (f) : ‖μ.energy f‖ = μ.l2 f ^ 2 := by
  rw [sq_l2]
  have : μ.intC (fun x => star (f x) * f x) = (μ.energy f : 𝓒) := by
    rw [energy, ← intC_ofReal]
    exact μ.intC_congr fun x _ => by rw [mul_comm, mul_star_eq_cabs_sq, map_pow]
  rw [this, norm_algebraMap']

theorem l2_congr {f g} (h : EqOn f g μ.base) : μ.l2 f = μ.l2 g := by
  have h' : μ.intC (fun x => star (f x) * f x) = μ.intC (fun x => star (g x) * g x) :=
    μ.intC_congr fun x hx => by rw [h hx]
  rw [l2, l2, h']

theorem l2_ofReal (f : X → 𝓡) :
    μ.l2 (fun x => (f x : 𝓒)) = √‖μ.intR (fun x => f x ^ 2)‖ := by
  simp only [l2, star_ofReal, ← map_pow, intC_ofReal, norm_algebraMap', ← sq]

@[simp] theorem l2_star (f) : μ.l2 (fun x => star (f x)) = μ.l2 f := by
  simp only [l2, star_star, mul_comm (star _) _]

/-- Cauchy–Schwarz. -/
theorem norm_intC_mul_le {f g} (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) :
    ‖μ.intC (fun x => f x * g x)‖ ≤ μ.l2 f * μ.l2 g := by
  apply le_of_sq_le_sq _ (mul_nonneg (μ.l2_nonneg _) (μ.l2_nonneg _))
  rw [mul_pow, ← norm_energy, ← norm_energy]
  exact μ.norm_intC_sq_le (hf.mul hg) ((NearlyInternalOn.cabs hf).pow _)
    ((NearlyInternalOn.cabs hg).pow _)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => by simp only [norm_mul, norm_pow, norm_cabs, mul_pow, le_refl])

/-- Test for L² bounds. -/
theorem l2_dual {f} {A : ℝ} (hf : NearlyInternalOn f μ.base) (ha : 0 ≤ A)
    (h : ∀ g, NearlyInternalOn g μ.base → ‖μ.intC (fun x => f x * g x)‖ ≤ A * μ.l2 g) :
    μ.l2 f ≤ A := by
  rcases eq_or_lt_of_le (μ.l2_nonneg f) with e | e
  · exact e ▸ ha
  apply le_of_mul_le_mul_right _ e
  rw [← sq, sq_l2]
  simpa only [l2_star, mul_comm (star _) _] using h _ hf.star

theorem l2_add {f g} (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) :
    μ.l2 (fun x => f x + g x) ≤ max (μ.l2 f) (μ.l2 g) := by
  apply μ.l2_dual (hf.add hg) (le_max_of_le_left (μ.l2_nonneg _))
  intro k hk
  simp_rw [add_mul, intC_add, max_mul_of_nonneg _ _ (μ.l2_nonneg _)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (μ.norm_intC_mul_le hf hk) (μ.norm_intC_mul_le hg hk))

theorem l2_const (c) : μ.l2 (fun _ => c) = √‖μ.mass‖ * ‖c‖ := by
  rw [l2, intC_const, norm_mul, norm_algebraMap', norm_mul, norm_star,
    ← sq, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

@[simp] theorem l2_zero : μ.l2 (fun _ => 0) = 0 := by simp [l2_const]

@[simp] theorem l2_neg (f) : μ.l2 (fun x => -f x) = μ.l2 f := by
  simp only [l2, star_neg, neg_mul_neg]

theorem l2_sub {f g} (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base) :
    μ.l2 (fun x => f x - g x) ≤ max (μ.l2 f) (μ.l2 g) := by
  simpa only [l2_neg, sub_eq_add_neg] using μ.l2_add hf hg.neg

theorem norm_intC_le_l2 {f} (hf : NearlyInternalOn f μ.base) :
    ‖μ.intC f‖ ≤ √‖μ.mass‖ * μ.l2 f := by
  simpa [l2_const] using μ.norm_intC_mul_le (.const 1) hf

theorem l2_const_mul (c) (f) : μ.l2 (fun x => c * f x) = ‖c‖ * μ.l2 f := by
  have e x : star (c * f x) * (c * f x) = (star c * c) * (star (f x) * f x) := by
    rw [star_mul', mul_mul_mul_comm]
  simp_rw [l2, e, intC_const_mul, norm_mul, norm_star]
  rw [Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← sq,
    Real.sqrt_sq (norm_nonneg _)]

/-! ## Product identities -/

/-- Re-bracket. -/
theorem l2_assoc (ρ : CMeasure Z) (f) :
    ((μ.prod ν).prod ρ).l2 f =
      (μ.prod (ν.prod ρ)).l2 (fun p => f ((p.1, p.2.1), p.2.2)) := by
  unfold l2
  rfl

@[fun_prop] theorem energy_niOn {s : Set Y} {f : Y → X → 𝓒}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (s ×ˢ μ.base)) :
    NearlyInternalOn (fun y => μ.energy (f y)) s :=
  μ.niOn ((NearlyInternalOn.cabs hf).pow _)

theorem sq_l2_prod (f) :
    (μ.prod ν).l2 f ^ 2 = ‖μ.intR (fun x => ν.energy (fun y => f (x, y)))‖ :=
  (norm_energy (μ.prod ν) f).symm

theorem l2_swap {f} (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) :
    (μ.prod ν).l2 f = (ν.prod μ).l2 (fun p => f (p.2, p.1)) := by
  rw [l2, intC_prod_symm _ _ (hf.star.mul hf), l2, intC_prod]

theorem l2_prod_left (f) :
    (μ.prod ν).l2 (fun p => f p.1) = μ.l2 f * √‖ν.mass‖ := by
  simp_rw [l2, intC_prod, intC_const, intC_const_mul, norm_mul]
  rw [norm_algebraMap', Real.sqrt_mul (norm_nonneg _), mul_comm]

/-! ## Monotonicity & fiber estimates -/

/-- To compare norms on X × Y and X × Z, compare Y- and Z-norms pointwise on X.
This includes ordinary monotonicity and a few variants by specializing to Dirac. -/
theorem l2_prod_le_mul (ρ : CMeasure Z) {f g} {A : ℝ}
    (hf : NearlyInternalOn f (μ.base ×ˢ ν.base))
    (hg : NearlyInternalOn g (μ.base ×ˢ ρ.base)) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ν.l2 (fun y => f (x, y)) ≤ A * ρ.l2 (fun z => g (x, z))) :
    (μ.prod ν).l2 f ≤ A * (μ.prod ρ).l2 g := by
  apply le_of_sq_le_sq _ (mul_nonneg ha ((μ.prod ρ).l2_nonneg _))
  rw [mul_pow, sq_l2_prod, sq_l2_prod]
  apply μ.norm_intR_le (ν.energy_niOn hf) (ρ.energy_niOn hg)
    (fun x hx => ρ.energy_nonneg (hg.holdLeft hx)) (sq_nonneg _)
  intro x hx
  rw [norm_energy, norm_energy, ← mul_pow]
  exact pow_le_pow_left₀ (ν.l2_nonneg _) (h x hx) _

theorem l2_le_prod {f g} {A : ℝ}
    (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g (μ.base ×ˢ ν.base)) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ‖f x‖ ≤ A * ν.l2 (fun y => g (x, y))) :
    μ.l2 f ≤ A * (μ.prod ν).l2 g := by
  simpa only [l2_prod_left, mass_dirac, norm_one, Real.sqrt_one, mul_one] using
    μ.l2_prod_le_mul (dirac (0 : 𝓡)) ν hf.liftLeft hg ha
      (by simpa [l2_const])

theorem l2_from_fiber {f g} {A : ℝ}
    (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) (hg : NearlyInternalOn g μ.base) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ν.l2 (fun y => f (x, y)) ≤ A * ‖g x‖) :
    (μ.prod ν).l2 f ≤ A * μ.l2 g := by
  simpa only [l2_prod_left, mass_dirac, norm_one, Real.sqrt_one, mul_one] using
    μ.l2_prod_le_mul ν (dirac (0 : 𝓡)) hf hg.liftLeft ha
      (by simpa [l2_const])

theorem l2_fiber {f g} {A : ℝ}
    (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) (hg : NearlyInternalOn g μ.base) (ha : 0 < A)
    (h : ∀ x ∈ μ.base, ν.l2 (fun y => f (x, y)) = A * ‖g x‖) :
    (μ.prod ν).l2 f = A * μ.l2 g := by
  refine le_antisymm (μ.l2_from_fiber ν hf hg ha.le fun _ hx => (h _ hx).le) ?_
  rw [← le_inv_mul_iff₀ ha]
  exact μ.l2_le_prod ν hg hf (inv_pos.mpr ha).le fun _ hx => (le_inv_mul_iff₀ ha).mpr (h _ hx).ge

theorem l2_le_mul {f g} {A : ℝ} (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base)
    (ha : 0 ≤ A) (h : ∀ x ∈ μ.base, ‖f x‖ ≤ A * ‖g x‖) :
    μ.l2 f ≤ A * μ.l2 g := by
  simpa only [l2_prod_left, mass_dirac, norm_one, Real.sqrt_one, mul_one] using
    μ.l2_from_fiber (dirac (0 : 𝓡)) hf.liftLeft hg ha
      (by simpa [l2_const])

theorem l2_mono {f g} (hf : NearlyInternalOn f μ.base) (hg : NearlyInternalOn g μ.base)
    (h : ∀ x ∈ μ.base, ‖f x‖ ≤ ‖g x‖) :
    μ.l2 f ≤ μ.l2 g := by simpa using μ.l2_le_mul hf hg zero_le_one (by simpa)

theorem l2_le {f} {A : ℝ} (hf : NearlyInternalOn f μ.base)
    (ha : 0 ≤ A) (h : ∀ x ∈ μ.base, ‖f x‖ ≤ A) :
    μ.l2 f ≤ A * √‖μ.mass‖ := by
  simpa only [l2_const, norm_one, mul_one] using
    μ.l2_le_mul hf (.const 1) ha (by simpa using h)

theorem l2_prod_le {f} {A : ℝ}
    (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, ν.l2 (fun y => f (x, y)) ≤ A) :
    (μ.prod ν).l2 f ≤ √‖μ.mass‖ * A := by
  rw [mul_comm]
  simpa only [l2_const, norm_one, mul_one] using μ.l2_from_fiber ν hf (.const 1) ha (by simpa)

theorem l2_intC {f} (hf : NearlyInternalOn f (μ.base ×ˢ ν.base)) :
    μ.l2 (fun x => ν.intC (fun y => f (x, y))) ≤ √‖ν.mass‖ * (μ.prod ν).l2 f :=
  μ.l2_le_prod ν (NearlyInternalOn.intC hf) hf (Real.sqrt_nonneg _) fun _ hx =>
    ν.norm_intC_le_l2 (hf.holdLeft hx)

/-! ## Continuity & approximation -/

theorem continuousOn_l2 [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {s : Set Y} {f : Y → X → 𝓒}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (s ×ˢ μ.base)) :
    ContinuousOn (fun y => μ.l2 (f y)) s := by
  unfold l2
  exact (μ.intC_niOn (hf.star.mul hf)).continuousOn.norm.sqrt

/-- Closure criterion in L² with arbitrarily small errors. -/
theorem l2_approx {f} {A : ℝ}
    (hf : NearlyInternalOn f μ.base)
    (h : ∀ B > A, ∃ g, NearlyInternalOn g μ.base ∧ μ.l2 g ≤ B ∧ μ.l2 (fun x => f x - g x) ≤ B) :
    μ.l2 f ≤ A := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro B hb
  obtain ⟨g, hg, b₁, b₂⟩ := h B hb
  simpa using (μ.l2_add (hf.sub hg) hg).trans (max_le b₂ b₁)

theorem l2_approx_uniform {f} {A : ℝ}
    (hf : NearlyInternalOn f μ.base) (ha : 0 ≤ A)
    (h : ∀ B > A, ∀ ε > 0, ∃ g, NearlyInternalOn g μ.base ∧ μ.l2 g ≤ B ∧
      ∀ x ∈ μ.base, ‖f x - g x‖ ≤ ε) :
    μ.l2 f ≤ A := by
  apply μ.l2_approx hf
  intro B hb
  let s := √‖μ.mass‖
  have hp : 0 < max 1 s := lt_max_of_lt_left zero_lt_one
  have he : 0 < B / max 1 s := div_pos (ha.trans_lt hb) hp
  obtain ⟨g, hg, h₁, h₂⟩ := h B hb _ he
  refine ⟨g, hg, h₁, ?_⟩
  exact (μ.l2_le (hf.sub hg) he.le h₂).trans
    ((mul_le_mul_of_nonneg_left (le_max_right 1 s) he.le).trans
      (div_mul_cancel₀ _ hp.ne').le)

end CMeasure

/-! ## Pullbacks -/

/-- Pullback operator bound on L². -/
structure IsCPull (μ : CMeasure X) (ν : CMeasure Y) (φ : X → Y) (A : ℝ) : Prop where
  ni : NearlyInternalOn φ μ.base
  maps : MapsTo φ μ.base ν.base
  nonneg : 0 ≤ A
  cost {f} (hf : NearlyInternalOn f ν.base) : μ.l2 (fun x => f (φ x)) ≤ A * ν.l2 f

namespace IsCPull

variable {μ : CMeasure X} {ν : CMeasure Y} {ρ : CMeasure Z}
variable {φ : X → Y} {A : ℝ}

theorem mono (h : IsCPull μ ν φ A) {B : ℝ} (hle : A ≤ B) : IsCPull μ ν φ B :=
  ⟨h.ni, h.maps, h.nonneg.trans hle, fun hf =>
    (h.cost hf).trans (mul_le_mul_of_nonneg_right hle (ν.l2_nonneg _))⟩

theorem id (μ : CMeasure X) : IsCPull μ μ (fun x => x) 1 :=
  ⟨.id, mapsTo_id _, zero_le_one, fun _ => le_of_eq (one_mul _).symm⟩

theorem comp {ψ : Y → Z} {B : ℝ} (k : IsCPull ν ρ ψ B) (h : IsCPull μ ν φ A) :
    IsCPull μ ρ (fun x => ψ (φ x)) (A * B) where
  ni := k.ni.comp h.ni h.maps
  maps := k.maps.comp h.maps
  nonneg := mul_nonneg h.nonneg k.nonneg
  cost hf := by
    rw [mul_assoc]
    exact (h.cost (hf.comp k.ni k.maps)).trans (mul_le_mul_of_nonneg_left (k.cost hf) h.nonneg)

theorem assoc (μ : CMeasure X) (ν : CMeasure Y) (ρ : CMeasure Z) :
    IsCPull ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) (fun p => (p.1.1, p.1.2, p.2)) 1 :=
  ⟨by fun_prop, fun _ h => ⟨h.1.1, h.1.2, h.2⟩, zero_le_one,
   fun _ => by rw [one_mul, CMeasure.l2_assoc]⟩

/-- Fiberwise pullback bound. -/
theorem fiber {ψ : X × Y → Z}
    (ni : NearlyInternalOn ψ (μ.base ×ˢ ν.base)) (ha : 0 ≤ A)
    (h : ∀ x ∈ μ.base, IsCPull ν ρ (fun y => ψ (x, y)) A) :
    IsCPull (μ.prod ν) (μ.prod ρ) (fun p => (p.1, ψ p)) A := by
  have n := NearlyInternalOn.id.fst.prod ni
  have m : MapsTo (fun p => (p.1, ψ p)) (μ.base ×ˢ ν.base) (μ.base ×ˢ ρ.base) :=
    fun _ hp => ⟨hp.1, (h _ hp.1).maps hp.2⟩
  refine ⟨n, m, ha, fun {f} hf => μ.l2_prod_le_mul ν ρ (hf.comp n m) hf ha ?_⟩
  change NearlyInternalOn f (μ.base ×ˢ ρ.base) at hf
  exact fun x hx => (h x hx).cost (hf.holdLeft hx)

theorem prod_snd (h : IsCPull μ ν φ A) (ρ : CMeasure Z) :
    IsCPull (ρ.prod μ) (ρ.prod ν) (fun p => (p.1, φ p.2)) A :=
  fiber h.ni.liftRight h.nonneg (fun _ _ => h)

theorem swap (μ : CMeasure X) (ν : CMeasure Y) :
    IsCPull (μ.prod ν) (ν.prod μ) (fun p => (p.2, p.1)) 1 where
  ni := NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst
  maps := fun _ hp => ⟨hp.2, hp.1⟩
  nonneg := zero_le_one
  cost hf := by rw [one_mul]; exact (ν.l2_swap μ hf).ge

theorem prod_fst (h : IsCPull μ ν φ A) (ρ : CMeasure Z) :
    IsCPull (μ.prod ρ) (ν.prod ρ) (fun p => (φ p.1, p.2)) A := by
  simpa only [one_mul, mul_one] using
    (swap ρ ν).comp ((h.prod_snd ρ).comp (swap μ ρ))

theorem prod {W : Type} {W₀ : ℕ → Type} [Model W W₀] {τ : CMeasure W}
    {ψ : Z → W} {B : ℝ} (h : IsCPull μ ν φ A) (k : IsCPull ρ τ ψ B) :
    IsCPull (μ.prod ρ) (ν.prod τ) (fun p => (φ p.1, ψ p.2)) (A * B) :=
  (k.prod_snd ν).comp (h.prod_fst ρ)

end IsCPull

/-! ## Intervals -/

namespace CIvl

variable {I J : CIvl}

theorem intR_interval_le {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f I.set) (h : ∀ x ∈ I.set, 0 ≤ f x)
    {a b} (ha : a ∈ I.set) (hb : b ∈ I.set) :
    |intervalIntegral a b f| ≤ I.vol.intR f := by
  rw [intR_eq I hf]
  have bd {u v} (hu : u ∈ I.set) (hv : v ∈ I.set) (hle : u ≤ v) :
      |intervalIntegral u v f| ≤ intervalIntegral I.lo I.hi f := by
    have s := Icc_subset_Icc hu.1 hv.2
    rw [abs_of_nonneg (intervalIntegral_nonneg hle (hf.mono s) fun _ hx => h _ (s hx))]
    exact hf.intervalIntegral_segment h hu.1 hle hv.2
  rcases le_total a b with hab | hab
  · exact bd ha hb hab
  · rw [intervalIntegral_symm (hf.mono (uIcc_subset_Icc hb ha)), abs_neg]
    exact bd hb ha hab

/-- Affine pullback: square root inverse Jacobian cost. -/
theorem pull_affine {a b : 𝓡} (hb : b ≠ 0)
    (h : MapsTo (fun x => a + x * b) I.set J.set) :
    IsCPull I.vol J.vol (fun x => a + x * b) (Real.sqrt ‖b‖⁻¹) := by
  have ni : NearlyInternalOn (fun x => a + x * b) I.set := by fun_prop
  refine ⟨ni, h, Real.sqrt_nonneg _, fun {f} hf => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (J.vol.l2_nonneg _))
  rw [mul_pow, ← CMeasure.norm_energy, ← CMeasure.norm_energy,
    Real.sq_sqrt (inv_nonneg.mpr (norm_nonneg _)), CMeasure.energy, CMeasure.energy]
  let g y := cabs (f y) ^ 2
  have hg : NearlyInternalOn g J.set := (NearlyInternalOn.cabs hf).pow _
  have h₁ := h (left_mem_Icc.mpr I.le)
  have h₂ := h (right_mem_Icc.mpr I.le)
  rw [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.mpr hb), ← norm_mul]
  rw [I.intR_eq (hg.comp ni h), ← smul_eq_mul]
  rw [intervalIntegral_affine (hg.mono (uIcc_subset_Icc h₁ h₂))]
  exact HasSolidNorm.solid ((intR_interval_le hg (fun _ _ => sq_nonneg _) h₁ h₂).trans
    (le_abs_self _))

theorem pull_sub (h : I.set ⊆ J.set) :
    IsCPull I.vol J.vol (fun x => x) 1 := by
  have h' : MapsTo (fun x => 0 + x * 1) I.set J.set :=
    fun _ hx => by simpa using h hx
  simpa using pull_affine one_ne_zero h'

end CIvl

end NearlyInternalMeasure

end

end OAI.Analysis.AsymptoticField
