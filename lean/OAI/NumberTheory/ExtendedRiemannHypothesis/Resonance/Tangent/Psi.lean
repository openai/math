module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap).
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

-- A fine sampling mesh; no need for explicit spacing.
private theorem exists_samples : ∃ s : Finset ℝ,
    (∀ a ∈ s, a ∈ Set.Icc 1 (q : ℝ)) ∧
    (∀ t ∈ Set.Icc 1 (q : ℝ), ∃ a ∈ s, |t - a| < p.w0 / 2) := by
  obtain ⟨s, hs, hfin, hcov⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := (q : ℝ))).finite_cover_balls
      (half_pos p.w0_pos)
  refine ⟨hfin.toFinset, fun a ha => hs (hfin.mem_toFinset.mp ha), fun t ht => ?_⟩
  obtain ⟨a, ha, hd⟩ := Set.mem_iUnion₂.mp (hcov ht)
  exact ⟨a, hfin.mem_toFinset.mpr ha, (Real.dist_eq t a) ▸ Metric.mem_ball.mp hd⟩

private def samples : Finset ℝ := p.exists_samples.choose

private theorem samples_sub {a : ℝ} (ha : a ∈ p.samples) : a ∈ Set.Icc 1 (q : ℝ) :=
  p.exists_samples.choose_spec.1 a ha

private theorem samples_cover {t : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) :
    ∃ a ∈ p.samples, |t - a| < p.w0 / 2 := p.exists_samples.choose_spec.2 t ht

private theorem samples_nonempty : p.samples.Nonempty := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast le_trans (by decide) p.q_ge
  obtain ⟨a, ha, -⟩ := p.samples_cover ⟨le_rfl, hq⟩
  exact ⟨a, ha⟩

private def slopeAt (a : ℝ) := 1 - 3 * q * p.eta + 2 * p.eta * a

private def intercept (a : ℝ) := -(p.eta * a ^ 2)

private def line (a t : ℝ) := p.slopeAt a * t + p.intercept a

/-- Convex depth-conditioning profile (finite maximum of tangents). -/
public def psi (t : ℝ) := p.samples.sup' p.samples_nonempty (fun a => p.line a t)

/-- Representation used to lift `psi` to PL functions. -/
public theorem psi_isMax :
    ∃ (s : Finset ℝ) (h : s.Nonempty) (a b : ℝ → ℝ),
      ∀ t, p.psi t = s.sup' h (fun i => a i * t + b i) :=
  ⟨p.samples, p.samples_nonempty, p.slopeAt, p.intercept, fun _ => rfl⟩

private theorem line_le {a : ℝ} (ha : a ∈ p.samples) (t : ℝ) : p.line a t ≤ p.psi t :=
  Finset.le_sup' (fun a => p.line a t) ha

private theorem active (t : ℝ) : ∃ a ∈ p.samples, p.psi t = p.line a t :=
  Finset.exists_mem_eq_sup' p.samples_nonempty (fun a => p.line a t)

private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring

private theorem slope_base_nonneg : 0 ≤ 1 - 3 * q * p.eta := by
  apply sub_nonneg.mpr
  have hB := p.B_pos
  unfold eta
  field_simp
  nlinarith [p.B_ge, p.q_bound]

private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩

private theorem slope_mem {a : ℝ} (ha : a ∈ p.samples) :
    p.slopeAt a ∈ Set.Icc 0 1 := by
  obtain ⟨ha0, haq⟩ := p.samples_sub ha
  unfold slopeAt
  constructor
  · exact add_nonneg p.slope_base_nonneg (by have := p.eta_pos; positivity)
  · have hη := p.eta_pos
    have h : 2 * a ≤ 3 * q := by linarith
    linear_combination p.eta * h

private theorem intercept_nonpos (a : ℝ) : p.intercept a ≤ 0 := by
  have hη := p.eta_pos
  exact neg_nonpos.mpr (by positivity)

public theorem psi_upper {t : ℝ} (ht : 0 ≤ t) : p.psi t ≤ t := by
  obtain ⟨a, ha, eq⟩ := p.active t
  rw [eq]
  unfold line
  linear_combination t * (p.slope_mem ha).2 + p.intercept_nonpos a

public theorem psi_lower {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (1 - 3 * q * p.eta) * t ≤ p.psi t := by
  obtain ⟨a, ha, hd⟩ := p.samples_cover ⟨ht, htq⟩
  apply le_trans _ (p.line_le ha t)
  rw [p.line_formula]
  apply le_add_of_nonneg_right
  apply mul_nonneg p.eta_pos.le
  apply sub_nonneg.mpr
  exact sq_le_sq.mpr (le_trans (by linarith [p.w0_small.2]) (le_abs_self t))

public theorem psi_nonneg {t : ℝ} (ht : 1 ≤ t) (htq : t ≤ q) : 0 ≤ p.psi t :=
  le_trans (mul_nonneg p.slope_base_nonneg (by positivity)) (p.psi_lower ht htq)

public theorem psi_convex : ConvexOn ℝ Set.univ p.psi := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨a, ha, eq⟩ := p.active (u * x + v * y)
  calc
    _ = _ := eq
    _ = u * p.line a x + v * p.line a y := by
      unfold line
      linear_combination -p.intercept a * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p.line_le ha _) hu)
      (mul_le_mul_of_nonneg_left (p.line_le ha _) hv)

public theorem psi_lipschitz : LipschitzWith 1 p.psi := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have aux (x y : ℝ) : p.psi x - p.psi y ≤ |x - y| := by
    obtain ⟨a, ha, eq⟩ := p.active x
    rw [eq]
    calc
      _ ≤ p.line a x - p.line a y := sub_le_sub_left (p.line_le ha _) _
      _ = p.slopeAt a * (x - y) := by unfold line; ring
      _ ≤ 1 * |x - y| := (mul_le_mul_of_nonneg_left
        (le_abs_self _) (p.slope_mem ha).1).trans
        (mul_le_mul_of_nonneg_right (p.slope_mem ha).2 (abs_nonneg _))
      _ = _ := one_mul _
  exact abs_le.mpr ⟨by linarith [aux y x, abs_sub_comm x y], aux x y⟩

-- Curvature gap. The nearest sample improves the value by more than ζ.
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith

private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂

public theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
