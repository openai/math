module

public import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Compactification
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

theorem oscDelta_radicand_pos {L : ℝ} {l : V d} (h : ‖l‖ < L) :
    0 < L ^ 2 - ‖l‖ ^ 2 := by est [h]

section analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {θ L : E → ℝ} {g l : E → V d}

theorem analyticAt_oscDelta (hL : AnalyticAt ℝ L x) (hl : AnalyticAt ℝ l x) (h : ‖l x‖ < L x) :
    AnalyticAt ℝ (fun x => oscDelta (L x) (l x)) x := by
  unfold oscDelta
  cd [hL, hl]
  exact (oscDelta_radicand_pos h).ne'

theorem analyticAt_osc (hθ : AnalyticAt ℝ θ x) (hL : AnalyticAt ℝ L x) (hg : AnalyticAt ℝ g x)
    (hl : AnalyticAt ℝ l x) (h : ‖l x‖ < L x) :
    AnalyticAt ℝ (fun x => osc (θ x) (L x) (g x) (l x)) x := by
  unfold osc
  cd [hθ, hL, hg, hl, analyticAt_oscDelta hL hl h]
  est [h]

end analytic

variable {θ L : ℝ} {g l : V d}

/-! ## Oscillator formulas -/

theorem periodic_osc (L : ℝ) (g l : V d) :
    Function.Periodic (fun θ => osc θ L g l) (2 * Real.pi) := by
  intro θ
  simp [osc]

theorem D_osc (θ L : ℝ) (g l : V d) :
    (osc θ L g l).D = -(oscDelta L l * Real.sin θ) :=
  rfl

theorem map_osc {e : ℕ} {f : V d →L[ℝ] V e} (hf : ∀ v, ‖f v‖ = ‖v‖)
    (θ L : ℝ) (g l : V d) :
    (osc θ L g l).map f = osc θ L (f g) (f l) := by
  simp [Point.map, osc, oscDelta, hf]

theorem rev_osc (θ L : ℝ) (g l : V d) :
    (osc θ L g l).rev = osc (-θ) L g (-l) := by
  simp [Point.rev, osc, oscDelta]
  vector

namespace OscElem

variable (h : OscElem L g l)
include h

theorem L_pos : 0 < L :=
  (norm_nonneg l).trans_lt h.lt

theorem delta_pos : 0 < oscDelta L l :=
  Real.sqrt_pos.2 (oscDelta_radicand_pos h.lt)

theorem delta_sq : oscDelta L l ^ 2 = L ^ 2 - ‖l‖ ^ 2 :=
  Real.sq_sqrt (oscDelta_radicand_pos h.lt).le

theorem delta_le : oscDelta L l ≤ L := by
  est [h.L_pos, h.delta_sq]

private theorem unit_inner : ⟪g, g⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit, one_pow]

private theorem delta_inner : oscDelta L l ^ 2 + ⟪l, l⟫ = L ^ 2 := by
  rw [real_inner_self_eq_norm_sq, h.delta_sq, sub_add_cancel]

theorem L_osc (θ : ℝ) : (osc θ L g l).L = L := by
  refine Point.L_eq h.L_pos.le ?_
  dsimp only [osc]
  vector [h.orth, h.unit_inner, h.delta_inner, Real.sin_sq_add_cos_sq θ]

theorem valid_osc (θ : ℝ) : (osc θ L g l).Valid := by
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    dsimp only [osc]
    vector [h.L_pos, h.orth, h.unit_inner, h.delta_inner, Real.sin_sq_add_cos_sq θ]
  · dsimp only [osc]
    vector [h.L_pos, h.orth, h.unit_inner, h.delta_inner]
  · rw [h.L_osc]
    exact h.L_pos

theorem J_osc (θ : ℝ) : (osc θ L g l).J = wedge g l := by
  dsimp only [Point.J, osc]
  vector [@wedge_swap d, h.L_pos, Real.sin_sq_add_cos_sq θ]

theorem radius_osc (θ : ℝ) :
    (osc θ L g l).radius = L + oscDelta L l * Real.cos θ := by
  rw [Point.radius, h.L_osc]
  dsimp only [osc]
  vector [h.L_pos]

theorem radius_osc_eq_zero :
    (osc θ L g l).radius = 0 ↔ l = 0 ∧ Real.cos θ = -1 := by
  rw [h.radius_osc, ← norm_eq_zero (a := l)]
  constructor
  · intro h0
    have : oscDelta L l = L := by
      est [h0, Real.neg_one_le_cos θ, h.delta_pos, h.delta_le]
    constructor
    · est [this, h.delta_sq]
    · est [this, h0, h.L_pos]
  · rintro ⟨hl, hθ⟩
    est [hl, hθ, h.L_pos, h.delta_pos, h.delta_sq]

theorem q_osc (θ : ℝ) :
    (osc θ L g l).q = (L * Real.cos θ + oscDelta L l) • g + Real.sin θ • l := by
  dsimp only [Point.q, osc]
  vector [h.L_pos, Real.sin_sq_add_cos_sq θ]

theorem p_osc (θ : ℝ) :
    (osc θ L g l).p =
      (L + oscDelta L l * Real.cos θ)⁻¹ •
        (Real.cos θ • l - (L * Real.sin θ) • g) := by
  dsimp only [Point.p, osc]
  vector [h.L_pos]

/-! ### Identification of Kepler elements

For the scaled oscillator with `a > 0` and `k = a L`. For energy,
see also `Point.Valid.K_dilate`.
-/

variable {a : ℝ} (ha : 0 < a)
include ha

theorem gamma_eq :
    gamma (a * L) (-(a ^ 2) / 2) l = oscDelta L l / L := by
  have hδ := Real.sqrt_sq (div_pos h.delta_pos h.L_pos).le
  unfold gamma
  refine Eq.trans (congrArg Real.sqrt ?_) hδ
  vector [h.delta_sq, ha, h.L_pos]

theorem apo_eq :
    apo (a * L) (-(a ^ 2) / 2) l = (L + oscDelta L l) / a := by
  rw [apo, h.gamma_eq ha]
  vector [ha, h.L_pos]

theorem peri_eq :
    peri (a * L) (-(a ^ 2) / 2) l = (L - oscDelta L l) / a := by
  rw [peri, h.gamma_eq ha]
  vector [h.delta_sq, ha, h.L_pos, add_pos h.L_pos h.delta_pos]

private theorem K_dilate_osc (θ : ℝ) :
    ((osc θ L g l).dilate a).K (a * L) (-(a ^ 2) / 2) = 0 := by
  rw [(h.valid_osc θ).K_dilate ha, h.L_osc, sub_self]

theorem energy_dilate_osc (hr : 0 < ((osc θ L g l).dilate a).radius) :
    let x := (osc θ L g l).dilate a
    energy (a * L) x.q x.p = -(a ^ 2) / 2 := by
  have hK := h.K_dilate_osc ha θ
  rw [((h.valid_osc θ).dilate ha).K_eq hr] at hK
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero hr.ne' hK)

theorem ecc_dilate_osc (hr : 0 < ((osc θ L g l).dilate a).radius) :
    let x := (osc θ L g l).dilate a
    ecc (a * L) x.q x.p = (-(oscDelta L l / L)) • g := by
  dsimp only
  have hv := h.valid_osc θ
  rw [(hv.dilate ha).ecc_eq hr (h.K_dilate_osc ha θ), hv.q_dilate ha, h.q_osc]
  dsimp only [osc, Point.dilate]
  vector [h.L_pos, ha, Real.sin_sq_add_cos_sq θ]

/-- Allows a different `k` (the formula with this convention also holds at k = 0). -/
theorem ecc_dilate_osc' (k : ℝ) (hr : 0 < ((osc θ L g l).dilate a).radius) :
    let x := (osc θ L g l).dilate a
    ecc k x.q x.p =
      k⁻¹ • ((energy k x.q x.p + a ^ 2 / 2) • x.q - (a * oscDelta L l) • g) := by
  have hen := h.energy_dilate_osc ha hr
  have he := h.ecc_dilate_osc ha hr
  dsimp only [energy, ecc] at *
  vector [hen, he, ha, h.L_pos]

end OscElem

/-! ## Canonical form -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Oscillator coordinates: `dθ ∧ dL + dg ∧ dl`. For the scaled version
with variable `a` use also `Point.pull_dilate`. -/
theorem pull_osc {θ L : E → ℝ} {g l : E → V d}
    (hθ : DifferentiableAt ℝ θ x) (hL : DifferentiableAt ℝ L x)
    (hg : DifferentiableAt ℝ g x) (hl : DifferentiableAt ℝ l x)
    (hv : ∀ᶠ x in 𝓝 x, OscElem (L x) (g x) (l x)) :
    pull (Point.form d) (fderiv ℝ (fun x => osc (θ x) (L x) (g x) (l x)) x) =
      wedge1 (fderiv ℝ θ x) (fderiv ℝ L x) +
      pull (canon (V d)) (fderiv ℝ (fun x => (g x, l x)) x) := by
  -- In the pullback calculation impose tangency to the three constraints:
  -- g·g = 1, g·l = 0, δ² + l·l = L².
  have hx := hv.self_of_nhds
  have hd : DifferentiableAt ℝ (fun x => oscDelta (L x) (l x)) x := by
    unfold oscDelta
    cd [hL, hl]
    exact (oscDelta_radicand_pos hx.lt).ne'
  have he : (fun x => (⟪g x, g x⟫, ⟪g x, l x⟫, oscDelta (L x) (l x) ^ 2 + ⟪l x, l x⟫)) =ᶠ[𝓝 x]
      fun x => (1, 0, L x ^ 2) :=
    hv.mono fun _ hy => Prod.ext hy.unit_inner (Prod.ext hy.orth hy.delta_inner)
  ext v w
  have hv' := AutoDiff.diffEq ℝ he v
  have hw' := AutoDiff.diffEq ℝ he w
  fd [hg, hl, hd, hL] at hv'
  fd [hg, hl, hd, hL] at hw'
  simp only [pull_apply, add_apply, wedge1_apply]
  dsimp only [osc]
  fd [hg, hl, hd, hL, hθ]
  · rw [Point.form_apply, canon_apply]
    vector [he.eq_of_nhds, hx.L_pos, Real.sin_sq_add_cos_sq (θ x), hv', hw']
  · exact hx.L_pos.ne'

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
