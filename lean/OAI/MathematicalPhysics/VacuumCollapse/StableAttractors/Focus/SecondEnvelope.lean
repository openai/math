module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Smooth envelope of any center and scale

For pulses in focusing, also retarded cutoff in correction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped Dominance
open Set Filter Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def bump : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- A smooth cut equal to one near `y`, supported in the ball radius `d`
(positive). -/
public def envelope (d : ℝ) (y x : E) : ℝ := (bump (E := E)) (d⁻¹ • (x - y))

public lemma envelope_core (d : ℝ) (y : E) : envelope d y =ᶠ[𝓝 y] 1 := by
  have h : ContinuousAt (fun x : E => d⁻¹ • (x-y)) y := by fun_prop
  exact h (by simpa only [sub_self, smul_zero] using! (bump (E := E)).eventuallyEq_one)

public lemma envelope_center (d : ℝ) (y : E) : envelope d y y = 1 :=
  (envelope_core d y).eq_of_nhds

public lemma envelope_reg (d : ℝ) (y x : E) : CAt ⊤ (envelope d y) x :=
  ContDiffAt.comp _ (bump (E := E)).contDiff.contDiffAt (contDiffAt_const.smul
    (contDiffAt_id.sub contDiffAt_const))

public lemma envelope_support {d : ℝ} (hd : 0 < d) {y x : E} (hx : envelope d y x ≠ 0) :
    dist x y < d := by
  change d⁻¹ • (x-y) ∈ Function.support (bump (E := E)) at hx
  rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    norm_inv, Real.norm_of_nonneg hd.le] at hx
  rw [dist_eq_norm]
  simpa using (inv_mul_lt_iff₀ hd).mp (show d⁻¹ * ‖x - y‖ < 1 from hx)

variable (E) in
public lemma envelope_lip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∀ y x x' : E,
      ‖envelope d y x - envelope d y x'‖ ≤ C * ‖d⁻¹‖ * ‖x-x'‖ := by
  obtain ⟨C, hC⟩ := (bump (E := E)).contDiff.lipschitzWith_of_hasCompactSupport
    (bump (E := E)).hasCompactSupport (show (↑(1 : ℕ∞) : WithTop ℕ∞) ≠ 0 by simp)
  refine ⟨C, C.coe_nonneg, fun d y x x' => (hC.norm_sub_le ..).trans_eq ?_⟩
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, mul_assoc]

variable [Axes E ι] {G : Gauge}

lemma bump_sym (x : ℋ E) : G.Sym ⊤ (bump (E := E)) x 1 1 := by
  by_cases h : Ev (x ∈ tsupport (bump (E := E)))
  · exact (Gauge.Safe.of_compact (bump (E := E)).hasCompactSupport h).sym
      (fun _ _ => (bump (E := E)).contDiff.contDiffAt)
  · exact Gauge.Sym.zero.congr ((Ev.not_iff.mpr h).mono fun hh =>
      notMem_tsupport_iff_eventuallyEq.mp hh)

variable [Fintype ι]

include ι in
public lemma envelope_along {F κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Axes F κ] {d : ℋ ℝ} (L : F →L[ℝ] E) (y : ℋ E) (x : ℋ F) {c : ℋ (κ → ℝ)}
    (hd : ∀ i, G.Dom d⁻¹ (c i)) :
    G.Sym ⊤ (fun z => envelope d y (L z)) x c 1 := by
  have h : G.Drift ⊤ (fun z => d⁻¹ • L z) x c 1 := by
    refine Gauge.Drift.of_linear (d⁻¹ • L) (fun i => ?_)
    change G.Dom (d⁻¹ • L (axis F i)) _
    dominance only [hd i]
  have h' : G.Drift ⊤ (fun z => d⁻¹ • (L z - y)) x c 1 := by
    simp only [smul_sub]
    exact h.sub (.const _)
  exact (bump_sym _).comp h'.fits_one

public lemma envelope_sym {d : ℋ ℝ} (y x : ℋ E) {c : ℋ (ι → ℝ)}
    (hd : ∀ i, G.Dom d⁻¹ (c i)) :
    G.Sym ⊤ (envelope d y) x c 1 := envelope_along (.id ℝ E) y x hd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
