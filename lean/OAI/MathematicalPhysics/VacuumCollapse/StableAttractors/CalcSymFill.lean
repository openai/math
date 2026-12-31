module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Filling in flat symbol bounds across a slice
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Filter Topology Gauge
open scoped Accelerate FastAdditive

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- begin internal

omit [Axes E ι] [Fintype ι] in
private lemma flat_deriv {f : ℋ (ℝ × E → F)} {x : E}
    (h : ∀ y : ℋ (ℝ × E), Cv y (0, x) → ordinary.Dom (f y) (y.1 ^ 2))
    {y : ℋ (ℝ × E)} (hy : Cv y (0, x)) (hz : Ev (y.1 = 0)) :
    Ev (HasFDerivAt f (0 : _ →L[ℝ] F) y) := by
  -- The large hyperreal Cur.n is a convenient common constant in the
  -- quadratic bound. Spill to get a neighborhood with such a bound.
  have hb : Ev (∀ᶠ z in 𝓝 y, ‖f z‖ ≤ Cur.n * z.1 ^ 2) := by
    refine Spillover.germ (fun z hc => ?_) hy
    obtain ⟨L, hl⟩ := h z hc
    evt [hl, (tendsto_natCast_atTop_atTop.comp follows_n).eventually (eventually_ge_atTop L)]
      with hl hr
    simpa using hl.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  evt [hz, hb]
  have hy0 : f y = 0 := by simpa [hz] using hb.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC : Tendsto (fun z : ℝ × E => Cur.n * ‖z.1‖) (𝓝 y) (𝓝 0) := by
    simpa [hz] using (continuousAt_fst (p := y)).tendsto.norm.const_mul (Cur.n : ℝ)
  filter_upwards [hb, hC.eventually (ge_mem_nhds hc)] with z hz' hc'
  rw [hy0, zero_apply, sub_zero, sub_zero]
  refine hz'.trans ?_
  rw [← sq_abs, sq, ← mul_assoc]
  exact mul_le_mul hc' (by simpa [hz] using norm_fst_le (z-y)) (abs_nonneg _) hc.le

-- end internal

/-- Removable singularity on the time-zero slice. If a function vanishes
on the slice and has quadratic decay of all derivatives through order `n`
off the slice, then we have this estimate throughout (including `C^n`
regularity). All hypotheses and conclusion local to a monad. -/
theorem sym_fill {n : ℕ} {x : E} {f : ℋ (ℝ × E → F)}
    (hz : ∀ y : ℋ (ℝ × E), Cv y (0, x) → Ev (y.1 = 0) → Ev (f y = 0))
    (h : ∀ y : ℋ (ℝ × E), Cv y (0, x) → Ev (y.1 ≠ 0) →
      ordinary.Sym n f y 1 (y.1 ^ 2)) {y : ℋ (ℝ × E)} (hy : Cv y (0, x)) :
    ordinary.Sym n f y 1 (y.1 ^ 2) := /-impl-/ by
  have hv (z : ℋ (ℝ × E)) (hc : Cv z (0, x)) : ordinary.Dom (f z) (z.1 ^ 2) := by
    by_cases e : Ev (z.1 = 0)
    · exact Dom.zero.congr ((hz z hc e).mono Eq.symm)
    · exact (h z hc (Ev.not_iff.mpr e)).val
  have hn : Ev (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z ∨ CAt n f z) := by
    refine Spillover.germ (fun z hc => ?_) hy
    by_cases e : Ev (z.1 = 0)
    · exact (flat_deriv hv hc e).mono fun ht => .inl ht.differentiableAt
    · exact ((h z hc (Ev.not_iff.mpr e)).uc n le_rfl).mono Or.inr
  cases n with
  | zero =>
    rw [Nat.cast_zero]
    refine (Drift.build0 (.of_ev ?_)).sym (hv y hy)
    evt [hn]
    refine contDiffAt_zero.mpr ⟨_, hn, ?_⟩
    rintro z (hz | hz) <;> exact hz.continuousAt.continuousWithinAt
  | succ n =>
    have hd (i) : ordinary.Sym n (pd i f) y 1 (y.1 ^ 2) := by
      refine sym_fill (fun z hc e => ?_) (fun z hc e => ?_) hy
      · exact (flat_deriv hv hc e).mono fun h => by rw [pd, h.fderiv, zero_apply]
      · simpa only [Pi.one_apply, mul_one] using
          (h z hc e).pd i (by rw [Nat.cast_succ] : (n : ℕ∞)+1 ≤ _)
    rw [Nat.cast_succ]
    refine (Drift.of_pd_succ (.of_ev ?_) (fun i => by simpa using hd i)).sym (hv y hy)
    evt [hn, eventually_all.mpr (fun i => (hd i).uc n le_rfl)] with hn hd
    exact CAt.succ_of_pd (hn.mono fun _ hz =>
      hz.elim id fun hr => hr.diff (by rw [Nat.cast_succ]; exact le_add_self)) hd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
