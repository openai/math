module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI

/-!
# Elementary strip bounds

The drum `band` is a closed strip between the lower and upper graphs;
`strip` selects the tail depth as its outer cutoff. Inside the band the
radius only vanishes on the axis. In the punctured strip it's strictly
between 0 and 1; all derivative costs lie between 1 and inverse radius.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false

open Set

lemma cost_rpow (D : Drum) (p : X 4) (i : Fin 4) :
    D.cost p i = D.ρ p ^ (-X.cons 0 (wt D.b) i) := by
  cases i using Fin.cases <;> simp [cost]

namespace Sound

variable {D : Drum} (h : D.Sound) {p : X 4}
include h

lemma tail_lt_one : D.tail < 1 := h.tail_small.trans (by norm_num)

lemma axis_mem_strip (τ : ℝ) : D.axis τ ∈ D.strip := by
  simpa [strip, band] using h.tail_pos.le

lemma strip_subset_cove : D.strip ⊆ D.cove D.tail :=
  h.band_subset_cove h.tail_lt_one.le

lemma strip_subset_wedge : D.strip ⊆ D.wedge :=
  h.band_subset_wedge (by linarith only [h.tail_pos])

lemma isClosed_band (a : ℝ) : IsClosed (D.band a) := by
  have ht := D.θ_reg.continuous
  have hv := D.v_reg.continuous
  exact (isClosed_le h.ρ_reg.continuous continuous_const).inter
    ((isClosed_le (h.lo_reg.continuous.comp ht) hv).inter
      (isClosed_le hv (h.hi_reg.continuous.comp ht)))

lemma isClosed_strip : IsClosed D.strip := h.isClosed_band _

lemma band_ρ_pos {a : ℝ} (hb : p ∈ D.band a) (hp : p ∈ D.punct) :
    0 < D.ρ p := by
  refine h.ρ_pos.mpr fun e => ?_
  have hv : D.v p = 0 := by simpa [e] using hb.2
  rw [← D.pt_proj p, hv, e, pt_zero] at hp
  exact hp (X.tail_cons ..)

lemma strip_ρ_lt (hs : p ∈ D.strip) : D.ρ p < 1 := hs.1.trans_lt h.tail_lt_one

lemma strip_ρ (hs : p ∈ D.strip) (hp : p ∈ D.punct) :
    D.ρ p ∈ Ioo 0 1 :=
  ⟨h.band_ρ_pos hs hp, h.strip_ρ_lt hs⟩

lemma cost_mem (hr : D.ρ p ∈ Ioc 0 1) (i : Fin 4) :
    D.cost p i ∈ Icc 1 (D.ρ p)⁻¹ := by
  have hw : X.cons 0 (wt D.b) i ∈ Icc (0 : ℝ) 1 := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [X.cons_succ]; exact Ioc_subset_Icc_self (Weights.wt_mem h.weights i)
  rw [D.cost_rpow, ← Real.rpow_neg_one]
  exact ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr hw.1),
    Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_le_neg hw.2)⟩

end Sound

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
