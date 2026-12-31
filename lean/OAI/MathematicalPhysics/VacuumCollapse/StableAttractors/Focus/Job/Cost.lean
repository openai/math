module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

/-!
# Costs on the whole wedge

Bounds for `Job.ρ` (depth extended from the strip by one) and
`Job.cost` (derivative costs extended in the same way). None of
these require membership in the wedge proper. In particular:

* off the axis, all costs lie between one and inverse depth;
* locally off the axis, the depth is comparable to one.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

set_option autoImplicit false

open Set Veil Wedge

variable {c : Source.Config} (j : Job c)

lemma cost_rpow (x : Pt) (i : Fin 4) :
    j.cost x i = j.ρ x ^ (-X.cons 0 (wt j.D.b) i) := by
  unfold cost ρ
  split
  · exact j.D.cost_rpow x i
  · rw [Real.one_rpow]; rfl

lemma cost_zero (x : Pt) : j.cost x 0 = 1 := by
  simp [j.cost_rpow]

lemma cost_succ (x : Pt) (i : Fin 3) :
    j.cost x i.succ = j.ρ x ^ (-wt j.D.b i) := by
  rw [j.cost_rpow, X.cons_succ]

variable (hd : j.D.Sound) {x : Pt}
include hd

lemma ρ_bound (x : Pt) : j.ρ x ∈ Icc 0 1 := by
  unfold ρ
  split
  · next hs => exact ⟨hd.ρ_nonneg x, (hd.strip_ρ_lt hs).le⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma ρ_mem (hx : x ∈ j.D.punct) : j.ρ x ∈ Ioc 0 1 := by
  unfold ρ
  split
  · next hs => exact Ioo_subset_Ioc_self (hd.strip_ρ hs hx)
  · exact ⟨zero_lt_one, le_rfl⟩

lemma cost_mem (hx : x ∈ j.D.punct) (i : Fin 4) :
    j.cost x i ∈ Icc 1 (j.ρ x)⁻¹ := by
  unfold cost ρ
  split
  · next hs => exact hd.cost_mem (Ioo_subset_Ioc_self (hd.strip_ρ hs hx)) i
  · simp

variable {y : ℋ Pt} {G : Gauge}

lemma ρ_cv (hx : x ∈ j.D.punct) (hy : Cv y x) :
    ∃ b > 0, Cv (j.ρ y) b := by
  by_cases hs : Ev (y ∈ j.D.strip)
  · have hb := hd.strip_ρ (hy.mem_closed hd.isClosed_strip hs) hx
    exact ⟨_, hb.1, (hy.post hd.ρ_reg.continuous.continuousAt).congr_ev
      (hs.mono fun h => (ite_eq_left h).symm)⟩
  · exact ⟨1, zero_lt_one, Cv.congr_ev (x := 1) tendsto_const_nhds
      ((Ev.not_iff.mpr hs).mono fun h => (ite_eq_right h).symm)⟩

lemma ρ_local (hx : x ∈ j.D.punct) (hy : Cv y x) (a : ℝ) :
    G.Dom (j.ρ y ^ a) 1 := by
  obtain ⟨b, hb, hc⟩ := j.ρ_cv hd hx hy
  exact (hc.post (continuousAt_id.rpow_const (.inl hb.ne'))).dom.of_ordinary

lemma cost_local (hx : x ∈ j.D.punct) (hy : Cv y x) (i : Fin 4) :
    G.Dom (j.cost y i) 1 := by
  simp_rw [j.cost_rpow]
  exact j.ρ_local hd hx hy _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job
