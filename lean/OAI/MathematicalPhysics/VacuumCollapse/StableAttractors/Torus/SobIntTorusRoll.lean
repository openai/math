module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra

-- internal

/-!
# Integer bounds for periodization
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Real

variable {d : ℕ} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma roll_memH [CompleteSpace E] (n : ℕ) {K s : Set (X d)}
    (hK : Bornology.IsBounded K) (hs : Bornology.IsBounded s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, MemH n f univ → Function.support f ⊆ K →
      MemH n (roll f) s ∧ hNorm n (roll f) s ≤ C * hNorm n f univ := /-impl-/ by
  obtain ⟨t, ht⟩ := roll_local_finset (E := E) hK hs
  refine ⟨t.card, Nat.cast_nonneg _, ?_⟩
  intro f hf hb
  let g := fun k x => f (x + step k)
  have he : (∑ k ∈ t, g k) =ᵐ[volIn s] roll f := by
    apply ae_volIn_of_eqOn
    intro x hx
    rw [Finset.sum_apply, ht hb x hx]
  have hm (k) : MapsTo (fun x => (1 : ℝ) • x + step k) (interior s) univ :=
    fun _ _ => mem_univ _
  have hg (k) (_ : k ∈ t) : MemH n (g k) s := by
    simpa only [one_smul] using hf.affine one_ne_zero (hm k)
  have hn (k) (_ : k ∈ t) : hNorm n (g k) s ≤ hNorm n f univ := by
    simpa using hf.norm_affine one_ne_zero (hm k)
  refine ⟨(memH_sum hg).congr he, ?_⟩
  rw [← (memH_sum hg).norm_congr he]
  exact (hNorm_sum_le hg).trans ((Finset.sum_le_sum hn).trans (by simp))

-- begin internal

private lemma roll_cost [CompleteSpace E] (n : ℕ) {K : Set (X d)} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, MemH n f univ → Function.support f ⊆ K →
      MemH n (roll f) (Metric.ball 0 (2 * π)) ∧
      writeCost d n * hNorm n (roll f) (cube d) ≤ C * hNorm n f univ := by
  obtain ⟨_, _, hb⟩ := roll_memH E n hK (s := Metric.ball 0 (2 * π)) Metric.isBounded_ball
  obtain ⟨C, hC, hc⟩ := roll_memH E n hK (isBounded_cube d)
  refine ⟨_, mul_nonneg (writeCost_nonneg d n) hC, fun f hf hs => ⟨(hb hf hs).1, ?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc hf hs).2 (writeCost_nonneg ..)

-- end internal

lemma roll_bd_fc (n : ℕ) {K : Set (X d)} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → ℂ⦄, MemH n f univ → Function.support f ⊆ K →
      (tor d).Bd n (fc (roll f)) (C * hNorm n f univ) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := roll_cost ℂ n hK
  refine ⟨C, hC, fun f hf hb => ?_⟩
  obtain ⟨hm, hn⟩ := h hf hb
  exact (hm.bd_fc (per_roll f)).mono hn

lemma roll_hOn [FiniteDimensional ℝ E] (n : ℕ) {K : Set (X d)}
    (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, HOn n f univ → Function.support f ⊆ K →
      Bd n (roll f) (C * hNorm n f univ) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := roll_cost E n hK
  refine ⟨C, hC, fun f hf hb => ?_⟩
  have ht : HasCompactSupport f := (hK.subset hb).isCompact_closure
  have hc := continuous_roll ht (continuousOn_univ.mp hf.continuousOn)
  obtain ⟨hm, hn⟩ := h hf.mem hb
  have hh := HOn.torus ⟨hm, hc.continuousOn⟩ (per_roll f)
  exact ⟨hh, hh.hnorm_le.trans hn⟩

/-! ## Periodization with cutoff -/

variable {E} {p : X d} {χ : X d → ℝ}
open Metric

omit [NormedSpace ℝ E] in
theorem roll_eqOn_ball {f : X d → E} (hs : Function.support f ⊆ ball p π) :
    EqOn (roll f) f (ball p π) := /-impl-/ by
  have h y (hy : y ∈ ball p π) : y - p ∈ cube d :=
    mem_cube_of_lt (by rwa [← dist_eq_norm])
  have e : Function.support (fun x => f (x+p)) ⊆ cube d := fun x hx => by
    simpa using h (x+p) (hs hx)
  intro x hx
  simpa [roll_translate] using roll_eqOn_cube e (h _ hx)

theorem roll_cutoff_eq (hs : Function.support χ ⊆ ball p π)
    (f : X d → E) {x} (hx : χ x = 1) : roll (χ • f) x = f x := /-impl-/ by
  rw [roll_eqOn_ball ((Function.support_smul_subset_left ..).trans hs)
    (hs (hx.trans_ne one_ne_zero)), Pi.smul_apply', hx, one_smul]

variable (E) [FiniteDimensional ℝ E] {n : ℕ} {s : Set (X d)}
variable (hc : ContDiff ℝ n χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ interior s)
include hc hk hs

theorem cutoff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, HOn n f s →
      HOn n (χ • f) univ ∧ hNorm n (χ • f) univ ≤ C * hNorm n f s := /-impl-/ by
  obtain ⟨C, hC, h⟩ := MemH.cutoff_bound E hc hk hs
  refine ⟨C, hC, fun f hf => ⟨⟨(h hf.mem).1, ?_⟩, (h hf.mem).2⟩⟩
  have sub := (tsupport_smul_subset_left χ f).trans hs
  have cont := hc.continuous.continuousOn.smul hf.continuousOn
  exact (continuous_of_tsupport fun _ hx =>
    cont.continuousAt (mem_interior_iff_mem_nhds.mp (sub hx))).continuousOn

theorem roll_cutoff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, HOn n f s →
      Bd n (roll (χ • f)) (C * hNorm n f s) := /-impl-/ by
  obtain ⟨_, hA, h⟩ := cutoff_bound E hc hk hs
  obtain ⟨_, hB, r⟩ := roll_hOn E n hk.isBounded
  refine ⟨_, mul_nonneg hB hA, fun f hf => ?_⟩
  rw [mul_assoc]
  have b := r (h hf).1 ((Function.support_smul_subset_left ..).trans (subset_tsupport _))
  exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_left (h hf).2 hB)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
