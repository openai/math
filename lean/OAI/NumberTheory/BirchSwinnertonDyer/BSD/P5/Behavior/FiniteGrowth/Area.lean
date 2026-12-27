module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Genus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Products


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {ρ q : ℝ} {J : Polynomial ℂ}

private lemma area_inv_aux (w : ℂ) (hR : 0 < R) :
    (∫ z in closedBall (0:ℂ) R, ‖z-w‖⁻¹) ≤
      16*π*R^2 / max R ‖w‖ := by
  rcases le_or_gt ‖w‖ (2*R) with near|far
  · calc
      _ ≤ ∫ z in closedBall (0:ℂ) (2*R), ‖z-w‖⁻¹ := by
        apply setIntegral_mono_set
          ((local_dist_inv w).integrableOn_isCompact (isCompact_closedBall ..))
          (Eventually.of_forall fun _ => by positivity)
        exact Eventually.of_forall (closedBall_subset_closedBall (by linarith))
      _ ≤ 4*π*(2*R) := dist_inv_area (by simpa) (by positivity)
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity)]
        calc
          _ ≤ 4*π*(2*R)*(2*R) := by gcongr; exact max_le (by linarith) near
          _ = _ := by ring
  have hw : 0 < ‖w‖ := by linarith
  calc
    _ ≤ ∫ _z in closedBall (0:ℂ) R, (‖w‖/2)⁻¹ := by
      refine setIntegral_mono_on ((local_dist_inv w).integrableOn_isCompact
        (isCompact_closedBall ..))
        (integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne)
        measurableSet_closedBall fun z hz => ?_
      gcongr
      exact dist_far far (by simpa using hz)
    _ ≤ _ := by
      rw [polar_const hR, max_eq_right (by linarith), inv_div]
      field_simp
      norm_num

private lemma area_d (P : ℂ → ℝ) (w : ℂ) (hR : 0 < R)
    (hl : k ≤ q) (hu : q ≤ k+1) :
    (∫ z in closedBall (0:ℂ) R, ‖dTerm (residue P) k w z‖) ≤
      invWeight P q w * (16*π*R^(q+1)) := by
  by_cases he : w = 0
  · subst w
    simpa [d_zero] using mul_nonneg (invWeight_nonneg P q 0)
      (show 0 ≤ 16*π*R^(q+1) by positivity)
  have hw := norm_pos_iff.mpr he
  let C := |residue P w| * R^k / ‖w‖^k
  have hc : 0 ≤ C := by unfold C; positivity
  have mix : ‖w‖^(q-k) * R^(k+1-q) ≤ max R ‖w‖ := by
    calc
      _ ≤ max R ‖w‖^(q-k) * max R ‖w‖^(k+1-q) := by
        gcongr <;> simp [*]
      _ = _ := by rw [← rpow_add (by positivity), show q-k+(k+1-q) = 1 by ring, rpow_one]
  calc
    _ ≤ ∫ z in closedBall (0:ℂ) R, C * ‖z-w‖⁻¹ := by
      refine setIntegral_mono_on
        ((local_d _ k w).integrableOn_isCompact (isCompact_closedBall ..)).norm
        (((local_dist_inv w).integrableOn_isCompact (isCompact_closedBall ..)).const_mul C)
        measurableSet_closedBall fun z hz => ?_
      rw [norm_d he]
      unfold C
      gcongr; simpa using hz
    _ ≤ C * (16*π*R^2 / max R ‖w‖) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (area_inv_aux w hR) hc
    _ ≤ C * (16*π*R^2 / (‖w‖^(q-k) * R^(k+1-q))) := by gcongr
    _ = _ := by
      rw [rpow_sub hw, rpow_sub hR, rpow_add_one hR.ne', rpow_add_one hR.ne',
        rpow_natCast, rpow_natCast, invWeight]
      unfold C
      field_simp

private lemma clamp {μ : Measure ℂ} {f : ℂ → ℝ} {g : ℝ → ℂ → ℝ} {B : ℝ}
    (hf : Integrable f μ) (nf : ∀ z, 0 ≤ f z)
    (hg : ∀ r, Integrable (g r) μ) (ng : ∀ r z, 0 ≤ g r z)
    (hb : ∀ r, ∫ z, g r z ∂μ ≤ B)
    (ht : ∀ᵐ z ∂μ, f z ≠ 0 → ∃ t, f z ≤ t ∧ Tendsto (fun r => g r z) atTop (𝓝 t)) :
    ∫ z, f z ∂μ ≤ B := by
  have hi (r : ℝ) : Integrable (fun z => min (f z) (g r z)) μ := hf.inf (hg r)
  refine le_of_tendsto (tendsto_integral_filter_of_dominated_convergence
    (l := atTop) f (Eventually.of_forall fun r => (hi r).1) ?_ hf ?_)
    (Eventually.of_forall fun r => (integral_mono (hi r) (hg r) (fun _ => min_le_right ..)).trans
      (hb r))
  · refine Eventually.of_forall fun r => Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (le_min (nf z) (ng r z))]
    exact min_le_left ..
  · filter_upwards [ht] with z hz
    by_cases he : f z = 0
    · simp [he, ng]
    obtain ⟨t,le,ht⟩ := hz he
    simpa [min_eq_left le] using (tendsto_const_nhds (x := f z)).min ht

open Polynomial in
private lemma base_bound (c : ℂ) (hd : J.natDegree ≤ k) (hl : k ≤ q) :
    ∃ C ≥ 0, ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R → z ≠ 0 →
      ‖(derivative J).eval z + c/z‖ ≤ C*R^q*‖z‖⁻¹ := by
  have hd' : (X * derivative J + C c).natDegree ≤ k := by
    refine natDegree_add_le_of_degree_le ?_ (by simp)
    by_cases he : derivative J = 0
    · simp [he]
    have := mt derivative_eq_zero.mpr he
    apply natDegree_mul_le.trans
    rw [natDegree_X, natDegree_derivative]
    omega
  obtain ⟨C,hc,hC⟩ := poly_growth hd'
  refine ⟨C,hc, fun R hR z hz ne => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← norm_mul,
    mul_add, mul_div_cancel₀ _ ne]
  have hb := hC R hR z hz
  rw [eval_add, eval_mul, eval_X, eval_C, ← rpow_natCast] at hb
  exact hb.trans (by gcongr)

include h

lemma area (hf : Factorizes (regular P) (residue P) (Q P) k)
    (hl : k ≤ q) (hu : q ≤ k+1) (hs : Summable (invWeight P q)) :
    (fun R => ∫ z in closedBall (0:ℂ) R, ‖Q P z‖) =O[atTop] fun R => R^(q+1) := by
  obtain ⟨-,hn,J,-,hd,-,-,e⟩ := hf
  obtain ⟨C,hc,hC⟩ := base_bound (residue P 0) hd hl
  let M := ∑' w, invWeight P q w
  refine isBigO_iff.mpr ⟨4*π*C + 16*π*M, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hp : 0 < R := by linarith
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  let base (z : ℂ) := C*R^q*‖z-0‖⁻¹
  let row w z := ‖dTerm (residue P) k w z‖
  let μ := volume.restrict (closedBall (0:ℂ) R)
  have ib : Integrable base μ := ((local_dist_inv 0).integrableOn_isCompact
    (isCompact_closedBall ..)).const_mul _
  have iw w : Integrable (row w) μ :=
    ((local_d _ _ w).integrableOn_isCompact (isCompact_closedBall ..)).norm
  have isum (r) := integrable_finsetSum (h.atoms r) (fun w _ => iw w)
  refine clamp (g := fun r z => base z + ∑ w ∈ h.atoms r, row w z)
    (h.Q_local.integrableOn_isCompact (isCompact_closedBall ..)).norm
    (fun _ => norm_nonneg _) (fun r => ib.add (isum r)) ?_ ?_ ?_
  · intro r z; unfold base row; positivity
  · intro r
    rw [integral_add ib (isum r), integral_finsetSum _ (fun w _ => iw w), add_mul]
    apply add_le_add
    · unfold base
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (dist_inv_area (mem_closedBall_self hp.le) hp)
        (by positivity)).trans
      rw [rpow_add_one hp.ne']; exact le_of_eq (by ring)
    · apply (Finset.sum_le_sum fun w _ => area_d P w hp hl hu).trans
      rw [← Finset.sum_mul]
      apply (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun _ _ => invWeight_nonneg ..))
        (by positivity)).trans
      unfold M; exact le_of_eq (by ring)
  · have hae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae hae] with z hz ne hq
    have hz' : ‖z‖ ≤ R := by simpa using hz
    have hr : residue P z = 0 := by
      by_contra nz; exact hq (by rw [Q_of_ne nz, norm_zero])
    have summ := (single hn hr).norm
    refine ⟨_, ?_, (h.radial_tsum summ (fun w hw => by simp [zero_d hw])).const_add (base z)⟩
    unfold base
    rw [e z hr, sub_zero]
    exact (norm_add_le ..).trans (add_le_add (hC R hR z hz' ne) (norm_tsum_le_tsum_norm summ))

lemma slope (g : Calm P) (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) :
    AtSlope (regular P) (residue P) (Q P) ρ := by
  have hk := Nat.lt_floor_add_one ρ
  have hf := h.factorizes g hr hs hk
  refine ⟨fun _ => h.moment hr hs, fun q hq => ?_, hf⟩
  have lo := lt_min hq hk
  apply (h.area hf ((Nat.floor_le hr).trans lo.le) (min_le_right ..)
    (h.moment hr hs lo)).trans
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hp : 0 < R := by linarith
  rw [one_mul,Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  exact min_le_left ..

lemma radial (g : Calm P) (ρ : ℝ) (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) :
    h.Radial ⌊ρ⌋₊ := by
  have hk := Nat.lt_floor_add_one ρ
  obtain ⟨hn,-,J,hJ,hd,-⟩ := h.factorizes g hr hs hk
  refine ⟨h.moment hr hs hk, J, hd, fun z hz => ?_⟩
  rw [centered, sub_zero, hJ.2 z hz]
  ring_nf
  exact h.radial_tsum (single hn hz) (fun w hw => by simp [zero_log hw])

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
