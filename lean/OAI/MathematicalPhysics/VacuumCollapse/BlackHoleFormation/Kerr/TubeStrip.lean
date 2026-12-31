module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Measure
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slab

/-!
# Volume measures on time strips
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Gauge Filter Set MeasureTheory

public theorem measurableSet_slab {T : ℝ} {k : ℕ} : MeasurableSet (slab T k) :=
  measurableSet_Icc

public theorem measurableSet_strip {T : ℝ} {k : ℕ} :
    MeasurableSet {z : V 4 | z 0 ∈ slab T k} :=
  (measurable_pi_apply _) measurableSet_slab

namespace Tube
variable (u : Tube) {T : ℝ} {k : ℕ}

@[expose] public def strip (T : ℝ) (k : ℕ) : Measure (V 4) :=
  (u.bulk T).restrict {z | z 0 ∈ slab T k}

public lemma strip_le : u.strip T k ≤ u.bulk T := Measure.restrict_le_self

public instance : IsFiniteMeasure (u.strip T k) := by
  unfold strip
  infer_instance

public lemma ae_strip : ∀ᵐ z ∂u.strip T k, z 0 ∈ slab T k :=
  ae_restrict_mem measurableSet_strip

public lemma strip_zero (h : current T < k) : u.strip T k = 0 := by
  have hk := tick_mono (show current T + 1 ≤ k from h)
  rw [tick_succ] at hk
  have hs : slab T k = ∅ :=
    not_nonempty_iff_eq_empty.mp (slab_nonempty.not.mpr
      (not_le.mpr ((lt_tick_current_succ T).trans_le hk)))
  simp [strip, hs]

public lemma sum_strip :
    ∑ k ∈ Finset.Iic (current T), u.strip T k = u.bulk T := by
  ext s hs
  simp only [Measure.finsetSum_apply, strip, Measure.restrict_apply hs]
  rw [← measure_biUnion_finset₀ _ (fun _ _ => (hs.inter measurableSet_strip).nullMeasurableSet)]
  · apply measure_congr
    filter_upwards [u.ae_bulk] with z hz
    apply propext
    refine mem_iUnion₂.trans ?_
    exact ⟨fun ⟨_,_,h⟩ => h.1, fun h =>
      ⟨_, Finset.mem_Iic.mpr (Nat.floor_mono (by gcongr; exact hz.1.2)), h, mem_slab_current hz.1⟩⟩
  · have hd (j k : ℕ) (h : j < k) :
        AEDisjoint (u.bulk T) (s ∩ {z | z 0 ∈ slab T j}) (s ∩ {z | z 0 ∈ slab T k}) := by
      have he : volume {z : V 4 | z 0 = tick k} = 0 :=
        Measure.pi_hyperplane (fun _ => volume) _ _
      exact measure_mono_null
        (fun z hz => ((le_min_iff.mp hz.1.2.2).1.trans
          (tick_mono (show j+1 ≤ k from h))).antisymm hz.2.2.1)
        (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq he))
    exact fun j _ k _ h => (lt_or_gt_of_ne h).elim (hd j k) (fun h => (hd k j h).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

private lemma slice_strip (t : ℝ) :
    (∫ z, {z : V 4 | z 0 ∈ slab T k}.indicator f z ∂u.slice t) =
      (slab T k).indicator (fun t => ∫ z, f z ∂u.slice t) t := by
  by_cases ht : t ∈ slab T k
  · rw [indicator_of_mem ht]
    exact integral_congr_ae (u.ae_slice.mono fun z hz =>
      by simp [hz.1, ht])
  · rw [indicator_of_notMem ht, ← integral_zero (V 4) E]
    exact integral_congr_ae (u.ae_slice.mono fun z hz =>
      by simp [hz.1, ht])

public lemma integral_strip (hf : Integrable f (u.strip T k)) :
    ∫ z, f z ∂u.strip T k = ∫ t in slab T k, ∫ z, f z ∂u.slice t := by
  have hi := (integrable_indicator_iff measurableSet_strip).mpr hf
  rw [strip, ← integral_indicator measurableSet_strip, u.integral_bulk hi]
  simp_rw [u.slice_strip, integral_indicator measurableSet_slab,
    Measure.restrict_restrict measurableSet_slab, inter_eq_self_of_subset_left slab_subset]

public lemma integrable_strip_slice (hf : Integrable f (u.strip T k)) :
    IntegrableOn (fun t => ∫ z, f z ∂u.slice t) (slab T k) := by
  have hi := u.integrable_integral_slice ((integrable_indicator_iff measurableSet_strip).mpr hf)
  simpa only [IntegrableOn, u.slice_strip, integrable_indicator_iff measurableSet_slab,
    Measure.restrict_restrict measurableSet_slab, inter_eq_self_of_subset_left slab_subset] using hi

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.volume_slab :
    volume.real (slab T k) ≤ 32 := by
  rw [slab, Real.volume_real_Icc, tick_succ, max_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (min_le_left _ _), by norm_num⟩

public lemma exists_integral_slice_ge {f : V 4 → ℝ} (hf : Integrable f (u.strip T k))
    (hp : 0 < ∫ z, f z ∂u.strip T k) :
    ∃ t ∈ slab T k, ∫ z, f z ∂u.strip T k ≤ 64 * ∫ z, f z ∂u.slice t := by
  by_contra! h
  set a := ∫ z, f z ∂u.strip T k
  have ha : a ≤ volume.real (slab T k) * (a/64) := by
    let : IsFiniteMeasure (volume.restrict (slab T k)) := by unfold slab; infer_instance
    refine (u.integral_strip hf).trans_le ?_
    simpa only [setIntegral_const, smul_eq_mul] using
      integral_mono_ae (u.integrable_strip_slice hf) (integrable_const (a/64))
        ((ae_restrict_mem measurableSet_slab).mono fun t ht =>
          (le_div_iff₀' (by norm_num : (0:ℝ)<64)).mpr (h t ht).le)
  exact (ha.trans (mul_le_mul_of_nonneg_right volume_slab (div_nonneg hp.le (by norm_num)))).not_gt
    (by linarith only [hp])

public lemma Good.strip_vol {u : Tube} (h : u.Good T) :
    (u.strip T k).real univ ≤ 64 * capVol := by
  by_cases hp : 0 < (u.strip T k).real univ
  · obtain ⟨t,ht,e⟩ := u.exists_integral_slice_ge (T := T) (k := k)
      (integrable_const 1) (by simpa using hp)
    simpa using e.trans (by simpa using (h.mono (slab_subset ht)).slice_vol)
  exact (le_of_not_gt hp).trans (by unfold capVol; positivity)

public lemma ae_strip_current : ∀ᵐ z ∂u.strip T k, current (z 0) = k := by
  have hn : ∀ᵐ z : V 4 ∂volume, z 0 ≠ tick (k+1) := by
    rw [ae_iff]
    simpa using! Measure.pi_hyperplane (α := fun _ : Fin 4 => ℝ) (fun _ => volume) 0 (tick (k+1))
  filter_upwards [u.ae_strip,
    hn.filter_mono (ae_mono (u.strip_le.trans Measure.restrict_le_self))] with z hz hn
  apply Nat.eq_of_le_of_lt_succ
  · apply tick_strictMono.le_iff_le.mp
    by_contra! h
    exact (lt_tick_current_succ (z 0)).not_ge (by
      rw [← tick_succ]; exact (tick_mono (tick_strictMono.lt_iff_lt.mp h)).trans hz.1)
  exact tick_strictMono.lt_iff_lt.mp ((tick_current_le (slab_subset hz).1).trans_lt
    ((le_min_iff.mp hz.2).1.lt_of_ne hn))

end Tube

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
