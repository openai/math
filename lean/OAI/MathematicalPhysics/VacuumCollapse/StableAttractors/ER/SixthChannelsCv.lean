module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

/-!
# Convergence of feedback

Channel lists are fixed; pass convergence through the feedback
(cf. the compactness argument in
`Sixth.Outer.Seal`).

Under jet convergence of inputs on the sensor set (even to order zero
only), we have jet convergence through the output regularity. Indeed
readings converge by compact support and the sensor mass bound. For
**local** estimates of convergence at an output point we need only
the sensors attached to actuators whose support contains that limiting
point; this only requires input convergence on the corresponding
delayed sampling region. In the repeated case one shifts to the base
block; given convergence of test points, the shift may be taken fixed
on an ultrafilter set, and we use the base block formula for output
germs up to and including both seams.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Set Topology

variable {ι E : Type} [Fintype ι]
variable {k : ℕ∞} {u : ℋ (X 4 → ι → ℝ)} {v : X 4 → ι → ℝ}

theorem Channel.cv_read {c : Channel ι E} (hc : Continuous c.sensor)
    (hs : HasCompactSupport c.sensor)
    (h : ∀ y : ℋ (X 4), Ev (y ∈ tsupport c.sensor) → ∀ z ∈ tsupport c.sensor,
      Cv y z → CvJet k u y v z) : Cv (c.read u) (c.read v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (c.mass + 1)
  have hp : 0 < c.mass + 1 := add_pos_of_nonneg_of_pos c.mass_nonneg zero_lt_one
  have hδ : 0 < δ := div_pos hε hp
  have hv (z) (hz : z ∈ tsupport c.sensor) : ContinuousAt v z :=
    (h z (Ev.all hz) z hz cv_const).reg.continuousAt
  have hy : Ev (∀ y ∈ tsupport c.sensor, ContinuousAt u y ∧ ‖(u - v) y‖ ≤ δ) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
    obtain ⟨z, hz, hcv⟩ := exists_cv_mem hs hy
    have hh := h y hy z hz hcv
    refine hh.uc.continuous.and ?_
    have : Cv ((u - v) y) 0 := by
      rw [← sub_self (v z)]
      exact hh.val.sub (hcv.post (hv z hz))
    exact (this.ev (Metric.ball_mem_nhds _ hδ)).mono fun h =>
      le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using h)
  change Ev (dist (c.read u) (c.read v) < ε)
  evt [hy]
  have hi := c.integrable_test hc hs (fun _ hz => (hv _ hz).continuousWithinAt)
  have hi' := c.integrable_test hc hs (fun _ hz => (hy _ hz).1.continuousWithinAt)
  rw [dist_eq_norm, ← c.read_sub hi' hi]
  refine (c.norm_read_le hc hs (fun _ hz => (hy _ hz).2)).trans_lt ?_
  calc
    c.mass * δ < (c.mass + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ _ (ne_of_gt hp)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ∞} {cs : List (Channel ι E)} {W} {d}
variable {x : ℋ (X 4)} {z : X 4}

theorem ChannelsOn.cvJet_local (h : ChannelsOn j W d cs) (hx : Cv x z)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ sampleSet W d z) → ∀ w ∈ sampleSet W d z,
      Cv y w → CvJet k u y v w) :
    CvJet j (response cs u) x (response cs v) z := by
  simp only [response_sum, Finset.sum_fn]
  refine CvJet.sum _ fun i _ => ?_
  generalize hc : cs.get i = c
  have hc : c ∈ cs := hc ▸ cs.get_mem i
  by_cases ha : z ∈ tsupport c.act
  · have hread : Cv (c.read u) (c.read v) := by
      apply Channel.cv_read (k := k) (h.sensorCD c hc).continuous (h.sensorCompact c hc)
      intro y hy w hw
      exact hu y (hy.mono fun hy => h.sample hc ha hy) w (h.sample hc ha hw)
    exact (CvJet.const hread).smul (.fixed (h.actCD c hc).contDiffAt hx)
  have ha := notMem_tsupport_iff_eventuallyEq.mp ha
  refine (CvJet.const (a₀ := (0 : E)) cv_const).congr ?_ ?_
  · evt [hx.ev ha.eventually_nhds] with he
    exact he.mono fun _ hy => by simp [hy]
  · exact ha.mono fun _ hy => by simp [hy]

theorem ChannelsOn.cvJet (h : ChannelsOn j W d cs)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ W) → ∀ w ∈ W, Cv y w → CvJet k u y v w)
    (hx : Cv x z) :
    CvJet j (response cs u) x (response cs v) z :=
  h.cvJet_local hx fun y hy w hw => hu y (hy.mono fun h => h.1) w hw.1

theorem cvJet_shift_iff {f : ℋ (X 4 → E)} {g : X 4 → E} (τ : ℝ) :
    CvJet k (shift τ f) x (shift τ g) z ↔
    CvJet k f (x + X.cons τ 0) g (z + X.cons τ 0) := by
  constructor
  · rintro ⟨h, hg, cv⟩
    simp only [UCAt, shift_cAt_iff, pds_shift] at h hg cv
    exact ⟨h, hg, cv⟩
  · rintro ⟨h, hg, cv⟩
    constructor
    · simpa only [UCAt, shift_cAt_iff] using h
    · exact (shift_cAt_iff ..).mpr hg
    · intro w hw
      simp only [pds_shift]
      exact cv w hw

private theorem cv_exists_base (hx : Cv x z) (t : ℝ) {P : ℝ} (hp : 0 < P) :
    ∃ m : ℤ, Ev (x 0 - m*P ∈ Icc t (t+P)) := by
  obtain ⟨m, y, hy, rfl⟩ := exists_base t hp z
  have : Ev (x 0 - m*P ∈ Ioo (t-P) (t+P)) := by
    have cv := (hx.post (continuous_apply 0).continuousAt).sub_const ((m : ℝ) * P)
    rw [tick_time, add_sub_cancel_right] at cv
    exact cv.eventually (Ioo_mem_nhds ((sub_lt_self _ hp).trans_le hy.1) hy.2)
  by_cases hlo : Ev (t ≤ x 0 - m*P)
  · refine ⟨m, ?_⟩
    evt [hlo, this]
    exact ⟨hlo, this.2.le⟩
  refine ⟨m - 1, ?_⟩
  evt [Ev.not_iff.mpr hlo, this] with hlo h
  rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_sub_eq_add_sub]
  constructor <;> linarith only [hlo, h.1]

theorem RepeatOn.cvJet_local {t P} (h : RepeatOn j W d t P cs) (hx : Cv x z)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ repeatSample P W d z) → ∀ w ∈ repeatSample P W d z,
      Cv y w → CvJet k u y v w) :
    CvJet j (responseRep t P cs u) x (responseRep t P cs v) z := by
  obtain ⟨m, hm⟩ := cv_exists_base hx t h.pos
  let e := X.cons ((m : ℝ) * P) (0 : X 3)
  have hz : (z - e) 0 ∈ Icc t (t+P) :=
    isClosed_Icc.mem_of_tendsto
      ((hx.post (continuous_apply 0).continuousAt).sub_const (e 0)) hm
  suffices CvJet j (responseRep t P cs u) (x - e + e) (responseRep t P cs v) (z - e + e) by
    simpa only [sub_add_cancel] using this
  apply (cvJet_shift_iff ((m : ℝ) * P)).mp
  simp only [← responseRep_shift cs h.pos]
  have hmap := h.maps_sample m hz
  change MapsTo _ _ (repeatSample _ _ _ (z - e + e)) at hmap
  rw [sub_add_cancel] at hmap
  refine (h.toChannelsOn.cvJet_local (k := k) (hx.sub_const e) ?_).congr
    (hm.mono (fun hm => h.base _ hm)) (h.base _ hz)
  intro y hy w hw hcv
  apply (cvJet_shift_iff _).mpr
  exact hu (y + e) (hy.mono fun hy => hmap hy) (w + e) (hmap hw) (hcv.add_const e)

theorem RepeatOn.cvJet {t P} (h : RepeatOn j W d t P cs)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ repeatSet P W) → ∀ w ∈ repeatSet P W,
      Cv y w → CvJet k u y v w)
    (hx : Cv x z) :
    CvJet j (responseRep t P cs u) x (responseRep t P cs v) z :=
  h.cvJet_local hx fun y hy w hw => hu y (hy.mono fun h => h.1) w hw.1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
