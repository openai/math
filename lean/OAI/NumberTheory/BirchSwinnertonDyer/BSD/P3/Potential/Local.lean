module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Circ

/-!
# Subharmonic functions on open sets

Definitions; density of finite values; approximate continuity.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


namespace Local

/-- Subharmonic function on an open set, allowing identically `⊥`. -/
structure SH (f : ℂ → EReal) (s : Set ℂ) : Prop where
  isOpen : IsOpen s
  ne_top {z} (hz : z ∈ s) : f z ≠ ⊤
  usc {z} (hz : z ∈ s) : UpperSemicontinuousAt f z
  leMean_circ {z : ℂ} {r : ℝ} (hz : f z ≠ ⊥) (hr : 0 < r) (h : closedBall z r ⊆ s) :
    LeMean (f z).toReal f (circ z r)

/-- Proper: not identically `⊥` on any component. Here given as density. -/
structure Proper (f : ℂ → EReal) (s : Set ℂ) : Prop extends SH f s where
  frequently {z} (hz : z ∈ s) : ∃ᶠ w in 𝓝 z, f w ≠ ⊥

/-- Proper subharmonic function with its Riesz measure. -/
structure Riesz (f : ℂ → EReal) (s : Set ℂ) (μ : Measure ℂ) : Prop extends Proper f s where
  curv : HasCurvature (fun z ↦ (f z).toReal) (.ofMeasure μ) s

variable {f : ℂ → EReal} {s t : Set ℂ} {z : ℂ} {r : ℝ}

namespace SH

lemma mono (hf : SH f s) (ht : IsOpen t) (h : t ⊆ s) : SH f t :=
  ⟨ht, fun hz ↦ hf.ne_top (h hz), fun hz ↦ hf.usc (h hz),
    fun hz hr hr' ↦ hf.leMean_circ hz hr (hr'.trans h)⟩

lemma bounded (hf : SH f s) {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ s) :
    ∃ M : ℝ, ∀ z ∈ K, f z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  have hu : UpperSemicontinuousOn f K :=
    fun _ hz ↦ (hf.usc (h hz)).upperSemicontinuousWithinAt K
  obtain ⟨z, hz, hm⟩ := hu.exists_isMaxOn hne hK
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hf.ne_top (h hz)))
  exact ⟨M, fun _ hw ↦ (hm hw).trans hM.le⟩

lemma extends_usc (hf : SH f s) : ∃ g, UpperSemicontinuous g ∧ EqOn f g s := by
  classical
  refine ⟨fun z ↦ if z ∈ s then f z else ⊤, ?_, fun _ hz ↦ (_root_.ite_eq_left hz).symm⟩
  intro z a ha
  dsimp only at *
  split at ha
  · rename_i hz
    filter_upwards [hf.isOpen.mem_nhds hz, hf.usc hz a ha] with w hw ha'
    rwa [_root_.ite_eq_left hw]
  · exact (ha.not_ge le_top).elim

lemma leMean_area (hf : SH f s) (hz : f z ≠ ⊥) (hr : 0 < r) (h : closedBall z r ⊆ s) :
    LeMean (f z).toReal f (area z r) := by
  obtain ⟨M, hM⟩ := hf.bounded (isCompact_closedBall ..) h
  obtain ⟨g, hg, e⟩ := hf.extends_usc
  refine LeMean.congr (leMean_area_of_circ (M := M) hr hg.measurable
    (fun w hw ↦ (e (h hw)).symm.le.trans (hM w hw)) ?_ ?_)
      ((ae_area z r).mono fun _ hw ↦ (e (h hw)).symm)
  · have hw := mem_closedBall_self (x := z) hr.le
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hf.ne_top (h hw)) hz]
    exact hM z hw
  · intro R hR hR'
    have h' := (closedBall_subset_closedBall hR').trans h
    exact (hf.leMean_circ hz hR h').congr
      ((ae_circ z hR.le).mono fun _ hw ↦ e (h' (sphere_subset_closedBall hw)))

lemma tendsto_ap (hf : SH f s) (hz : z ∈ s) :
    Tendsto f (ap z) (𝓝 (f z)) := by
  obtain ⟨g, hg, e⟩ := hf.extends_usc
  rw [e hz]
  refine (tendsto_ap_of_leMean (hg z) hg.measurable ((e hz).symm ▸ hf.ne_top hz) ?_).congr'
    ((eventually_of_mem (hf.isOpen.mem_nhds hz) fun _ hw ↦ (e hw).symm).filter_mono (ap_le_nhds z))
  rw [← e hz]
  intro h
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hf.isOpen.mem_nhds hz)
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  have h' := (closedBall_subset_closedBall hr.2).trans hb
  exact (hf.leMean_area h hr.1 h').congr ((ae_area z r).mono fun _ hw ↦ e (h' hw))

/-- Every point in the relative closure of the regular set is interior to a
disk with regular center. -/
lemma around (hf : SH f s) (hz : z ∈ s) (h : ∃ᶠ w in 𝓝 z, f w ≠ ⊥) :
    ∃ w r, f w ≠ ⊥ ∧ 0 < r ∧ closedBall w r ⊆ s ∧ z ∈ ball w r := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hf.isOpen.mem_nhds hz)
  obtain ⟨w,hw,hw'⟩ := (h.and_eventually (ball_mem_nhds z (half_pos hr))).exists
  refine ⟨w, r/2, hw, half_pos hr, (closedBall_subset_closedBall' ?_).trans hb, mem_ball'.mpr hw'⟩
  linarith [mem_ball.mp hw']

lemma disk_ae (hf : SH f s) (hz : f z ≠ ⊥) (hr : 0 < r) (h : closedBall z r ⊆ s) :
    ∀ᵐ w, w ∈ ball z r → f w ≠ ⊥ := by
  have ha := (hf.leMean_area hz hr h).ae
  rw [ae_area_eq, ae_restrict_iff' measurableSet_closedBall] at ha
  exact ha.mono fun _ hw hw' ↦ (hw (ball_subset_closedBall hw')).2

lemma on_connected (hf : SH f s) (ht : IsPreconnected t) (hts : t ⊆ s)
    (h : ∃ z ∈ t, f z ≠ ⊥) (hz : z ∈ t) : ∃ᶠ w in 𝓝 z, f w ≠ ⊥ := by
  let u := closure {z | f z ≠ ⊥}
  have hu : IsOpen (s ∩ u) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨ha, ha'⟩
    obtain ⟨b,r,hb,hr,hs,hab⟩ := hf.around ha (mem_closure_iff_frequently.mp ha')
    filter_upwards [hf.isOpen.mem_nhds ha, isOpen_ball.mem_nhds hab] with w hw hw'
    refine ⟨hw, mem_closure_iff_frequently.mpr (Frequently.filter_mono
      (Eventually.frequently ?_) (ap_le_nhds w))⟩
    exact Eventually.mp (ap_le_nhds w (isOpen_ball.mem_nhds hw'))
      ((hf.disk_ae hb hr hs).filter_mono (ap_le_ae w))
  obtain ⟨a, ha, ha'⟩ := h
  have hi : (t ∩ (s ∩ u)).Nonempty := ⟨a, ha, hts ha, subset_closure ha'⟩
  have hu' : closure (s ∩ u) ⊆ u :=
    closure_minimal inter_subset_right isClosed_closure
  exact mem_closure_iff_frequently.mp (ht.subset_of_closure_inter_subset hu hi
    (fun _ h ↦ ⟨hts h.2, hu' h.1⟩) hz).2

lemma proper (hf : SH f s) (hs : IsPreconnected s) (h : ∃ z ∈ s, f z ≠ ⊥) :
    Proper f s :=
  ⟨hf, hf.on_connected hs (Subset.refl _) h⟩

end SH

namespace Proper

lemma mono (hf : Proper f s) (ht : IsOpen t) (h : t ⊆ s) : Proper f t :=
  ⟨hf.toSH.mono ht h, fun hw ↦ hf.frequently (h hw)⟩

lemma locallyIntegrableOn (hf : Proper f s) :
    LocallyIntegrableOn (fun z ↦ (f z).toReal) s := by
  intro z hz
  obtain ⟨w,r,hw,hr,hs,hzw⟩ := hf.around hz (hf.frequently hz)
  refine ⟨closedBall w r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hzw), ?_⟩
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne)
    (ENNReal.inv_ne_top.mpr (measure_closedBall_pos volume w hr).ne')).mp
      (hf.leMean_area hw hr hs).integrable

lemma ae_ne_bot (hf : Proper f s) : ∀ᵐ z, z ∈ s → f z ≠ ⊥ := by
  have h (x) (hx : x ∈ s) : ∃ t ∈ 𝓝[s] x, ∀ᵐ w, w ∈ t → f w ≠ ⊥ := by
    obtain ⟨w,r,hw,hr,hs,hxw⟩ := hf.around hx (hf.frequently hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxw), hf.disk_ae hw hr hs⟩
  choose! t ht ht' using h
  obtain ⟨u, hu, hc, hd⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  have ha : ∀ᵐ z, ∀ x ∈ u, z ∈ t x → f z ≠ ⊥ :=
    (ae_ball_iff hc).mpr fun x hx ↦ ht' x (hu hx)
  filter_upwards [ha] with z hz hz'
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hd hz')
  exact hz x hx hzx

end Proper

lemma SH.congr (hf : SH f s) {g : ℂ → EReal} (e : EqOn f g s) :
    SH g s where
  isOpen := hf.isOpen
  ne_top hz := (e hz) ▸ hf.ne_top hz
  usc hz a ha := by
    filter_upwards [hf.isOpen.mem_nhds hz, hf.usc hz a ((e hz).trans_lt ha)] with w hw h
    exact (e hw) ▸ h
  leMean_circ {z} {r} hz hr h := by
    rw [← e (h (mem_closedBall_self hr.le))] at hz ⊢
    exact (hf.leMean_circ hz hr h).congr ((ae_circ z hr.le).mono fun _ hw ↦
      e (h (sphere_subset_closedBall hw)))

lemma Proper.congr (hf : Proper f s) {g : ℂ → EReal} (e : EqOn f g s) :
    Proper g s :=
  ⟨hf.toSH.congr e, fun hz ↦
    ((hf.frequently hz).and_eventually (hf.isOpen.mem_nhds hz)).mono
      (fun _ hw ↦ (e hw.2) ▸ hw.1)⟩

lemma sh_univ : SH f univ ↔ Subharmonic f :=
  ⟨fun hf ↦ ⟨fun _ ↦ hf.ne_top trivial, fun _ ↦ hf.usc trivial,
    fun hz _ hr ↦ hf.leMean_circ hz hr (subset_univ _)⟩,
   fun hf ↦ ⟨isOpen_univ, fun _ ↦ hf.ne_top _, fun _ ↦ hf.usc _,
    fun hz hr _ ↦ hf.leMean_circ hz hr⟩⟩

end Local

namespace Subharmonic

variable {f : ℂ → EReal}

lemma sh (hf : Subharmonic f) : Local.SH f univ :=
  Local.sh_univ.mpr hf

lemma proper (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) : Local.Proper f univ :=
  hf.sh.proper isPreconnected_univ (by simpa)

namespace Impl

lemma leMean_area (hf : Subharmonic f) {z : ℂ} (hz : f z ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    LeMean (f z).toReal f (area z r) :=
  hf.sh.leMean_area hz hr (subset_univ _)

lemma ae_ne_bot (hf : Subharmonic f) (h : ∃ z, f z ≠ ⊥) : ∀ᵐ z, f z ≠ ⊥ := by
  simpa using (hf.proper h).ae_ne_bot

lemma tendsto_ap (hf : Subharmonic f) (z : ℂ) :
    Tendsto f (ap z) (𝓝 (f z)) := hf.sh.tendsto_ap trivial

end Impl
end Subharmonic

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
