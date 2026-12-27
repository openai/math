module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Geometry of the chart with finitely many exceptions
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter Complex
open scoped Topology ComplexConjugate

namespace BSD.Chart

section Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s d : Set E}

lemma ball_removal (n : 1 < Module.rank ℝ E) (hd : d.Countable) (x : E)
    {r : ℝ} (hr : 0 < r) : IsPathConnected (ball x r \ d) := by
  let e := OpenPartialHomeomorph.univBall x r
  have es : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have et : e.target = ball x r := OpenPartialHomeomorph.univBall_target _ hr
  have er := e.bijOn.image_eq
  rw [es, et, image_univ] at er
  rw [sdiff_eq_compl_inter, ← er, ← image_preimage_eq_inter_range, preimage_compl]
  have ei := e.injOn
  rw [es, injOn_univ] at ei
  exact ((hd.preimage ei).isPathConnected_compl_of_one_lt_rank n).image
    (OpenPartialHomeomorph.continuous_univBall ..)

/-- A connected open set in real dimension ≥ 2 remains path connected
after deleting countably many points. -/
public lemma removal (n : 1 < Module.rank ℝ E) (ho : IsOpen s)
    (hc : IsConnected s) (hd : d.Countable) :
    IsPathConnected (s \ d) := by
  let R (x y : E) := ∃ u ⊆ s, IsOpen u ∧ x ∈ u ∧ y ∈ u ∧ IsPathConnected (u \ d)
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (zero_lt_one.trans n)
  have hden := hd.dense_compl ℝ
  have allR {x y : E} (hx : x ∈ s) (hy : y ∈ s) : R x y := by
    refine hc.isPreconnected.induction₂ R ?_ ?_ ?_ hx hy
    · intro a ha
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho a ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
      exact ⟨_, h, isOpen_ball, mem_ball_self hr, hb, ball_removal n hd _ hr⟩
    · rintro a b c - - - ⟨u, hu, ou, ha, hb, pu⟩ ⟨v, hv, ov, hb', hc, pv⟩
      refine ⟨_, union_subset hu hv, ou.union ov, Or.inl ha, Or.inr hc, ?_⟩
      rw [union_sdiff_distrib]
      obtain ⟨x, ⟨hxu, hxv⟩, hxd⟩ := hden.inter_open_nonempty _ (ou.inter ov) ⟨b, hb, hb'⟩
      exact pu.union pv ⟨x, ⟨hxu, hxd⟩, hxv, hxd⟩
    · rintro _ _ - - ⟨u, h, o, a, b, p⟩
      exact ⟨u, h, o, b, a, p⟩
  obtain ⟨x, hx⟩ := hden.inter_open_nonempty _ ho hc.nonempty
  refine ⟨x, hx, ?_⟩
  intro y hy
  obtain ⟨u, hu, -, hxu, hyu, pu⟩ := allR hx.1 hy.1
  exact (pu.joinedIn x ⟨hxu, hx.2⟩ y ⟨hyu, hy.2⟩).mono (fun _ hz ↦ ⟨hu hz.1, hz.2⟩)

end Removal

@[expose] public section

lemma phi_conj {z : ℂ} (hz : 0 < z.re) : phi (conj z) = conj (phi z) := by
  have ha : 1 + z ∈ slitPlane := Or.inl (by simp; linarith)
  unfold phi Complex.sqrt
  rw [← map_one (starRingEnd ℂ), ← map_add, conj_cpow _ _ (slitPlane_arg_ne_pi ha)]
  simp [map_ofNat]

lemma mapsTo_conj_region {a : ℝ} (ha : 0 ≤ a) :
    MapsTo (starRingEnd ℂ) (region a) (region a) := by
  rintro _ ⟨t, ht : a < t.re, rfl⟩
  exact ⟨conj t, ht, phi_conj (ha.trans_lt ht)⟩

/-- The chart contains the open 1/2-neighborhood of the nonnegative real ray. -/
lemma ray_ball_subset {r : ℝ} (hr : 0 ≤ r) :
    ball (r : ℂ) (1 / 2) ⊆ region (1 / 2) := by
  let f (x : ℝ) := (phi (x : ℂ)).re
  have hc : ContinuousOn f (Icc 1 (r + 3)) := by
    refine continuous_re.comp_continuousOn ((analyticOnNhd_phi le_rfl).continuousOn.comp
      continuous_ofReal.continuousOn (fun x hx ↦ ?_))
    exact (show 0 < x from one_pos.trans_le hx.1)
  have him : r ∈ Icc (f 1) (f (r + 3)) :=
    ⟨by simpa [f, phi_one], by simpa [f] using re_phi_lower ((r + 3 : ℝ) : ℂ)⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (by linarith) hc him
  have h1 : 1 ≤ (x : ℂ).re := hx.1
  have hφ : phi (x : ℂ) = (r : ℂ) := by
    rw [← h]
    exact (conj_eq_iff_re.mp (by rw [← phi_conj (by linarith), conj_ofReal])).symm
  rw [← hφ]
  exact (ball_subset_ball (by linarith : (1:ℝ) / 2 ≤ _)).trans
    (ball_phi_subset (by norm_num) (by linarith))

/-- The domain after deleting a finite conjugation-stable set containing
zero, with geometric properties as in Theorem Harmonicity (P6). -/
structure Domain (Δ : Set ℂ) : Prop where
  subset : Δ ⊆ region (1 / 2)
  finite : Δ.Finite
  zero_mem : (0 : ℂ) ∈ Δ
  conjugation : MapsTo (starRingEnd ℂ) Δ Δ

variable {Δ : Set ℂ}

lemma Domain.isOpen (h : Domain Δ) : IsOpen (region (1 / 2) \ Δ) :=
  (isOpen_region (by norm_num)).sdiff h.finite.isClosed

/-- Contains a punctured disk. -/
lemma Domain.punctured (h : Domain Δ) :
    region (1 / 2) \ Δ ∈ 𝓝[≠] (0 : ℂ) :=
  inter_mem
    (mem_nhdsWithin_of_mem_nhds ((isOpen_region (by norm_num : (0:ℝ) ≤ 1/2)).mem_nhds
      (zero_mem_region (by norm_num))))
    (nhdsNE_le_cofinite _ ((mem_cofinite (s := Δᶜ)).mpr (by rw [compl_compl]; exact h.finite)))

lemma Domain.right (h : Domain Δ) :
    ∃ σ ≥ (1 / 2 : ℝ), region σ ⊆ region (1 / 2) \ Δ := by
  obtain ⟨B, hB⟩ := (h.finite.image Complex.re).bddAbove
  refine ⟨max (1 / 2) (B + 3), le_max_left .., fun z hz ↦
    ⟨region_anti (le_max_left ..) hz, fun hzd ↦ ?_⟩⟩
  have : z.re ≤ B := hB (mem_image_of_mem _ hzd)
  linarith [re_region hz, le_max_right (1 / 2) (B + 3)]

lemma Domain.path (h : Domain Δ) : IsPathConnected (region (1 / 2) \ Δ) :=
  removal (by rw [rank_real_complex]; norm_num)
    (isOpen_region (by norm_num)) (isPathConnected_region (by norm_num)).isConnected
    h.finite.countable

lemma Domain.path_inter (h : Domain Δ) (c : ℝ) :
    IsPathConnected ((region (1 / 2) \ Δ) ∩ {z | c < z.re}) := by
  rw [sdiff_inter_right_comm]
  exact removal (by rw [rank_real_complex]; norm_num)
    ((isOpen_region (by norm_num)).inter (isOpen_half c))
    (isPathConnected_region_inter (by norm_num) c).isConnected
    h.finite.countable

/-- Enlarge any finite set in the chart to one as in the theorem. -/
lemma domain_insert {s : Set ℂ} (hs : s.Finite) (h : s ⊆ region (1 / 2)) :
    Domain (insert 0 (s ∪ conj '' s)) := by
  let Δ := insert 0 (s ∪ (starRingEnd ℂ) '' s)
  change Domain Δ
  refine ⟨?_, ?_, mem_insert .., ?_⟩
  · exact insert_subset (zero_mem_region (by norm_num))
      (union_subset h ((image_mono h).trans
        (mapsTo_conj_region (by norm_num)).image_subset))
  · exact (hs.union (hs.image _)).insert _
  · rintro z (rfl | hz | ⟨w, hw, rfl⟩)
    · simp [Δ]
    · exact Or.inr (Or.inr (mem_image_of_mem _ hz))
    · simpa using (show w ∈ Δ from Or.inr (Or.inl hw))

end

end BSD.Chart

end OAI.NumberTheory.BirchSwinnertonDyer
