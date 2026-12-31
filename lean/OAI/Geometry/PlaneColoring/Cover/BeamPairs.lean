module

public import OAI.Geometry.PlaneColoring.Cover.BeamTransfer

/-!
# Pair blockers, pointing and separation
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem Hard.r_eq_pair (h : H.Hard x)
    (ht : ∀ c, H.Tangent x c t ∨ H.Tangent x c (t+3) → c = a ∨ c = b) :
    H.R x a b := by
  obtain ⟨i, -, j, -, hne, hw⟩ := h.beams_freq t
  simp only [mem_M] at hw
  have hi : i = a ∨ i = b := ht i (hw i (by simp))
  have hj : j = a ∨ j = b := ht j (hw j (by simp))
  refine ⟨by grind, t, fun c => ⟨ht c, fun hc => hw c ?_⟩⟩
  simpa using (by grind : c = i ∨ c = j)

theorem Reading.dot_ne (h : H.Reading x s p) (ha : a ∈ p) (ht : H.Tangent x a t) :
    ⟪ray t, ray s⟫_ℝ ≠ 0 := by
  intro he
  obtain ⟨y, hy, hd⟩ := (Frequently.and_eventually ht (h.beam he)).exists
  exact Finset.disjoint_left.mp hd ha (H.mem_M.mpr hy)

theorem Blocker.opposite [H.Good] (h : H.Blocker x p) (hs : H.M x \ p ⊆ {a,b}) : H.R x a b := by
  obtain ⟨t, ht⟩ := h.letter
  apply h.hard.r_eq_pair (t := t+3/2)
  intro c hc
  suffices c ∈ H.M x \ p by simpa using hs this
  rcases hc with hc|hc
  · exact Finset.mem_sdiff.mpr ⟨hc.mem, fun hp => ht.dot_ne hp hc (inner_ray_quarter _)⟩
  · exact Finset.mem_sdiff.mpr ⟨hc.mem, fun hp => ht.dot_ne hp hc (by
      rw [ray_add_three, inner_neg_left, inner_ray_quarter, neg_zero])⟩

theorem Blocker.other [H.Good] (h : H.Blocker x {a,b}) : H.O x a b := by
  obtain ⟨t, ht⟩ := h.letter
  refine ⟨h.subset (by simp), h.subset (by simp), _, dist_add_ray x t,
    (ht.hard h.card_ge).r_eq_pair (t := t) ?_⟩
  intro c hc
  have hm := hc.elim Tangent.mem Tangent.mem
  rw [ht.eq] at hm
  simpa using hm

private theorem force_beam (h : H.M y = {a,b})
    (hn : ∀ᶠ z in beam y t, a ∉ H.M z) : H.ThroughTangent y b t := by
  apply throughTangent_of_beam
  filter_upwards [(H.eventually_M_subset y).filter_mono (beam_le_nhds y t), hn]
    with z hz hn
  rw [h] at hz
  obtain ⟨c,hc⟩ := H.M_nonempty z
  rcases (by simpa using hz hc : c = a ∨ c = b) with rfl|rfl
  · exact (hn hc).elim
  · exact hc

theorem Reading.opposite_dots (h : H.Reading x t {a,b})
    (ha : H.ThroughTangent x a s) {u} (hb : H.Tangent x b u) :
    ⟪ray s, ray t⟫_ℝ * ⟪ray u, ray t⟫_ℝ < 0 := by
  let y := x + ray t
  have he : y-x = ray t := add_sub_cancel_left ..
  have hca : H.Contact x y a :=
    ⟨dist_add_ray x t, ha.tangent.mem, by rw [h.eq]; simp⟩
  have hcb : H.Contact y x b :=
    ⟨hca.symm.1, by rw [h.eq]; simp, hb.mem⟩
  have hdot : ⟪ray t, x-y⟫_ℝ < 0 := by
    rw [← neg_sub y x, he, inner_neg_right, real_inner_self_eq_norm_sq, norm_ray]
    norm_num
  have hua := h.dot_ne (by simp) ha.tangent
  have hub := h.dot_ne (by simp) hb
  rcases lt_or_gt_of_ne hua.symm with hd|hd
  · have hn := hca.near ha (by rwa [he])
    have hf : H.Far y x b := by
      refine hcb.far (force_beam h.eq ?_) hdot
      filter_upwards [hn.eventually.filter_mono (beam_le_nhds y t),
        dist_farther hcb.1 hdot] with z hz hl ha
      rw [dist_comm] at hl
      exact hl.not_ge (hz ha)
    apply mul_neg_of_pos_of_neg hd
    apply lt_of_le_of_ne _ hub
    rw [← he]
    exact hf.dot_other hb
  · have hf := hca.far ha (by rwa [he])
    have hn : H.Near y x b := by
      have hdp : 0 < ⟪ray (t+3), x-y⟫_ℝ := by
        rwa [ray_add_three, inner_neg_left, neg_pos]
      refine hcb.near (force_beam h.eq ?_) hdp
      filter_upwards [hf.eventually.filter_mono (beam_le_nhds y (t+3)),
        dist_closer hcb.1 hdp] with z hz hl ha
      rw [dist_comm] at hl
      exact hl.not_ge (hz ha)
    apply mul_neg_of_neg_of_pos hd
    apply lt_of_le_of_ne _ hub.symm
    rw [← he]
    exact hn.dot_other hb

theorem Blocker.pointed [H.Good] (h : H.Blocker x {a,b}) (ha : H.Through x a) :
    H.Pointed x b := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := h.letter
  refine ⟨h.subset (by simp), ?_⟩
  rcases le_total ⟪ray s, ray t⟫_ℝ 0 with hn|hn
  · refine ⟨t, fun u hu => ?_⟩
    rw [real_inner_comm]
    exact not_le.mp fun he => (ht.opposite_dots hs hu).not_ge
      (mul_nonneg_of_nonpos_of_nonpos hn he)
  · refine ⟨t+3, fun u hu => ?_⟩
    rw [ray_add_three, real_inner_comm, inner_neg_right, neg_pos]
    exact not_le.mp fun he => (ht.opposite_dots hs hu).not_ge (mul_nonneg hn he)

private theorem opposite_dot_hull (h : H.Reading x t {a,b})
    (ha : H.ThroughTangent x a s) {u} (hb : H.Hull x b u) :
    ⟪ray s, ray t⟫_ℝ * ⟪ray u, ray t⟫_ℝ < 0 := by
  rcases lt_or_gt_of_ne (h.dot_ne (by simp) ha.tangent) with hd|hd
  · apply mul_neg_of_neg_of_pos hd (hb.dot_pos (norm_ray _) _)
    exact fun v hv => not_le.mp fun he => (h.opposite_dots ha hv).not_ge
      (mul_nonneg_of_nonpos_of_nonpos hd.le he)
  · apply mul_neg_of_pos_of_neg hd
    rw [← neg_pos, ← inner_neg_right]
    refine hb.dot_pos (by simp) ?_
    intro v hv
    rw [inner_neg_right, neg_pos]
    exact not_le.mp fun he => (h.opposite_dots ha hv).not_ge (mul_nonneg hd.le he)

theorem Blocker.hull_disjoint (h : H.Blocker x {a,b}) (ha : H.Through x a) (hb : H.Through x b)
    (ht : H.Hull x a t) : ¬ H.Hull x b t := by
  intro ht'
  obtain ⟨l,hl⟩ := ha
  obtain ⟨r,hr⟩ := hb
  obtain ⟨u,hu⟩ := h.letter
  have hu' : H.Reading x u {b,a} := by rwa [Finset.pair_comm]
  have hm := mul_pos_of_neg_of_neg (opposite_dot_hull hu hl ht')
    (opposite_dot_hull hu' hr ht)
  have hn := mul_nonpos_of_nonpos_of_nonneg (hu.opposite_dots hl hr.tangent).le
    (sq_nonneg ⟪ray t, ray u⟫_ℝ)
  linarith

end OAI.Geometry.PlaneColoring.Cover
