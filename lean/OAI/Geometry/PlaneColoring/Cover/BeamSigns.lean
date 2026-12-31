module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import OAI.Geometry.PlaneColoring.Cover.BeamHull
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Near and far signs
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem dist_compare {ι : Type*} {l : Filter ι} {f g : ι → ℂ}
    (hf : Tendsto f l (beam x t)) (hg : Tendsto g l (𝓝 y)) :
    ∀ᶠ i in l,
      (0 < ⟪ray t, y-x⟫_ℝ → dist (f i) (g i) < dist x (g i)) ∧
      (⟪ray t, y-x⟫_ℝ < 0 → dist x (g i) < dist (f i) (g i)) := by
  obtain ⟨hxf, hn⟩ := tendsto_beam_iff.mp hf
  have hd : Tendsto (fun i => (dist x (g i)^2 - dist (f i) (g i)^2) / ‖f i - x‖) l
      (𝓝 (2 * ⟪ray t, y-x⟫_ℝ)) := by
    have h0 : Tendsto (fun i => ‖f i - x‖) l (𝓝 0) := by
      simpa using (hxf.sub (tendsto_const_nhds (x := x))).norm
    rw [← sub_zero (2 * _)]
    refine ((((hn.inner (hg.sub tendsto_const_nhds)).const_mul 2).sub h0)).congr' ?_
    have he : ∀ᶠ i in l, f i ≠ x :=
      hf.mono_right (beam_le_nhdsNE x t) self_mem_nhdsWithin
    filter_upwards [he] with i hi
    have hn0 : ‖f i - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi)
    apply (eq_div_iff hn0).mpr
    rw [dist_comm x, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right (f i) (g i) x]
    rw [norm_sub_sq_real (f i - x), sub_mul, mul_assoc, mul_comm ⟪_,_⟫_ℝ ‖_‖,
      ← real_inner_smul_left, NormedSpace.norm_smul_normalize]
    ring
  rcases lt_trichotomy 0 ⟪ray t, y-x⟫_ℝ with h | h | h
  · filter_upwards [hd.eventually (lt_mem_nhds (mul_pos zero_lt_two h))] with i hi
    exact ⟨fun _ => (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
      (sub_pos.mp (not_le.mp fun h => (not_le.mpr hi) (div_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))), fun hn => (h.asymm hn).elim⟩
  · rw [← h]
    exact Eventually.of_forall fun _ => ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
  · filter_upwards [hd.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg zero_lt_two h))] with i hi
    exact ⟨fun hn => (h.asymm hn).elim, fun _ => (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
      (sub_neg.mp (not_le.mp fun h => (not_le.mpr hi) (div_nonneg h (norm_nonneg _))))⟩

theorem dist_closer (hd : dist x y = 1) (h : 0 < ⟪ray t, y-x⟫_ℝ) :
    ∀ᶠ z in beam x t, dist z y < 1 := by
  rw [← hd]
  exact (dist_compare tendsto_id tendsto_const_nhds).mono fun _ hz => hz.1 h

theorem dist_farther (hd : dist x y = 1) (h : ⟪ray t, y-x⟫_ℝ < 0) :
    ∀ᶠ z in beam x t, 1 < dist z y := by
  rw [← hd]
  exact (dist_compare tendsto_id tendsto_const_nhds).mono fun _ hz => hz.2 h

theorem Contact.symm (h : H.Contact x y a) : H.Contact y x a :=
  ⟨dist_comm x y ▸ h.1, h.2.2, h.2.1⟩

theorem Contact.hnorm (h : H.Contact x y a) : ‖y-x‖ = 1 := by
  rw [← dist_eq_norm]
  exact h.symm.1

theorem Contact.inComponent (h : H.Contact x y a) : x ∈ connectedComponentIn (H a) x :=
  mem_connectedComponentIn (H.mem_M.mp h.2.1)

theorem Contact.near (h : H.Contact x y a) (ht : H.ThroughTangent x a t)
    (hd : 0 < ⟪ray t, y - x⟫_ℝ) : H.Near x y a :=
  ⟨h, (Frequently.and_eventually ht (dist_closer h.1 hd)).exists⟩

theorem Contact.far (h : H.Contact x y a) (ht : H.ThroughTangent x a t)
    (hd : ⟪ray t, y - x⟫_ℝ < 0) : H.Far x y a :=
  ⟨h, (Frequently.and_eventually ht (dist_farther h.1 hd)).exists⟩

theorem Solid.transverse (hs : H.Solid x a) (hz : ‖z‖ = 1) :
    ∃ t, H.ThroughTangent x a t ∧ ⟪ray t, z⟫_ℝ ≠ 0 := by
  by_contra! hn
  obtain ⟨t,s,ht,hs,hne,hne'⟩ := hs
  exact (parallel_of_orth hz (hn t ht) (hn s hs)).elim hne hne'

theorem Contact.signed (h : H.Contact x y a) (hs : H.Solid x a) :
    H.Near x y a ∨ H.Far x y a := by
  obtain ⟨t, ht, he⟩ := hs.transverse h.hnorm
  exact (lt_or_gt_of_ne he.symm).imp (h.near ht) (h.far ht)

private theorem no_both {w p q : ℂ}
    (hz : z ∈ connectedComponentIn (H a) x) (hw : w ∈ connectedComponentIn (H a) y)
    (hn : dist z w < 1)
    (hp : p ∈ connectedComponentIn (H a) x) (hq : q ∈ connectedComponentIn (H a) y)
    (hf : 1 < dist p q) : False :=
  (H.dist_dichotomy isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)).elim
      (fun h => hf.not_ge (h _ hp _ hq)) (fun h => hn.not_ge (h _ hz _ hw))

theorem Near.not_far (h : H.Near x y a) : ¬ H.Far x y a := by
  obtain ⟨hc, _, hz, hn⟩ := h
  rintro ⟨-, _, hp, hf⟩
  exact no_both hz hc.symm.inComponent hn hp hc.symm.inComponent hf

theorem Near.not_far_symm (h : H.Near x y a) : ¬ H.Far y x a := by
  obtain ⟨hc, _, hz, hn⟩ := h
  rintro ⟨-, _, hq, hf⟩
  rw [dist_comm] at hf
  exact no_both hz hc.symm.inComponent hn hc.inComponent hq hf

theorem Near.component (h : H.Near x y a) (hz : z ∈ connectedComponentIn (H a) x) :
    dist z y ≤ 1 :=
  not_lt.mp fun hn => h.not_far ⟨h.1, _, hz, hn⟩

theorem Far.component (h : H.Far x y a) (hz : z ∈ connectedComponentIn (H a) x) :
    1 ≤ dist z y :=
  not_lt.mp fun hn => Near.not_far ⟨h.1, _, hz, hn⟩ h

theorem Near.persist (h : H.Near x y a) :
    ∀ᶠ z in 𝓝 y, H.Contact x z a → H.Near x z a := by
  obtain ⟨-, _, hp, hn⟩ := h
  exact ((continuous_const.dist continuous_id).continuousAt.eventually
    (gt_mem_nhds hn)).mono fun _ hz hc => ⟨hc, _, hp, hz⟩

theorem Far.persist (h : H.Far x y a) :
    ∀ᶠ z in 𝓝 y, H.Contact x z a → H.Far x z a := by
  obtain ⟨-, _, hp, hn⟩ := h
  exact ((continuous_const.dist continuous_id).continuousAt.eventually
    (lt_mem_nhds hn)).mono fun _ hz hc => ⟨hc, _, hp, hz⟩

theorem Near.eventually (h : H.Near x y a) : ∀ᶠ z in 𝓝 y, a ∈ H.M z → dist x z ≤ 1 := by
  obtain ⟨hc, _, hp, hn⟩ := h
  apply ((continuous_const.dist continuous_id).continuousAt.eventually (gt_mem_nhds hn)).mono
  intro z hz ha
  have hk := mem_connectedComponentIn (H.mem_M.mp ha)
  exact not_lt.mp (no_both hp hk hz hc.inComponent hk)

theorem Far.eventually (h : H.Far x y a) : ∀ᶠ z in 𝓝 y, a ∈ H.M z → 1 ≤ dist x z := by
  obtain ⟨hc, _, hp, hn⟩ := h
  apply ((continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds hn)).mono
  intro z hz ha
  have hk := mem_connectedComponentIn (H.mem_M.mp ha)
  exact not_lt.mp fun he => no_both hc.inComponent hk he hp hk hz

theorem Near.dot_other (h : H.Near x y a) (ht : H.Tangent y a t) :
    0 ≤ ⟪ray t, x - y⟫_ℝ := by
  by_contra! hn
  obtain ⟨z, ha, hz, hk⟩ := (Frequently.and_eventually ht ((dist_farther h.1.symm.1 hn).and
    (h.eventually.filter_mono (beam_le_nhds y t)))).exists
  rw [dist_comm] at hz
  exact hz.not_ge (hk (H.mem_M.mpr ha))

theorem Far.dot_other (h : H.Far x y a) (ht : H.Tangent y a t) :
    ⟪ray t, x - y⟫_ℝ ≤ 0 := by
  by_contra! hn
  obtain ⟨z, ha, hz, hk⟩ := (Frequently.and_eventually ht ((dist_closer h.1.symm.1 hn).and
    (h.eventually.filter_mono (beam_le_nhds y t)))).exists
  rw [dist_comm] at hz
  exact hz.not_ge (hk (H.mem_M.mpr ha))

theorem Near.dot (h : H.Near x y a) (ht : H.ThroughHull x a t) :
    0 ≤ ⟪ray t, y - x⟫_ℝ := by
  have hd {s} (hs : H.ThroughTangent x a s) : 0 ≤ ⟪ray s, y-x⟫_ℝ :=
    not_lt.mp fun hn => h.not_far (h.1.far hs hn)
  obtain ⟨l,r,h₁,h₂,hl,hr,hlr⟩ := ht
  exact (dot_short h.1.hnorm hl hr hlr (hd h₁) (hd h₂)).1

theorem Far.dot (h : H.Far x y a) (ht : H.ThroughHull x a t) :
    ⟪ray t, y - x⟫_ℝ ≤ 0 := by
  have hd {s} (hs : H.ThroughTangent x a s) : 0 ≤ ⟪ray s, x-y⟫_ℝ := by
    rw [← neg_sub y x, inner_neg_right, neg_nonneg]
    exact not_lt.mp fun hn => (h.1.near hs hn).not_far h
  obtain ⟨l,r,h₁,h₂,hl,hr,hlr⟩ := ht
  rw [← neg_sub x y, inner_neg_right, neg_nonpos]
  exact (dot_short h.1.symm.hnorm hl hr hlr (hd h₁) (hd h₂)).1

theorem Contact.tame (h : H.Contact x y a) (ht : H.ThroughTangent y a t)
    (he : ⟪ray t, x - y⟫_ℝ ≠ 0) : H.Tame x a := by
  obtain ⟨c, hc⟩ := exists_ray_eq h.hnorm
  rcases lt_or_gt_of_ne he.symm with hp | hn
  · refine ⟨h.2.1, c, fun s hs => ?_⟩
    rw [hc, real_inner_comm]
    exact (h.symm.near ht hp).dot_other hs
  · refine ⟨h.2.1, c+3, fun s hs => ?_⟩
    rw [ray_add_three, hc, real_inner_comm, inner_neg_right, neg_nonneg]
    exact (h.symm.far ht hn).dot_other hs

end OAI.Geometry.PlaneColoring.Cover
