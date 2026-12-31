module

public import OAI.Geometry.PlaneColoring.Cover.ThroughTangentSectors
public import OAI.Geometry.PlaneColoring.Cover.BeamSigns
import Mathlib.Topology.Separation.Connected

/-!
# Pinning seams
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K : Set ℂ}

private lemma Seam.sphere_sub (h : H.Seam x a b K)
    (ha : H.Near x y a) (hb : H.Far x y b) : K ⊆ Metric.sphere y 1 :=
  fun _ hz => le_antisymm (ha.component (h.in_component hz))
    (hb.component (h.swap.in_component hz))

section
variable [H.Good] [H.HasParity]

theorem Crown.pin_unique (h : H.Crown x) (he : H.Edge x a b)
    (ha : H.Near x y a) (hb : H.Far x y b)
    (hz : H.Near x z a ∧ H.Far x z b ∨ H.Near x z b ∧ H.Far x z a) : y = z := by
  obtain ⟨_,hs⟩ := h.seam he
  by_contra hn
  exact hs.preconnected.infinite_of_nontrivial hs.nontrivial ((sphere_inter_finite hn 1 1).subset
    (subset_inter (hs.sphere_sub ha hb) (hz.elim (fun h => hs.sphere_sub h.1 h.2)
      (fun h => hs.swap.sphere_sub h.1 h.2))))

theorem Crown.near_opposite (h : H.Crown x) (he : H.Edge x a b)
    (ha : H.Near x y a) (hb : H.Near x z b) : y - x ≠ -(z - x) := by
  intro hn
  obtain ⟨_,hs⟩ := h.seam he
  obtain ⟨u,hu,hne⟩ := hs.nontrivial.exists_ne x
  have hy := ha.component (hs.in_component hu)
  have hz := hb.component (hs.swap.in_component hu)
  have eq := parallelogram_law_with_norm ℝ (u-x) (y-x)
  nth_rw 1 [hn] at eq
  rw [← sub_eq_add_neg, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ha.1.hnorm,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at eq
  have hp := sq_pos_of_pos (dist_pos.mpr hne)
  nlinarith [dist_nonneg (x := u) (y := y), dist_nonneg (x := u) (y := z)]

end

-- Projection onto tangent at x injective on short arc
private lemma arc_inj (hd : dist x y = 1) (ht : ⟪ray t,y-x⟫_ℝ = 0) :
    InjOn (fun z => ⟪ray t,z-y⟫_ℝ)
      (Metric.sphere y 1 ∩ Metric.closedBall x 1) := by
  obtain ⟨s,es⟩ := exists_ray_eq (show ‖x-y‖ = 1 by rwa [← dist_eq_norm])
  have ho : ⟪ray t,ray s⟫_ℝ = 0 := by rw [es, ← neg_sub y x, inner_neg_right, ht, neg_zero]
  let u := s+3/2
  have aux (z) (hz : z ∈ Metric.sphere y 1 ∩ Metric.closedBall x 1) :
      ∃ v, ray v = z-y ∧ 0 ≤ u-v ∧ |u-v| ≤ 3 := by
    obtain ⟨v,ev⟩ := exists_ray_eq (show ‖z-y‖ = 1 by rw [← dist_eq_norm]; exact hz.1)
    obtain ⟨w,hw,ew⟩ := close_angle s v
    have hv : ¬ 1 < dist (ray w) (ray s) := by
      rw [ew,ev,es,dist_sub_right]
      exact not_lt.mpr hz.2
    rw [one_lt_dist_ray hw, not_lt, abs_le] at hv
    unfold u
    exact ⟨w, ew.trans ev, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  intro z hz w hw he
  obtain ⟨v,ev,hv,hv'⟩ := aux _ hz
  obtain ⟨q,eq,hq,hq'⟩ := aux _ hw
  dsimp only at he
  rw [← ev, ← eq] at he
  have h : ⟪ray u,ray v⟫_ℝ = ⟪ray u,ray q⟫_ℝ := by
    rcases orthogonal_pair ho with ht|ht
    · exact ht ▸ he
    · rwa [ht,inner_neg_left,inner_neg_left,neg_inj] at he
  rw [le_antisymm_iff, ← not_lt, ← not_lt (a := ⟪_,_⟫_ℝ),
    inner_ray_lt_iff hv' hq',inner_ray_lt_iff hq' hv',
    abs_of_nonneg hv,abs_of_nonneg hq] at h
  have : v = q := by linarith
  have hz : z-y = w-y := by rw [← ev,← eq,this]
  exact sub_left_inj.mp hz

private lemma pin_arc (h : H.Seam x a b K) (hp : H.Pointed x a)
    (ha : H.Near x y a) (hb : H.Far x y b)
    (hta : H.ThroughHull x a t) (htb : H.ThroughHull x b t) :
    ⟪ray t, y-x⟫_ℝ = 0 ∧ ∀ᶠ z in beam x t, dist z y = 1 → z ∈ K := by
  have orth {t} (ha' : H.ThroughHull x a t) (hb' : H.ThroughHull x b t) :
      ⟪ray t,y-x⟫_ℝ = 0 := le_antisymm (hb.dot hb') (ha.dot ha')
  have ht := orth hta htb
  refine ⟨ht,?_⟩
  have hf : ∃ᶠ z in beam x t, z ∈ K := by
    obtain ⟨s,hs⟩ := freq_beam_of_nhdsNE (freq_ne_of_connected h.preconnected h.nontrivial h.mem)
    have has : H.ThroughTangent x a s := hs.mono fun _ hz => h.in_component hz
    have hbs : H.ThroughTangent x b s := hs.mono fun _ hz => h.swap.in_component hz
    have e := (parallel_of_orth ha.1.hnorm ht (orth has.hull hbs.hull)).resolve_right
      (hp.short hta.hull has.hull.hull)
    rwa [beam_congr_ray e]
  let p := fun z => ⟪ray t,z-y⟫_ℝ
  have pc : Continuous p := continuous_const.inner (continuous_id'.sub continuous_const)
  have gt : ∀ᶠ z in beam x t, p x < p z := by
    rw [beam, eventually_map]
    have ht' : ∀ᶠ s in 𝓝 t, 0 < ⟪ray t, ray s⟫_ℝ :=
      (continuous_const.inner continuous_ray).continuousAt.eventually
        (lt_mem_nhds (by dsimp only; rw [real_inner_self_eq_norm_sq, norm_ray]; norm_num))
    filter_upwards [tendsto_fst.eventually (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin),
        tendsto_snd.eventually ht'] with z hr hs
    unfold p
    rw [add_sub_right_comm, inner_add_right, real_inner_smul_right]
    exact lt_add_of_pos_right _ (mul_pos hr hs)
  obtain ⟨w,hw,hgt⟩ := (hf.and_eventually gt).exists
  have near := (pc.continuousAt.eventually (gt_mem_nhds hgt)).and
    (eventually_mem_set.mpr (Metric.closedBall_mem_nhds x zero_lt_one))
  filter_upwards [gt,near.filter_mono (beam_le_nhds x t)] with z hz ⟨hz',hd⟩ hzy
  obtain ⟨u,hu,he⟩ := h.preconnected.intermediate_value h.mem hw pc.continuousOn
    (show p z ∈ Icc _ _ from ⟨hz.le,hz'.le⟩)
  have hux := H.dist_le_one h.preconnected (Subset.trans h.subset inter_subset_left) hu h.mem
  rwa [← arc_inj ha.1.1 ht ⟨h.sphere_sub ha hb hu,hux⟩ ⟨hzy,hd⟩ he]

variable [H.Good] [H.HasParity]

theorem Sectors.pin (S : H.Sectors x) (i : ℤ)
    (hc : H.Near x y (S.color i) ∧ H.Far x y (S.color (i+1)) ∨
      H.Near x y (S.color (i+1)) ∧ H.Far x y (S.color i)) :
    ⟪ray (S.angle (i+1)), y-x⟫_ℝ = 0 ∧
      ∀ᶠ z in beam x (S.angle (i+1)), dist z y = 1 →
        S.color i ∈ H.M z ∧ S.color (i+1) ∈ H.M z := by
  obtain ⟨K,h⟩ := S.crown.seam (S.edge i)
  suffices ⟪ray (S.angle (i+1)), y-x⟫_ℝ = 0 ∧
      ∀ᶠ z in beam x (S.angle (i+1)), dist z y = 1 → z ∈ K by
    simp only [mem_M]
    exact ⟨this.1,this.2.mono fun _ hz hd => h.subset (hz hd)⟩
  have hp (i) := S.crown.pointed (S.mem i)
  have ha := S.inHull i _ (right_mem_Icc.mpr (S.ang_mono (lt_add_one _)).le)
  have hb := S.inHull (i+1) _ (left_mem_Icc.mpr (S.ang_mono (lt_add_one _)).le)
  rcases hc with hc|hc
  · exact pin_arc h (hp _) hc.1 hc.2 ha hb
  · exact pin_arc h.swap (hp _) hc.1 hc.2 hb ha

end OAI.Geometry.PlaneColoring.Cover
