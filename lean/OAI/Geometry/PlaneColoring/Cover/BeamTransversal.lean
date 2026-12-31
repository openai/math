module

public import OAI.Geometry.PlaneColoring.Cover.BeamIntersections
public import OAI.Geometry.PlaneColoring.Cover.BeamBand

/-!
# Exclusions at distance at most two
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

private theorem transversal_open {K : Set ℂ}
    (hc : IsPreconnected K) (hnt : K.Nontrivial) (hy : y ∈ K)
    (hne : x ≠ y) (hlt : dist x y < 2) (hk : K ⊆ H.locus p) :
    ∃ q, H.Letter x q ∧ Disjoint p q := by
  by_contra h
  have hp (t) (hd : dist (x + ray t) y = 1) : Pinch K (x + ray t) := by
    by_contra hn
    obtain ⟨s, hs⟩ := (freq_band_arc hy hne hlt hd hn).exists
    obtain ⟨u,hu,hu'⟩ := ((H.frequently_regular x s).and_eventually
      ((continuous_const.add continuous_ray).continuousAt.eventually
        ((isOpen_band _).eventually_mem hs))).exists
    exact h ⟨_, hu.letter, band_disjoint hu' hc hk⟩
  obtain ⟨l,r,hl,hr,-,h⟩ := two_intersections hne hlt
  have he := (hp l ((h l).mpr (.inl rfl))).eq (hp r ((h r).mpr (.inr rfl))) hc hnt
  exact hl.ne (ray_injOn_Ico l (left_mem_Ico.mpr (by linarith))
    ⟨hl.le,hr⟩ (add_left_cancel he))

theorem Edge.exists_disjoint (h : H.Edge y a b) (hxy : x = y ∨ dist x y = 1) :
    ∃ q, H.Letter x q ∧ Disjoint ({a,b}:Palette) q := by
  have hd : dist y x < 2 := by
    rcases hxy with rfl|hd
    · rw [dist_self]; norm_num
    · rw [dist_comm, hd]; norm_num
  obtain ⟨K,-,hc,hnt,hk,hs⟩ := h.exists_continuum (Metric.isOpen_ball.mem_nhds hd)
  obtain ⟨z,hz,hne⟩ := hnt.exists_ne x
  refine transversal_open hc hnt hz hne.symm (by rw [dist_comm]; exact hk hz) ?_
  intro w hw
  exact Finset.insert_subset (H.mem_M.mpr (hs hw).1)
    (Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hs hw).2))

theorem Blocker.exists_disjoint (h : H.Blocker y p) (hxy : x = y ∨ dist x y = 1) :
    ∃ q, H.Letter x q ∧ Disjoint p q := by
  obtain ⟨t,ht⟩ := h.letter
  obtain ⟨s,hs,hne,hne'⟩ :=
    ((ht.eventually.filter_mono nhdsWithin_le_nhds).and
      ((eventually_ray_ne t (x-y)).and (eventually_ray_ne t (y-x)))).exists
  have hu : ∀ᶠ u in 𝓝 s, y + ray u ∈ H.locus p :=
    hs.eventually.mono fun _ h => le_of_eq h.eq.symm
  obtain ⟨K,-,hc,hnt,hk,hk',-⟩ := arc_continuum hu
  apply transversal_open hc hnt hk' _ _ hk
  · exact fun he => hne (by rw [he, add_sub_cancel_left])
  · rcases hxy with rfl|hd
    · rw [dist_add_ray]; norm_num
    rw [dist_comm, dist_eq_norm, show y + ray s - x = ray s + (y-x) by abel]
    exact sum_lt_two (norm_ray _) (by rwa [← dist_eq_norm, dist_comm]) hne'

theorem Letter.not_union (h : H.Letter x p) (h' : H.Letter x q) : p ∪ q ≠ Finset.univ := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := h'
  obtain ⟨u,hu,hne,hne'⟩ := ((hs.eventually.filter_mono nhdsWithin_le_nhds).and
    ((eventually_ray_ne s (ray t)).and (eventually_ray_ne s (-ray t)))).exists
  let z := x + ray t + ray u
  have ez : z = x + ray u + ray t := add_right_comm ..
  have hz : z ≠ x := by
    intro e
    apply hne'
    rw [← add_right_inj (x + ray t), show x + ray t + ray u = x from e]
    abel
  have hdp : Disjoint p (H.M z) := by
    refine ht.disjoint (dist_add_ray _ _) hz ?_
    rw [two_smul, ← add_assoc]
    exact fun e => hne (add_left_cancel e)
  have hdq : Disjoint q (H.M z) := by
    refine hu.disjoint (by rw [ez, dist_add_ray]) hz ?_
    rw [ez, two_smul, ← add_assoc]
    exact fun e => hne (add_left_cancel e).symm
  obtain ⟨a,ha⟩ := H.M_nonempty z
  intro e
  rcases Finset.mem_union.mp (show a ∈ p ∪ q by rw [e]; simp) with hp|hq
  · exact Finset.disjoint_left.mp hdp hp ha
  · exact Finset.disjoint_left.mp hdq hq ha

end OAI.Geometry.PlaneColoring.Cover
