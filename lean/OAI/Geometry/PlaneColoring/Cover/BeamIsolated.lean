module

public import OAI.Geometry.PlaneColoring.Cover.BeamPatch

/-!
# Interfaces and isolated colors
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K : Set ℂ}

private theorem arc_avoiding (hc : IsPreconnected K) (hnt : K.Nontrivial)
    (hne : y ≠ x) (hd : dist y x < 1) :
    ∃ l r : ℝ, l+2 < r ∧ (∀ t ∈ Ioo l r, ¬ Pinch K (y + ray t)) ∧
      ∀ t ∈ Ioo l r, dist x (y + ray t) ≠ 1 := by
  obtain ⟨l,r,hl,hr,h⟩ := two_arcs hne hd
  by_cases hp : ∀ t ∈ Ioo l r, ¬ Pinch K (y + ray t)
  · exact ⟨l,r,hl,hp,fun t ht => h t (.inl ht)⟩
  push Not at hp
  obtain ⟨s,⟨hs,hs'⟩,hp⟩ := hp
  refine ⟨r, l+6, by linarith, ?_, fun t ht => h t (.inr ht)⟩
  rintro t ⟨ht,ht'⟩ hpt
  exact (hs'.trans ht).ne (ray_injOn_Ico l ⟨hs.le,by linarith⟩ ⟨by linarith,ht'⟩
    (add_left_cancel (hp.eq hpt hc hnt)))

private theorem full_patch (H : Cover) (hc : IsPreconnected K) (hnt : K.Nontrivial)
    (hy : y ∈ K) (hk : ∀ z ∈ K, dist y z < 1) :
    ∃ V ⊆ Band K, IsPreconnected V ∧ 3 ≤ (H.used V).card ∧
      ∀ t, y + ray t ∈ closure V := by
  obtain ⟨l, hp⟩ : ∃ l, ∀ t ∈ Ioo l (l+6), ¬ Pinch K (y + ray t) := by
    by_cases h : ∃ t, Pinch K (y + ray t)
    · obtain ⟨l,hp⟩ := h
      exact ⟨l,fun t ht hpt => ht.1.ne (ray_injOn_Ico l (left_mem_Ico.mpr (by linarith))
        ⟨ht.1.le,ht.2⟩ (add_left_cancel (hp.eq hpt hc hnt)))⟩
    · exact ⟨0, fun t _ hp => h ⟨t,hp⟩⟩
  obtain ⟨V,hv,hc,hn,ha⟩ := long_patch H hy hk (by linarith) hp isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨_,hv.trans inter_subset_left,hc,hn,fun t => ?_⟩
  obtain ⟨s,hs,es⟩ := exists_ray_eq_Ico l (norm_ray t)
  have hsub : closure (Ioo l (l+6)) ⊆ (fun s => y + ray s) ⁻¹' closure V :=
    closure_minimal (fun s => ha s) (isClosed_closure.preimage (by fun_prop))
  rw [closure_Ioo (by linarith)] at hsub
  rw [← es]
  exact hsub ⟨hs.1,hs.2.le⟩

private theorem near_band [H.Good] (he : H.Edge x a b) {U : Set ℂ} (hu : U ∈ 𝓝 x) :
    ∃ K ⊆ U, IsPreconnected K ∧ K.Nontrivial ∧
      (∀ y ∈ K, dist y x < 1) ∧ (∀ y ∈ K, ∀ z ∈ K, dist y z < 1) ∧
      ∀ z ∈ Band K, a ∉ H.M z ∧ b ∉ H.M z ∧
        (dist x z ≠ 1 → H.Safe x z) := by
  obtain ⟨K,-,hc,hnt,hs,hk⟩ := he.exists_continuum (inter_mem
    (inter_mem hu (Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1/2))) (H.safe_nhds x))
  have hd : ∀ y ∈ K, dist y x < 1/2 := fun _ hy => (hs hy).1.2
  refine ⟨_,fun _ hy => (hs hy).1.1,hc,hnt,
    fun y hy => (hd y hy).trans (by norm_num),?_,?_⟩
  · intro y hy z hz
    linarith [hd y hy, hd z hz, dist_triangle y x z, dist_comm x z]
  · intro z hz
    have hs' : K ⊆ H.locus {a,b} := fun _ hy =>
      Finset.insert_subset (H.mem_M.mpr (hk hy).1)
        (Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hk hy).2))
    have hd := Finset.disjoint_left.mp (band_disjoint hz hc hs')
    obtain ⟨⟨y,hy,hy'⟩,w,hw,hw'⟩ := hz
    obtain ⟨v,hv,e⟩ := hc.intermediate_value hy hw (f := dist z) (by fun_prop) ⟨hy'.le,hw'.le⟩
    exact ⟨hd (by simp),hd (by simp),(hs hv).2 z ((dist_comm ..).trans e)⟩

theorem Edge.band [H.Good] (he : H.Edge x a b) :
    ∃ p : Palette, a ∉ p ∧ b ∉ p ∧ 3 ≤ p.card ∧ PaletteConnected p (fun a b => ¬ H.R x a b) := by
  obtain ⟨K,-,hc,hnt,hd,hk,hs⟩ := near_band he univ_mem
  obtain ⟨y,hy,hne⟩ := hnt.exists_ne x
  obtain ⟨l,r,hw,hp,ha⟩ := arc_avoiding hc hnt hne (hd y hy)
  have ho : IsOpen {z | dist x z ≠ 1} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨V,hv,hc,hn,-⟩ := long_patch H hy (hk y hy) hw hp ho ha
  refine ⟨H.used V, ?_, ?_, hn, safe_connected hc fun z hz => (hs z (hv hz).1).2.2 (hv hz).2⟩
  · rw [mem_used]
    rintro ⟨z,hz,h⟩
    exact (hs z (hv hz).1).1 h
  · rw [mem_used]
    rintro ⟨z,hz,h⟩
    exact (hs z (hv hz).1).2.1 h

private theorem boundary_point (hk : IsPreconnected K) (hn : 3 ≤ (H.used K).card)
    (hy : y ∈ K) (hc : y ∈ H c) :
    ∃ z ∈ K, y ∈ connectedComponentIn (H c) z ∧ ∃ d, H.Edge z c d := by
  let C := connectedComponentIn (H c) y
  have hs : C ⊆ H c := connectedComponentIn_subset _ _
  have hnot : ¬ K ⊆ interior C := by
    intro hsub
    have hu : H.used K ⊆ {c} := by
      apply H.used_subset
      intro z hz
      exact le_of_eq (H.M_eq_singleton.mpr (interior_mono hs (hsub hz)))
    have := Finset.card_le_card hu
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨z,hz,hzc,hzi⟩ := isPreconnected_closed_iff.mp hk C (interior C)ᶜ
    (H.component_compact _ _).isClosed isOpen_interior.isClosed_compl
    (fun z _ => (em (z ∈ interior C)).imp_left (fun h => interior_subset h))
    ⟨y,hy,mem_connectedComponentIn hc⟩ (not_subset.mp hnot)
  refine ⟨z,hz,?_, H.exists_edge ?_ (H.mem_M.mpr (hs hzc))⟩
  · rw [← connectedComponentIn_eq hzc]
    exact mem_connectedComponentIn hc
  by_contra! hlo
  have e : H.M z = {c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hs hzc)))
    rw [Finset.card_singleton]; omega
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (H.M_eq_singleton.mp e))
  have hb' : Metric.ball z r ⊆ C := by
    dsimp [C]
    rw [connectedComponentIn_eq hzc]
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr) hb
  exact hzi (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,hr,hb'⟩))

private theorem tame_of_signed (hc : H.Contact z x c)
    (hy : y ∈ connectedComponentIn (H c) z) (hi : y ∈ interior (H c)) :
    H.Tame x c := by
  obtain ⟨t,e⟩ := exists_ray_eq hc.symm.hnorm
  refine ⟨hc.2.2, ?_⟩
  rcases lt_or_gt_of_ne (H.interior_dist_ne hi (H.mem_M.mp hc.2.2)) with h | h
  · have hn : H.Near z x c := ⟨hc,y,hy,h⟩
    exact ⟨t,fun s hs => by rw [e,real_inner_comm]; exact hn.dot_other hs⟩
  · have hf : H.Far z x c := ⟨hc,y,hy,h⟩
    refine ⟨t+3,fun s hs => ?_⟩
    rw [ray_add_three,e,real_inner_comm,inner_neg_right,neg_nonneg]
    exact hf.dot_other hs

theorem Edge.band_tame [H.Good] (he : H.Edge x a b) (h : H.M x = Finset.univ)
    (hi : ∀ d : Color, d ∉ ({a,b,c} : Palette) → H.R x c d)
    (hg : H.Blocker x {a,c}) : H.Tame x c := by
  obtain ⟨t,ht⟩ := hg.letter
  have hu : ∀ᶠ z in 𝓝 (x + ray t), H.M z ⊆ {a,c} := by
    rw [← ht.eq]
    exact H.eventually_M_subset _
  have hu' : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 (y + ray t), H.M z ⊆ {a,c} :=
    (continuous_id.add continuous_const).continuousAt.eventually (eventually_eventually_nhds.mpr hu)
  obtain ⟨K,hku,hk,hnt,-,hd,hs⟩ := near_band he hu'
  obtain ⟨k,hk'⟩ := hnt.nonempty
  obtain ⟨V,hv,hvc,hn,ha⟩ := full_patch H hk hnt hk' (hd k hk')
  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp (ha t)).and_eventually (hku hk')).exists
  have hys : H.M y ⊆ {c} := by
    intro i him
    rcases Finset.mem_insert.mp (hm him) with rfl|he
    · exact ((hs y (hv hy)).1 him).elim
    · exact he
  have ey : H.M y = {c} := Finset.eq_of_subset_of_card_le hys
    (by simpa using (Finset.card_pos.mpr (H.M_nonempty y)))
  obtain ⟨z,hz,hyc,d,hed⟩ := boundary_point hvc hn hy (interior_subset (H.M_eq_singleton.mp ey))
  obtain ⟨hza,hzb,hs⟩ := hs z (hv hz)
  refine tame_of_signed ⟨?_,hed.left,by rw [h]; simp⟩ hyc (H.M_eq_singleton.mp ey)
  rw [dist_comm]
  by_contra hne
  refine hs hne c d hed (hi d ?_)
  simpa using (show d ≠ a ∧ d ≠ b ∧ d ≠ c from
    ⟨ne_of_mem_of_not_mem hed.right hza,ne_of_mem_of_not_mem hed.right hzb,hed.ne.symm⟩)

end OAI.Geometry.PlaneColoring.Cover
