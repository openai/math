module

public import OAI.Geometry.PlaneColoring.Cover.BeamIntersections
public import OAI.Geometry.PlaneColoring.Cover.BeamProbe

/-!
# Connectivity at a sixfold point
-/

open OAI.GeometricTopology.Continuum

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem far_in_arc {l r : ℝ} (hw : l + 2 < r) (ht : t ∈ Ioo l r) :
    ∃ s ∈ Ioo l r, 1 < dist (ray t) (ray s) := by
  obtain ⟨hl,hr⟩ := ht
  by_cases h : t+1 < r
  · obtain ⟨s, hs, hs'⟩ := exists_between (lt_min h (show t+1 < t+2 by linarith))
    rw [lt_min_iff] at hs'
    refine ⟨s, ⟨by linarith, hs'.1⟩, (one_lt_dist_ray ?_).mpr ?_⟩ <;>
      rw [abs_of_neg (by linarith)] <;> linarith
  · have ht : l < t-1 := by linarith
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt ht (show t-2 < t-1 by linarith))
    rw [max_lt_iff] at hs
    refine ⟨s, ⟨hs.1, by linarith⟩, (one_lt_dist_ray ?_).mpr ?_⟩ <;>
      rw [abs_of_pos (by linarith)] <;> linarith

theorem three_of_far (H : Cover) {K : Set ℂ} (hc : IsConnected K)
    (h : ∀ x ∈ K, ∃ y ∈ K, 1 < dist x y) : 3 ≤ (H.used K).card := by
  apply H.used_card_ge_three hc
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  obtain ⟨z,hz,e⟩ := hc.isPreconnected.intermediate_value hx hy (f := dist x) (by fun_prop)
    (show (1:ℝ) ∈ Icc (dist x x) (dist x y) from ⟨by simp, hd.le⟩)
  exact ⟨z,hz,e⟩

@[expose] def Safe (H : Cover) (x y : ℂ) : Prop :=
  ∀ a b, H.Edge y a b → ¬ H.R x a b

theorem safe_connected {K : Set ℂ} (hc : IsPreconnected K)
    (h : ∀ y ∈ K, H.Safe x y) :
    PaletteConnected (H.used K) (fun a b => ¬ H.R x a b) := by
  let meets := fun p : Palette => {y | ∃ a ∈ p, a ∈ H.M y}
  have hm (p) : IsClosed (meets p) := by
    rw [isClosed_iff_frequently]
    intro y hf
    obtain ⟨z,⟨a,ha,hz⟩,hs⟩ := (hf.and_eventually (H.eventually_M_subset y)).exists
    exact ⟨a,ha,hs hz⟩
  have hne {p} (hs : p ⊆ H.used K) (hne : p.Nonempty) : (K ∩ meets p).Nonempty := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨y,hy,hya⟩ := H.mem_used.mp (hs ha)
    exact ⟨y,hy,a,ha,hya⟩
  intro q hq hn hn'
  have hu : K ⊆ meets q ∪ meets (H.used K \ q) := by
    intro y hy
    obtain ⟨a,ha⟩ := H.M_nonempty y
    by_cases h : a ∈ q
    · exact .inl ⟨a,h,ha⟩
    · exact .inr ⟨a,Finset.mem_sdiff.mpr ⟨H.M_subset_used hy ha,h⟩,ha⟩
  obtain ⟨y,hy,⟨c,hc,hcy⟩,d,hd,hdy⟩ := isPreconnected_closed_iff.mp hc _ _ (hm _) (hm _) hu
    (hne hq hn) (hne Finset.sdiff_subset hn')
  obtain ⟨a,ha,b,hb,he⟩ := H.edge_connected y (H.M y ∩ q) Finset.inter_subset_left
    ⟨c,Finset.mem_inter.mpr ⟨hcy,hc⟩⟩
    ⟨d,by simp [hdy,(Finset.mem_sdiff.mp hd).2]⟩
  obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
  exact ⟨a,(Finset.mem_inter.mp ha).2,b,
    Finset.mem_sdiff.mpr ⟨H.M_subset_used hy hb,fun h => hb' (Finset.mem_inter.mpr ⟨hb,h⟩)⟩,
    h y hy _ _ he⟩

theorem two_arcs (hne : x ≠ y) (hd : dist x y < 1) :
    ∃ l r : ℝ, l+2 < r ∧ r < l+4 ∧
      ∀ s, (s ∈ Ioo l r ∨ s ∈ Ioo r (l+6)) → dist y (x + ray s) ≠ 1 := by
  obtain ⟨l,r,hl,hr,hw,h⟩ := two_intersections hne (hd.trans (by norm_num))
  refine ⟨l,r,(hw hd).1,(hw hd).2,fun s hs => ?_⟩
  rw [dist_comm, Ne, h]
  have hi : s ∈ Ico l (l+6) := hs.elim
    (fun h => ⟨h.1.le,h.2.trans hr⟩) (fun h => ⟨(hl.trans h.1).le,h.2⟩)
  rintro (e|e)
  · obtain rfl := ray_injOn_Ico l hi (left_mem_Ico.mpr (by linarith)) e
    exact hs.elim (fun h => lt_irrefl _ h.1) (fun h => hl.asymm h.1)
  · obtain rfl := ray_injOn_Ico l hi ⟨hl.le,hr⟩ e
    exact hs.elim (fun h => lt_irrefl _ h.2) (fun h => lt_irrefl _ h.1)

theorem safe_nhds (H : Cover) [H.Good] (x : ℂ) :
    ∀ᶠ y in 𝓝 x, ∀ z, dist y z = 1 → dist x z ≠ 1 → H.Safe x z := by
  have he : ∀ᶠ y in 𝓝 x, ∀ u ∈ Metric.sphere (0:ℂ) 1,
      dist x (y+u) ≠ 1 → H.Safe x (y+u) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    have hd : dist x (x+u) = 1 := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      simpa using hu
    have hf : ∀ᶠ z in 𝓝 (x+u), ∀ a b, H.R x a b → H.Edge z a b → dist x z = 1 := by
      simp only [eventually_all]
      exact fun _ _ hr => hr.probe hd
    exact (((continuous_fst.add continuous_snd).continuousAt (x := (x,u))).eventually hf).mono fun _ hz hn a b he hr => hn (hz a b hr he)
  filter_upwards [he] with y hy z hd
  have hu : z-y ∈ Metric.sphere (0:ℂ) 1 := by simpa [← dist_eq_norm, dist_comm z y]
  simpa only [add_sub_cancel] using hy (z-y) hu

variable [H.Good]

private theorem stroke_patch (h : H.M x = Finset.univ) (hne : c ≠ d) :
    ∃ p : Palette, c ∈ p ∧ p ⊆ Finset.univ.erase d ∧ 3 ≤ p.card ∧
      PaletteConnected p (fun a b => ¬ H.R x a b) := by
  have hc : c ∈ H.M x := by rw [h]; simp
  have hd : d ∈ (H.M x).erase c := by rw [h]; simp [hne.symm]
  have hdust : Dust (univ ∩ H.locus ((H.M x).erase c)) := by
    apply H.fourfold_dust.mono
    rintro z ⟨-,hz⟩
    apply le_trans _ (Finset.card_le_card hz)
    rw [Finset.card_erase_of_mem hc, h]
    decide
  obtain ⟨y,⟨hy,z,hz,hdy⟩,hs,hb⟩ := ((H.stroke hc hd ⟨_, univ_mem, hdust⟩).and_eventually
    ((H.safe_nhds x).and (Metric.ball_mem_nhds x zero_lt_one))).exists
  have hny : y ≠ x := by
    rintro rfl
    exact hne (H.eq_of_mem_of_interior (H.mem_M.mp hc) hy)
  obtain ⟨l,r,hl,hr,havoid⟩ := two_arcs hny hb
  obtain ⟨t,rfl⟩ := exists_add_ray_eq hdy
  have he : ∀ᶠ s in 𝓝 t, y + ray s ∈ interior (H c) :=
    (continuous_const.add continuous_ray).continuousAt (isOpen_interior.mem_nhds hz)
  obtain ⟨s,hs',hsl,hsr⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    ((eventually_ray_ne t (ray l)).and (eventually_ray_ne t (ray r)))).exists
  obtain ⟨u,⟨hul,hu⟩,eu⟩ := exists_ray_eq_Ico l (norm_ray s)
  rw [← eu] at hs' hsl hsr
  obtain ⟨a,b,hw,hu',hab⟩ : ∃ a b, a+2 < b ∧ u ∈ Ioo a b ∧
      ∀ v ∈ Ioo a b, dist x (y + ray v) ≠ 1 := by
    rcases lt_or_gt_of_ne (ne_of_apply_ne ray hsr) with h|h
    · exact ⟨_,_,hl,⟨lt_of_le_of_ne hul (ne_of_apply_ne ray hsl).symm,h⟩,
        fun v hv => havoid v (.inl hv)⟩
    · exact ⟨_,_,by linarith,⟨h,hu⟩, fun v hv => havoid v (.inr hv)⟩
  let K := (fun v => y + ray v) '' Ioo a b
  have hcu : c ∈ H.used K :=
    H.mem_used.mpr ⟨_,⟨u,hu',rfl⟩,H.mem_M.mpr (interior_subset hs')⟩
  have hk : IsConnected K :=
    (isConnected_Ioo (by linarith)).image _ (by fun_prop)
  refine ⟨H.used K,hcu,?_,H.three_of_far hk ?_,safe_connected hk.isPreconnected ?_⟩
  · intro i hi
    obtain ⟨_,⟨v,-,rfl⟩,hi⟩ := H.mem_used.mp hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    exact H.interior_dist_ne hy (H.mem_M.mp hi) (dist_add_ray _ _)
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hd⟩ := far_in_arc hw hv
    exact ⟨_,⟨w,hw,rfl⟩,by simpa using hd⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact hs _ (dist_add_ray _ _) (hab v hv)

theorem annulus (h : H.M x = Finset.univ) (d : Color) :
    PaletteConnected (Finset.univ.erase d) (fun a b => ¬ H.R x a b) := by
  let m := Finset.univ.erase d
  rintro q hq ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨hbm,hb⟩ := Finset.mem_sdiff.mp hb
  suffices hw : ∃ p : Palette, p ⊆ m ∧ PaletteConnected p (fun a b => ¬ H.R x a b) ∧
      (p ∩ q).Nonempty ∧ (p \ (p ∩ q)).Nonempty by
    obtain ⟨p,hpm,hp,h₁,h₂⟩ := hw
    obtain ⟨c,hc,u,hu,he⟩ := hp _ Finset.inter_subset_left h₁ h₂
    obtain ⟨hu,hu'⟩ := Finset.mem_sdiff.mp hu
    exact ⟨_,(Finset.mem_inter.mp hc).2,_,Finset.mem_sdiff.mpr
      ⟨hpm hu,fun h => hu' (Finset.mem_inter.mpr ⟨hu,h⟩)⟩,he⟩
  obtain ⟨p,hap,hpm,hpc,hp⟩ := stroke_patch h (Finset.mem_erase.mp (hq ha)).1
  obtain ⟨r,hbr,hrm,hrc,hr⟩ := stroke_patch h (Finset.mem_erase.mp hbm).1
  have hn : 0 < (p ∩ r).card := by
    have hu := Finset.card_le_card (Finset.union_subset hpm hrm)
    rw [Finset.card_erase_of_mem (Finset.mem_univ d),
      show (Finset.univ : Palette).card = 6 by decide] at hu
    have := Finset.card_union_add_card_inter p r
    omega
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hn
  obtain ⟨hcp,hcr⟩ := Finset.mem_inter.mp hc
  by_cases hcq : c ∈ q
  · exact ⟨r,hrm,hr,⟨c,by simp [hcr,hcq]⟩,b,by simp [hbr,hb]⟩
  · exact ⟨p,hpm,hp,⟨a,by simp [hap,ha]⟩,c,by simp [hcp,hcq]⟩

end OAI.Geometry.PlaneColoring.Cover
