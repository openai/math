module

public import OAI.Geometry.PlaneColoring.Cover.BeamIntersections
public import OAI.Geometry.PlaneColoring.Cover.BeamBand

/-!
# Crossing lemma
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K L W : Set ℂ}

private theorem crossing_stable (hy : dist y x = 1) (hz : dist z x = 1)
    (hne : y ≠ z) (hlt : dist y z < 2) (hw : W ∈ 𝓝 x) :
    ∀ᶠ b : ℂ × ℂ in 𝓝 (y,z), b.1 ≠ b.2 ∧ dist b.1 b.2 < 2 ∧
      ∃ w ∈ W, dist b.1 w = 1 ∧ dist b.2 w = 1 := by
  obtain ⟨t, rfl⟩ := exists_add_ray_eq hy
  have hf : Continuous (fun a : ℂ × ℝ => a.1 + ray a.2) := by fun_prop
  have he : ∀ᶠ a : ℂ × ℝ in 𝓝 (y,t), a.1 + ray a.2 ∈ W := hf.continuousAt hw
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp he
  obtain ⟨⟨l,r⟩,ht,hI⟩ := (nhds_basis_Ioo t).mem_iff.mp hV
  let I := Ioo l r
  have heI : ∀ᶠ s in 𝓝 t, s ∈ I := Ioo_mem_nhds ht.1 ht.2
  rw [dist_comm] at hz
  obtain ⟨hn,hp⟩ := ray_straddle hne hlt hz
  obtain ⟨s,hs,hsi⟩ := (hn.and_eventually heI).exists
  obtain ⟨u,hu,hui⟩ := (hp.and_eventually heI).exists
  have hd (s : ℝ) : Continuous (fun b : ℂ × ℂ => dist (b.1 + ray s) b.2) := by fun_prop
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
      (show (y,z).1 ≠ (y,z).2 from hne),
    ((continuous_fst.dist continuous_snd).continuousAt (x := (y,z))).eventually (gt_mem_nhds hlt),
    ((hd s).continuousAt (x := (y,z))).eventually (gt_mem_nhds hs),
    ((hd u).continuousAt (x := (y,z))).eventually (lt_mem_nhds hu),
    (continuous_fst.continuousAt (x := (y,z))) hU] with b hb hd' hs' hu' hb'
  obtain ⟨v,hv,e⟩ := isPreconnected_Ioo.intermediate_value hsi hui
    (f := fun v => dist (b.1 + ray v) b.2) (by fun_prop) ⟨le_of_lt hs',le_of_lt hu'⟩
  exact ⟨hb,hd',_,h (a := (b.1,v)) ⟨hb',hI hv⟩,dist_add_ray ..,(dist_comm ..).trans e⟩

private structure Wit (H : Cover) (p : Palette) (K : Set ℂ) : Prop where
  conn : IsPreconnected K
  nt : K.Nontrivial
  covered : K ⊆ H.locus p

private def Thick (H : Cover) (y : ℂ) (p : Palette) : Prop :=
  ∀ U ∈ 𝓝 y, ∃ K, Wit H p K ∧ K ⊆ U

private theorem pinch_of_crossing (hk : Wit H p K) (hl : Wit H q L)
    (hy : y ∈ K) (hz : z ∈ L) (hne : z ≠ y) (hlt : dist z y < 2)
    (hd : dist y x = 1) (hd' : dist z x = 1)
    (hm : ∀ᶠ w in 𝓝 x, H.M w ⊆ p ∪ q) : Pinch K x := by
  obtain ⟨t, rfl⟩ := exists_add_ray_eq hd'
  rw [dist_comm] at hd
  by_contra hn
  have hf := freq_band_arc hy hne hlt hd hn
  obtain ⟨s,hs,hm'⟩ := (hf.and_eventually
    ((continuous_const.add continuous_ray).continuousAt.eventually
      (eventually_eventually_nhds.mpr hm))).exists
  have hf' := mem_closure_iff_frequently.mp
    (mem_closure_band hl.conn hl.nt hz (dist_add_ray z s))
  obtain ⟨w,hlw,hkw,hmw⟩ := (hf'.and_eventually
    (((isOpen_band K).eventually_mem hs).and hm')).exists
  obtain ⟨a,ha⟩ := H.M_nonempty w
  rcases Finset.mem_union.mp (hmw ha) with hp|hq
  · exact Finset.disjoint_left.mp (band_disjoint hkw hk.conn hk.covered) hp ha
  · exact Finset.disjoint_left.mp (band_disjoint hlw hl.conn hl.covered) hq ha

private theorem pinch_cofinal (hy : dist y x = 1) (hz : dist z x = 1)
    (hne : y ≠ z) (hlt : dist y z < 2)
    (hp : Thick H y p) (hq : Thick H z q) (hm : H.M x ⊆ p ∪ q) :
    ∃ U ∈ 𝓝 y, ∀ K, Wit H p K → K ⊆ U → Pinch K x := by
  have hm' : ∀ᶠ w in 𝓝 x, H.M w ⊆ p ∪ q :=
    (H.eventually_M_subset x).mono fun _ hw => hw.trans hm
  have aux {W} (hw : W ∈ 𝓝 x) : ∃ U ∈ 𝓝 y, ∃ V ∈ 𝓝 z,
      ∀ K, Wit H p K → K ⊆ U → ∀ L, Wit H q L → L ⊆ V →
        ∃ w ∈ W, Pinch K w ∧ Pinch L w := by
    have he := crossing_stable hy hz hne hlt
      (inter_mem hw (eventually_eventually_nhds.mpr hm'))
    rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp he
    refine ⟨_,hU,_,hV, fun K hk hku L hl hlv => ?_⟩
    obtain ⟨a,ha⟩ := hk.nt.nonempty
    obtain ⟨b,hb⟩ := hl.nt.nonempty
    obtain ⟨hn,hd,w,⟨hw,hmw⟩,hda,hdb⟩ := h (a := (a,b)) ⟨hku ha, hlv hb⟩
    exact ⟨w,hw,
      pinch_of_crossing hk hl ha hb hn.symm ((dist_comm ..).trans_lt hd) hda hdb hmw,
      pinch_of_crossing hl hk hb ha hn hd hdb hda (by rw [Finset.union_comm]; exact hmw)⟩
  obtain ⟨U,hU,V,hV,h⟩ := aux univ_mem
  refine ⟨_,hU, fun K hk hku => ?_⟩
  by_contra hn
  obtain ⟨U',hU',V',hV',h'⟩ := aux ((isClosed_pinch _).isOpen_compl.mem_nhds hn)
  obtain ⟨K',hk',hku'⟩ := hp U' hU'
  obtain ⟨L,hl,hlv⟩ := hq _ (inter_mem hV hV')
  obtain ⟨w,-,hwk,hwl⟩ := h _ hk hku _ hl (hlv.trans inter_subset_left)
  obtain ⟨w',hw',-,hwl'⟩ := h' _ hk' hku' _ hl (hlv.trans inter_subset_right)
  obtain rfl := hwl.eq hwl' hl.conn hl.nt
  exact hw' hwk

private theorem thick_edge (h : H.Edge x a b) : Thick H x {a,b} := by
  intro U hU
  obtain ⟨K,-,hc,hnt,hku,hk⟩ := h.exists_continuum hU
  refine ⟨K,⟨hc,hnt,?_⟩,hku⟩
  intro z hz
  exact Finset.insert_subset (H.mem_M.mpr (hk hz).1)
    (Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hk hz).2))

private theorem thick_single (h : a ∈ H.M x) : Thick H x {a} := by
  intro U hU
  obtain ⟨z,hz,hu⟩ := ((H.frequently_interior (H.mem_M.mp h)).and_eventually
    (eventually_eventually_nhds.mpr (eventually_mem_set.mpr hU))).exists
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (mem_interior_iff_mem_nhds.mp hz) hu)
  have he : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball z r ∧ w ≠ z :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr)) self_mem_nhdsWithin
  obtain ⟨w,hw,hne⟩ := he.exists
  exact ⟨Metric.ball z r,
    ⟨(convex_ball _ _).isPreconnected, ⟨w,hw,z,Metric.mem_ball_self hr,hne⟩,
      fun _ hw => Finset.singleton_subset_iff.mpr (H.mem_M.mpr (hs hw).1)⟩,
    hs.trans inter_subset_right⟩

variable [H.Good]

private theorem crossing_aux (h : H.Edge (x + ray s) a b)
    (hq : Thick H (x + ray t) q)
    (hne : ray s ≠ ray t) (hneg : ray s ≠ -ray t)
    (hm : H.M x ⊆ {a,b} ∪ q) (hc : q.card ≤ 2) :
    H.M x = {a,b} ∪ q ∧ (H.M x).card = 4 ∧
    H.Blocker x {a,b} ∧ ∃ᶠ t in 𝓝 s, H.Reading x t {a,b} := by
  have hlt : dist (x + ray s) (x + ray t) < 2 := by
    rw [dist_add_left, dist_eq_norm, sub_eq_add_neg]
    exact sum_lt_two (norm_ray _) (by simp) hneg
  obtain ⟨U,hU,hu⟩ := pinch_cofinal (dist_add_ray' x s) (dist_add_ray' x t)
    (fun e => hne (add_left_cancel e)) hlt (thick_edge h) hq hm
  have cab := Finset.card_pair h.ne
  have hcup : ({a,b} ∪ q).card ≤ 4 :=
    (Finset.card_union_le ..).trans (by omega)
  have hcm := (Finset.card_le_card hm).trans hcup
  have hf : ∃ᶠ u in 𝓝 s, (H.M x).card = 4 ∧ H.Reading x u {a,b} := by
    have hw : ∃ᶠ u in 𝓝 s, ∃ p, H.Reading x u p ∧ a ∈ p ∧ b ∈ p := by
      apply freq_read_of_arcs
      intro V hV
      obtain ⟨K,hk,hkuv⟩ := thick_edge h _ (inter_mem hU hV)
      refine ⟨K,hk.conn,hk.nt,hkuv.trans inter_subset_right,
        hu K hk (hkuv.trans inter_subset_left), ?_⟩
      intro z hz
      have hs : ({a,b} : Palette) ⊆ H.M z := hk.covered hz
      exact ⟨H.mem_M.mp (hs (by simp)), H.mem_M.mp (hs (by simp))⟩
    apply hw.mono
    rintro u ⟨p,hp,ha,hb⟩
    have hs := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    have hcs := Finset.card_le_card hs
    have hgt := (hp.blocker (by omega)).two_more
    obtain rfl := Finset.eq_of_subset_of_card_le hs (by omega)
    exact ⟨by omega, hp⟩
  obtain ⟨u,he,hr⟩ := hf.exists
  exact ⟨Finset.eq_of_subset_of_card_le hm (by omega), he, hr.blocker cab.ge,
    hf.mono fun _ => And.right⟩

theorem Edge.crossing_single (h : H.Edge (x + ray s) a b)
    (hc : c ∈ H.M (x + ray t))
    (hne : ray s ≠ ray t) (hneg : ray s ≠ -ray t) :
    ¬ H.M x ⊆ {a,b,c} := by
  intro hm
  obtain ⟨he,hcard,-⟩ := crossing_aux h (thick_single hc) hne hneg
    (by rwa [Finset.insert_union, Finset.singleton_union]) (by simp)
  rw [he] at hcard
  have hu := Finset.card_union_le ({a,b} : Palette) {c}
  rw [hcard, Finset.card_pair h.ne, Finset.card_singleton] at hu
  contradiction

theorem Edge.crossing (h : H.Edge (x + ray s) a b)
    (h' : H.Edge (x + ray t) c d)
    (hne : ray s ≠ ray t) (hneg : ray s ≠ -ray t)
    (hall : H.M x ⊆ {a,b,c,d}) :
    H.M x = {a,b,c,d} ∧ (H.M x).card = 4 ∧
    H.Blocker x {a,b} ∧ ∃ᶠ t in 𝓝 s, H.Reading x t {a,b} := by
  have e : ({a,b} ∪ {c,d} : Palette) = {a,b,c,d} := by
    rw [Finset.insert_union, Finset.singleton_union]
  rw [← e] at hall ⊢
  exact crossing_aux h (thick_edge h') hne hneg hall (Finset.card_pair h'.ne).le

end OAI.Geometry.PlaneColoring.Cover
