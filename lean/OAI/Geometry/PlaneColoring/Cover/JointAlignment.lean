module

public import OAI.Geometry.PlaneColoring.Cover.ExceptionalJoints

/-!
# A third color locks the direction of a joint

Prove Alignment using pair persistence; deduce a local strict far comparison
using the reflected contact.
-/

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {p q : Palette} {a b c : Color}

/-- A liveness condition at a point other than a crown persists locally wherever
the palette stays the same, for our pair. At four-fold points, use persistence of
the unique blocker (and absence of crowns nearby to contribute a second blocker). -/
private theorem stable [H.Good] [H.HasParity] [H.Knots] (hy : H.Live y p) (hp : p.card = 2)
    (hn : ¬ H.Crown y) :
    ∀ᶠ t in 𝓝 y, H.M y ⊆ H.M t → H.Live t p := by
  rcases lt_or_eq_of_le (H.card_le_four y) with lt|eq
  · filter_upwards [H.eventually_M_subset y] with t ht hm
    exact (H.live_card_le_three ((Finset.card_le_card ht).trans (by omega))).mono
      (hy.subset.trans hm)
  have fin := (Crown.finite H (isCompact_closedBall y 1)).isClosed
  obtain ⟨_,q,s⟩ := exists_split eq
  filter_upwards [Metric.closedBall_mem_nhds y one_pos,
    fin.isOpen_compl.mem_nhds (show y ∈ _ from fun h => hn h.1),
    (H.isClosed_live q).isOpen_compl.mem_nhds s.blocker.not_live]
    with t ht hn' nq hm
  have bq : H.Blocker t q := by
    by_contra h
    exact nq ((live_iff_of_card_two s.cardP (s.subP.trans hm)).mpr h)
  refine (live_iff_of_card_two hp (hy.subset.trans hm)).mpr fun bp =>
    hn' ⟨.inl ⟨?_,_,_,?_,bp,bq⟩,ht⟩
  · exact (H.card_le_four _).antisymm (eq.ge.trans (Finset.card_le_card hm))
  · exact fun e => s.blocker.not_live (e ▸ hy)

namespace Joint

theorem third (j : H.Joint p x y) (hx : (H.M x).card ≤ 3) :
    ∃ c, H.M x ⊆ insert c p := by
  obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp (j.right.2 x j.symm.unit)
  refine ⟨c,(Finset.eq_of_subset_of_card_le (Finset.insert_subset hc j.left.subset) ?_).ge⟩
  rwa [Finset.card_insert_of_notMem hn, j.pair]

/-- On nearby unit circles of live centers, only the third color can fill the gap. -/
private theorem fill_gap (hx : H.M x ⊆ insert c p) (hy : H.Live y p)
    (h : dist y x = 1) : c ∈ H.M x := by
  obtain ⟨d,hd,hn⟩ := Finset.not_subset.mp (hy.2 x h)
  exact (Finset.mem_insert.mp (hx hd)).resolve_right hn ▸ hd

theorem contact [H.Good] [H.HasParity] [H.Knots] (j : H.Joint p x y)
    (hx : H.M x ⊆ insert c p) (hy : ¬ H.Crown y) :
    ∃ z, dist x z = 1 ∧ c ∈ H.M z := by
  by_contra h
  -- If no contact, we can freely reuse c on U.
  obtain ⟨U,hU,oU,mU⟩ := mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds x (half_pos zero_lt_one))
      ((H.eventually_no_contact h).and (H.eventually_M_subset x)))
  have sub : U ⊆ Metric.ball x (1/2) := fun _ ht => (hU ht).1
  obtain ⟨V,oV,mV,init,persist⟩ := H.paint_tube (Good.persistence_pair H j.unit
    (oU.mem_nhds mU) (stable j.right j.pair hy)
    (Metric.isBounded_ball.subset sub).closure)
  -- Repaint U near color c.
  obtain ⟨K,r,k⟩ := init.repaint c (U ∩ V c) (oU.inter (oV c)) subset_rfl
    (fun _ ht _ hu => (half_disk (sub ht.1) (sub hu.1)).ne)
    (fun _ ht u hu => (hU ht.1).2.1 u (interior_subset hu))
  obtain ⟨s,hs,t,ht,d,ms,mt⟩ := persist K k
  -- c was absent at y; its full palette already occurred at t in H.
  have lt : H.Live t p := by
    apply ht
    intro a ha
    have ne : a ≠ c := fun e => h ⟨_,j.unit,e ▸ ha⟩
    exact H.mem_M.mpr (r.shrink ne (mt _ (H.mem_M.mp ha)))
  -- The other end then had c in H; thus it's inside the repainted patch.
  have cs := fill_gap ((hU hs).2.2.trans hx) lt ((dist_comm ..).trans d)
  have singleton := K.M_eq_singleton.mpr (r.filled ⟨hs,mV c (H.mem_M.mp cs)⟩)
  have inc : H.M x ⊆ K.M s := fun _ ha => K.mem_M.mpr (ms _ (H.mem_M.mp ha))
  rw [singleton] at inc
  have := j.three.trans (Finset.card_le_card inc)
  contradiction

theorem radial (j : H.Joint p x y) (hx : H.M x ⊆ insert c p)
    (hd : dist x z = 1) (hc : c ∈ H.M z) : z = y ∨ z = x+x-y := by
  obtain ⟨t,rfl⟩ := exists_add_ray_eq j.symm.unit
  have h : ∀ᶠ s in 𝓝 t, c ∈ H.M (y + ray s) := by
    filter_upwards [(continuous_const.add continuous_ray).continuousAt.eventually
      (H.eventually_M_subset (y + ray t))] with s hs
    exact fill_gap (hs.trans hx) j.right (dist_add_ray ..)
  refine (H.arc_radial h hc hd).imp_right fun e => ?_
  rw [e, two_smul]
  abel

theorem alignment [H.Good] [H.HasParity] [H.Knots] (j : H.Joint p x y) (j' : H.Joint p x z)
    (hx : (H.M x).card ≤ 3) (hy : ¬ H.Crown y) :
    y = z ∨ y = x+x-z := by
  obtain ⟨c,hc⟩ := j.third hx
  obtain ⟨w,hd,hw⟩ := j.contact hc hy
  have h := j'.radial hc hd hw
  rcases j.radial hc hd hw with rfl|rfl
  · exact h
  · exact h.symm.imp (fun e => sub_right_injective e) (fun e => by rw [← e]; abel)

/-- Work with a short arc centered at y, translated along nearby live centers y'.
The arc always has the third color; measure against z (the reflected contact).
One point of the initial arc gives a strict-far comparison by tangency; this persists
under small translation and forces weak-far at the translated middle point.
Equality there is impossible (radial constraint) for nontrivial small translations. -/
private theorem reflect_far {t : ℝ} (hx : H.M (y + ray t) ⊆ insert c p) (hy : H.Live y p)
    (hz : z = y + (2:ℝ) • ray t) (hc : c ∈ H.M z) :
    ∀ᶠ v in 𝓝 y, H.Live v p → v ≠ y → 1 < dist (y + ray t) v := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp
    ((continuous_fst.add (continuous_ray.comp continuous_snd)).continuousAt
      (x := (y,t)) (H.eventually_M_subset (y + ray t)))
  obtain ⟨a,b,tx,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have arc {v} (hv : v ∈ U) (hl : H.Live v p) (s) (hs : s ∈ Ioo a b) :
      c ∈ H.M (v + ray s) :=
    fill_gap ((h (mk_mem_prod hv (hI hs))).trans hx) hl (dist_add_ray ..)
  have radial {v} (hv : v ∈ U) (hl : H.Live v p) (ne : v ≠ z) {s} (hs : s ∈ Ioo a b)
      (e : dist z (v + ray s) = 1) : y + (2:ℝ) • ray t = v + (2:ℝ) • ray s :=
    hz.symm.trans ((H.arc_radial ((isOpen_Ioo.eventually_mem hs).mono (arc hv hl))
      hc ((dist_comm ..).trans e)).resolve_left ne.symm)
  obtain ⟨s,hs,hs'⟩ := ((LocalGeometry.frequent_ray_ne t).and_eventually
    (isOpen_Ioo.eventually_mem tx)).exists
  have d : dist z y = 2 := by rw [dist_comm, hz, LocalGeometry.dist_two]
  have n : y ≠ z := (dist_pos.mp (by rw [d]; norm_num)).symm
  have strict : 1 < dist z (y + ray s) := by
    refine lt_of_le_of_ne' ?_ (fun e => hs ?_)
    · have := dist_triangle z (y + ray s) y
      rw [d,dist_add_ray'] at this
      linarith
    · exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel
        (radial (mem_of_mem_nhds hU) hy n hs' e)).symm
  filter_upwards [hU, eventually_ne_nhds n,
    (continuous_const.dist (continuous_id.add continuous_const)).continuousAt.eventually_const_lt
      strict] with v hv ne d' hl ne'
  rw [← dist_add_right _ _ (ray t)] -- translate to measure against z
  rw [two_smul, ← add_assoc] at hz
  rw [← hz]
  refine lt_of_le_of_ne' (le_of_not_gt fun lt => ?_) (fun e => ne' <|
    (add_right_cancel (radial hv hl ne tx e)).symm)
  exact H.straddle (isPreconnected_Ioo.image (fun u => v + ray u)
      (continuous_const.add continuous_ray).continuousOn)
    (image_subset_iff.mpr fun u hu => H.mem_M.mp (arc hv hl u hu))
    ⟨_, ⟨_,tx,rfl⟩,lt⟩ ⟨_, ⟨_,hs',rfl⟩,d'⟩ (H.mem_M.mp hc)

theorem far [H.Good] [H.HasParity] [H.Knots] (j : H.Joint p x y)
    (hx : (H.M x).card ≤ 3) (hy : (H.M y).card ≤ 3) :
    ∀ᶠ v in 𝓝 y, H.Live v p → v ≠ y → 1 < dist x v := by
  have hn : ¬ H.Crown y := fun h => by rw [h.card_four] at hy; contradiction
  obtain ⟨c,hc⟩ := j.third hx
  obtain ⟨z,d,m⟩ := j.contact hc hn
  rcases j.radial hc d m with rfl|e
  · exact False.elim ((H.live_card_le_three hy).2 x j.symm.unit
      (hc.trans (Finset.insert_subset m j.right.subset)))
  obtain ⟨t,rfl⟩ := exists_add_ray_eq j.symm.unit
  exact reflect_far hc j.right (by rw [e,two_smul]; abel) m

end Joint
end OAI.Geometry.PlaneColoring.Cover
