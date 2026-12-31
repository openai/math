module

public import OAI.Geometry.PlaneColoring.Cover.BeamArcs
public import OAI.Geometry.PlaneColoring.Cover.BeamHull

/-!
# Straddle bands and pinches
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable {K : Set ℂ}

@[expose] def Band (K : Set ℂ) : Set ℂ :=
  {z | (∃ p ∈ K, dist z p < 1) ∧ (∃ p ∈ K, 1 < dist z p)}

@[expose] def Pinch (K : Set ℂ) (z : ℂ) : Prop :=
  K ⊆ Metric.sphere z 1

theorem Pinch.eq (hx : Pinch K x) (hy : Pinch K y)
    (hc : IsPreconnected K) (hnt : K.Nontrivial) : x = y :=
  circle_center_unique hc hnt hx hy

theorem Pinch.dist (h : Pinch K x) (hy : y ∈ K) : dist x y = 1 := by
  rw [dist_comm]
  exact h hy

theorem isClosed_pinch (K : Set ℂ) : IsClosed {z | Pinch K z} := by
  change IsClosed {z | ∀ y ∈ K, dist y z = 1}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

theorem isOpen_band (K : Set ℂ) : IsOpen (Band K) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨⟨p,hp,hd⟩, q,hq,hd'⟩
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hd),
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hd')]
    with w hw hw'
  exact ⟨⟨p,hp,hw⟩, q,hq,hw'⟩

theorem band_disjoint (hz : z ∈ Band K) (hc : IsPreconnected K) (hs : K ⊆ H.locus p) :
    Disjoint p (H.M z) :=
  Finset.disjoint_left.mpr fun _ ha hz' => H.straddle hc
    (fun _ hk => H.mem_M.mp (hs hk ha)) hz.1 hz.2 (H.mem_M.mp hz')

private theorem freq_band {ι : Type*} {l : Filter ι} {f : ι → ℂ}
    (hf : Tendsto f l (𝓝 z)) (hn : ¬ Pinch K z) (hy : y ∈ K)
    (hd : (∃ᶠ i in l, dist (f i) y < 1) ∧ (∃ᶠ i in l, 1 < dist (f i) y)) :
    ∃ᶠ i in l, f i ∈ Band K := by
  obtain ⟨p,hp,hdp⟩ := not_subset.mp hn
  rw [Metric.mem_sphere, dist_comm] at hdp
  rcases lt_or_gt_of_ne hdp with hp'|hp'
  · exact (hd.2.and_eventually ((hf.dist tendsto_const_nhds).eventually
      (gt_mem_nhds hp'))).mono fun _ h => ⟨⟨p,hp,h.2⟩,y,hy,h.1⟩
  · exact (hd.1.and_eventually ((hf.dist tendsto_const_nhds).eventually
      (lt_mem_nhds hp'))).mono fun _ h => ⟨⟨y,hy,h.1⟩,p,hp,h.2⟩

theorem freq_band_arc (hy : y ∈ K) (hne : x ≠ y) (hlt : dist x y < 2)
    (hd : dist (x + ray t) y = 1) (hn : ¬ Pinch K (x + ray t)) :
    ∃ᶠ s in 𝓝 t, x + ray s ∈ Band K :=
  freq_band (continuous_const.add continuous_ray).continuousAt hn hy (ray_straddle hne hlt hd)

theorem tendsto_radial_one (y : ℂ) (t : ℝ) :
    Tendsto (fun r : ℝ => y + r • ray t) (𝓝 1) (𝓝 (y + ray t)) := by
  have h : Continuous (fun r : ℝ => y + r • ray t) := by fun_prop
  simpa [ContinuousAt] using h.continuousAt (x := 1)

theorem dist_radial (y : ℂ) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dist (y + r • ray t) y = r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_ray, mul_one, Real.norm_of_nonneg hr]

theorem freq_band_radial (hy : y ∈ K) (hn : ¬ Pinch K (y + ray t)) :
    ∃ᶠ r : ℝ in 𝓝 1, y + r • ray t ∈ Band K := by
  apply freq_band (tendsto_radial_one y t) hn hy
  constructor
  · have he : ∀ᶠ r : ℝ in 𝓝[<] 1, _ :=
      (show ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 from Ioo_mem_nhdsLT zero_lt_one).mono
        fun r hr => (dist_radial y t hr.1.le).trans_lt hr.2
    exact he.frequently.filter_mono nhdsWithin_le_nhds
  · have he : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < dist (y + r • ray t) y := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      rwa [dist_radial y t (zero_le_one.trans hr.le)]
    exact he.frequently.filter_mono nhdsWithin_le_nhds

theorem mem_closure_band (hc : IsPreconnected K) (hnt : K.Nontrivial)
    (hy : y ∈ K) (hd : dist y z = 1) : z ∈ closure (Band K) := by
  obtain ⟨t, rfl⟩ := exists_add_ray_eq hd
  suffices hf : ∃ᶠ s in 𝓝 t, ¬ Pinch K (y + ray s) by
    by_contra hn
    obtain ⟨s,hp,hs⟩ := (hf.and_eventually ((continuous_const.add continuous_ray).continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hn))).exists
    obtain ⟨r,hr,hr'⟩ := ((freq_band_radial hy hp).and_eventually
      ((tendsto_radial_one y s).eventually (isClosed_closure.isOpen_compl.eventually_mem hs))).exists
    exact hr' (subset_closure hr)
  by_cases hp : Pinch K (y + ray t)
  · exact ((eventually_ray_ne t (ray t)).frequently.filter_mono nhdsWithin_le_nhds).mono
      fun _ hne h => hne (add_left_cancel (h.eq hp hc hnt))
  · exact frequently_nhds_iff.mpr fun _ ht _ => ⟨_,ht,hp⟩

end OAI.Geometry.PlaneColoring.Cover
