module

public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties
public import OAI.Geometry.PlaneColoring.BeamFilter

/-!
# Basic tangent directions
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem isClosed_freq_beam (x : ℂ) (P : ℂ → Prop) :
    IsClosed {t | ∃ᶠ y in beam x t, P y} := by
  let S := {z : ℂ × ℂ | ∃ y, (y, NormedSpace.normalize (y - x)) = z ∧ P y}
  have : {t | ∃ᶠ y in beam x t, P y} = (fun t => (x, ray t)) ⁻¹' closure S := by
    ext t
    rw [mem_ofPred, beam_eq_comap, frequently_comap, mem_preimage, mem_closure_iff_frequently]
    rfl
  rw [this]
  exact isClosed_closure.preimage (continuous_const.prodMk continuous_ray)

theorem eventually_beam_change {P : ℂ → Prop} (h : ∀ᶠ y in beam x t, P y) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ y in beam x s, P y :=
  (isClosed_freq_beam x (fun y => ¬ P y)).isOpen_compl.eventually_mem
    (show ¬ (∃ᶠ y in beam x t, ¬ P y) by simpa [not_frequently] using h)
    |>.mono fun _ hs => by
      change ¬ (∃ᶠ y in beam x _, ¬ P y) at hs
      simpa [not_frequently] using hs

theorem eventually_nhdsNE_of_beams {P : ℂ → Prop} (h : ∀ t, ∀ᶠ y in beam x t, P y) :
    ∀ᶠ y in 𝓝[≠] x, P y := by
  have hc := isCompact_sphere (0 : ℂ) 1
  have he : ∀ᶠ y in 𝓝 x, ∀ d ∈ Metric.sphere 0 1,
      NormedSpace.normalize (y-x) = d → P y := by
    apply hc.eventually_forall_of_forall_eventually
    intro d hd
    obtain ⟨t, rfl⟩ := exists_ray_eq (by simpa using hd : ‖d‖ = 1)
    specialize h t
    rw [beam_eq_comap, eventually_comap] at h
    filter_upwards [h] with z hz hz'
    exact hz _ (Prod.ext rfl hz')
  rw [eventually_nhdsWithin_iff]
  filter_upwards [he] with y hy hne
  apply hy _ _ rfl
  rw [Metric.mem_sphere, dist_zero_right, NormedSpace.norm_normalize_eq_one_iff]
  exact sub_ne_zero.mpr hne

theorem freq_beam_of_nhdsNE {P : ℂ → Prop} (h : ∃ᶠ y in 𝓝[≠] x, P y) :
    ∃ t, ∃ᶠ y in beam x t, P y := by
  by_contra! hn
  apply h
  apply eventually_nhdsNE_of_beams
  intro t
  simpa [not_frequently] using hn t

theorem freq_ne_of_connected {K : Set ℂ} (h : IsPreconnected K)
    (hnt : K.Nontrivial) (hx : x ∈ K) : ∃ᶠ y in 𝓝[≠] x, y ∈ K := by
  obtain ⟨z, hz, hne⟩ := hnt.exists_ne x
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro U hxU hU
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hr (dist_pos.mpr hne))
  obtain ⟨hdr, hdz⟩ := lt_min_iff.mp hd'
  have hdi : d ∈ Icc (dist x x) (dist z x) := ⟨by simpa using hd.le, hdz.le⟩
  obtain ⟨y, hy, rfl⟩ := h.intermediate_value hx hz (f := fun y => dist y x) (by fun_prop) hdi
  exact ⟨y, hs hdr, hy, dist_pos.mp hd⟩

theorem Tangent.mem (h : H.Tangent x a t) : a ∈ H.M x :=
  H.mem_M.mpr (isClosed_iff_frequently.mp (H.closed a) x
    ((show ∃ᶠ y in beam x t, y ∈ H a from h).filter_mono (beam_le_nhds x t)))

theorem Tangent.congr (h : H.Tangent x a s) (e : ray s = ray t) : H.Tangent x a t := by
  rwa [Tangent, ← beam_congr_ray e]

theorem isClosed_tangent (H : Cover) (x : ℂ) (a : Color) : IsClosed {t | H.Tangent x a t} :=
  isClosed_freq_beam _ _

theorem tangent_of_mem (ha : a ∈ H.M x) : ∃ t, H.Tangent x a t := by
  apply freq_beam_of_nhdsNE
  by_cases hi : x ∈ interior (H a)
  · exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hi)
      |>.filter_mono nhdsWithin_le_nhds).frequently
  · rw [frequently_nhdsWithin_iff]
    exact (H.frequently_interior (H.mem_M.mp ha)).mono fun y hy =>
      ⟨interior_subset hy, ne_of_mem_of_not_mem hy hi⟩

theorem exists_tangent (H : Cover) (x : ℂ) (t : ℝ) : ∃ a, H.Tangent x a t :=
  frequently_exists.mp (Eventually.of_forall H.cover).frequently

theorem ThroughTangent.tangent (h : H.ThroughTangent x a t) : H.Tangent x a t :=
  Frequently.mono h fun _ hy => connectedComponentIn_subset _ _ hy

theorem ThroughTangent.congr (h : H.ThroughTangent x a s) (e : ray s = ray t) :
    H.ThroughTangent x a t := by
  rwa [ThroughTangent, ← beam_congr_ray e]

theorem isClosed_throughTangent (H : Cover) (x : ℂ) (a : Color) :
    IsClosed {t | H.ThroughTangent x a t} :=
  isClosed_freq_beam _ _

theorem through_iff : H.Through x a ↔ (connectedComponentIn (H a) x).Nontrivial := by
  constructor
  · rintro ⟨t, ht⟩
    have hn : ∀ᶠ y in beam x t, y ≠ x := beam_le_nhdsNE x t self_mem_nhdsWithin
    obtain ⟨y, hy, hne⟩ := (Frequently.and_eventually ht hn).exists
    exact ⟨y, hy, x, mem_connectedComponentIn (H.mem_M.mp ht.tangent.mem), hne⟩
  · exact fun h => freq_beam_of_nhdsNE <|
      freq_ne_of_connected isPreconnected_connectedComponentIn h
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp h.nonempty))

theorem Solid.through (h : H.Solid x a) : H.Through x a := by
  obtain ⟨t, _, ht, -⟩ := h
  exact ⟨_, ht⟩

theorem throughTangent_of_beam (h : ∀ᶠ y in beam x t, a ∈ H.M y) :
    H.ThroughTangent x a t := by
  simp only [mem_M] at h
  obtain ⟨ε, hε, hs⟩ := (beam_basis x t).eventually_iff.mp h
  have hsub := (isPreconnected_sector x t ε).closure.subset_connectedComponentIn
    (vertex_mem_closure_sector x t hε) (closure_minimal hs (H.closed a))
  have he : ∀ᶠ y in beam x t, y ∈ sector x t ε := sector_mem_beam x t hε
  exact he.frequently.mono fun _ hy => hsub (subset_closure hy)

theorem noncollinear_of_lt {s t : ℝ} (hst : s < t) (ht : t < s + 3) :
    ray s ≠ ray t ∧ ray s ≠ -ray t := by
  constructor
  · exact fun h => hst.ne (ray_inj (abs_lt.mpr ⟨by linarith, by linarith⟩) h)
  · rw [← ray_sub_three]
    exact fun h => (show t - 3 < s by linarith).ne'
      (ray_inj (abs_lt.mpr ⟨by linarith, by linarith⟩) h)

theorem solid_of_beam (h : ∀ᶠ y in beam x t, a ∈ H.M y) : H.Solid x a := by
  have he : ∀ᶠ s in 𝓝[>] t, t < s ∧ s < t + 3 :=
    Ioo_mem_nhdsGT (by linarith)
  obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ :=
    (he.and ((eventually_beam_change h).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, s, throughTangent_of_beam h, throughTangent_of_beam hs'',
    noncollinear_of_lt hs hs'⟩

end OAI.Geometry.PlaneColoring.Cover
