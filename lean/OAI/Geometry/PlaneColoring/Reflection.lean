module

public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties
public import OAI.Geometry.PlaneColoring.BeamFilter
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
public import OAI.Geometry.PlaneColoring.Cover.Topology

/-!
# Symmetries of the local geometry

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring

open scoped ComplexConjugate

namespace Cover

/-! ## Color permutations -/

variable (H : Cover) (σ : Equiv.Perm Color)

/-- Relabel the colors by σ: color a becomes σ a. -/
def relabel : Cover where
  region i := H (σ.symm i)
  cover x := by
    obtain ⟨i, hi⟩ := H.cover x
    exact ⟨σ i, by simpa only [σ.symm_apply_apply] using hi⟩
  regular _ := H.regular _
  unique _ _ _ ha hb := σ.symm.injective (H.unique ha hb)
  proper _ _ _ ha hb := H.proper ha hb

lemma region_relabel (a : Color) : H.relabel σ a = H (σ.symm a) := rfl

@[simp] lemma region_relabel_apply (a : Color) : H.relabel σ (σ a) = H a := by
  rw [region_relabel, σ.symm_apply_apply]

@[simp] lemma M_relabel (x : ℂ) : (H.relabel σ).M x = (H.M x).image σ := by
  ext a
  obtain ⟨a, rfl⟩ := σ.surjective a
  simp [mem_M]

lemma continuous_relabel : Continuous (fun H : Cover => H.relabel σ) :=
  continuous_of_isClosed fun _ => isClosed_mem _

lemma shift_relabel (z : ℂ) : (H.relabel σ).shift z = (H.shift z).relabel σ := by
  ext
  rfl

lemma relabel_relabel (τ : Equiv.Perm Color) :
    (H.relabel σ).relabel τ = H.relabel (σ.trans τ) := by
  ext
  rfl

@[simp] lemma relabel_relabel_symm : (H.relabel σ).relabel σ.symm = H := by
  ext
  simp [region_relabel]

@[simp] lemma live_relabel (x : ℂ) (p : Palette) :
    (H.relabel σ).Live x (p.image σ) ↔ H.Live x p := by
  simp only [Live, M_relabel, Finset.image_subset_image_iff σ.injective]

@[simp] lemma edge_relabel (x : ℂ) (a b : Color) :
    (H.relabel σ).Edge x (σ a) (σ b) ↔ H.Edge x a b := by
  simp [Edge]

@[simp] lemma hard_relabel (x : ℂ) : (H.relabel σ).Hard x ↔ H.Hard x := by
  unfold Hard
  rw [σ.surjective.forall]
  simp

@[simp] lemma reading_relabel (x : ℂ) (t : ℝ) (p : Palette) :
    (H.relabel σ).Reading x t (p.image σ) ↔ H.Reading x t p := by
  simp only [Reading, M_relabel, Finset.image_inj σ.injective]

@[simp] lemma regular_relabel (x : ℂ) (t : ℝ) :
    (H.relabel σ).Regular x t ↔ H.Regular x t := by simp [Regular]

@[simp] lemma letter_relabel (x : ℂ) (p : Palette) :
    (H.relabel σ).Letter x (p.image σ) ↔ H.Letter x p := by simp [Letter]

@[simp] lemma blocker_relabel (x : ℂ) (p : Palette) :
    (H.relabel σ).Blocker x (p.image σ) ↔ H.Blocker x p := by
  simp only [Blocker, letter_relabel, Finset.card_image_of_injective _ σ.injective]

@[simp] lemma live_pair_relabel (x : ℂ) (a b : Color) :
    (H.relabel σ).Live x {σ a, σ b} ↔ H.Live x {a,b} := by
  simpa using H.live_relabel σ x {a,b}

@[simp] lemma blocker_pair_relabel (x : ℂ) (a b : Color) :
    (H.relabel σ).Blocker x {σ a, σ b} ↔ H.Blocker x {a,b} := by
  simpa using H.blocker_relabel σ x {a,b}

private lemma relabel_persist {B : Set ℂ} {P : Cover → Prop}
    (h : ∀ᶠ K in 𝓝 H, AgreeOff B K H → P K) :
    ∀ᶠ K in 𝓝 (H.relabel σ), AgreeOff B K (H.relabel σ) → P (K.relabel σ.symm) := by
  have ht := (continuous_relabel σ.symm).continuousAt (x := H.relabel σ)
  unfold ContinuousAt at ht
  simp only [relabel_relabel_symm] at ht
  filter_upwards [ht.eventually h] with K hK ha
  exact hK (fun z hz a => by simpa [region_relabel] using ha z hz (σ a))

private lemma relabel_inherit {x y : ℂ} {K : Cover}
    (h : ∀ a, x ∈ H a → y ∈ K.relabel σ.symm a) :
    ∀ a, x ∈ H.relabel σ a → y ∈ K a := fun a => by
  simpa [region_relabel] using h (σ.symm a)

instance [H.Good] : (H.relabel σ).Good where
  persistence_multi hu _ hB := by
    filter_upwards [H.relabel_persist σ (Good.persistence_multi H hu hB)] with K hK ha
    obtain ⟨z, hz, h⟩ := hK ha
    exact ⟨z, hz, H.relabel_inherit σ h⟩

  persistence_pair hd _ _ hu hv _ hB := by
    filter_upwards [H.relabel_persist σ (Good.persistence_pair H hd hu hv hB)] with K hK ha
    obtain ⟨x, hx, y, hy, hd, ha₁, ha₂⟩ := hK ha
    exact ⟨x, hx, y, hy, hd, H.relabel_inherit σ ha₁, H.relabel_inherit σ ha₂⟩
  persistence_ray q _ _ hu _ hB := by
    filter_upwards [H.relabel_persist σ (Good.persistence_ray H q hu hB)] with K hK ha
    obtain ⟨x, hx, ha₁, ha₂⟩ := hK ha
    exact ⟨x, hx, H.relabel_inherit σ ha₁, H.relabel_inherit σ ha₂⟩
  persistence_arc := by
    intro n x t U hu p hp B hB
    have hp' : ∀ᶠ s in 𝓝 t, ∀ a ∈ p.image σ.symm, x + (n:ℝ) • ray s ∈ H a := by
      filter_upwards [hp] with s hs a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hs b hb
    filter_upwards [H.relabel_persist σ (Good.persistence_arc H n hu _ hp' hB)] with K hK ha
    obtain ⟨z, hz⟩ := hK ha
    refine ⟨z, ?_⟩
    filter_upwards [hz] with s hs
    exact ⟨hs.1, fun a ha => by
      simpa [region_relabel] using hs.2 _ (Finset.mem_image_of_mem _ ha)⟩
  recurrence := by
    refine (Good.recurrence H).mono ?_
    rintro t ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    simp_rw [shift_relabel]
    exact (continuous_relabel σ).continuousAt.tendsto.comp h

end Cover

/-! ## Reflection -/

private lemma conj_smul (r : ℝ) (x : ℂ) : conj (r • x) = r • conj x :=
  Complex.conjCLE.map_smul r x

private lemma conj_map_beam_le (x : ℂ) (t : ℝ) :
    map conj (beam x t) ≤ beam (conj x) (-t) := by
  change Tendsto conj _ _
  rw [tendsto_beam_iff]
  refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left (beam_le_nhds x t), ?_⟩
  rw [ray_neg]
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_normalize_beam x t)
  simpa only [Function.comp_def, ← map_sub, NormedSpace.normalize, conj_smul, Complex.norm_conj]
    using ht

lemma map_conj_beam (x : ℂ) (t : ℝ) :
    map conj (beam x t) = beam (conj x) (-t) := by
  refine le_antisymm (conj_map_beam_le x t) ?_
  simpa [map_map, Function.comp_def] using
    map_mono (m := conj) (conj_map_beam_le (conj x) (-t))

namespace Cover

variable (H : Cover)

/-- Reflection via complex conjugation. -/
def reflect : Cover where
  region a := Complex.conjCLE.toHomeomorph ⁻¹' H a
  cover x := H.cover (conj x)
  regular _ := by rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_closure, H.regular]
  unique := by
    intro x a b
    rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_interior]
    exact fun ha hb => H.unique ha hb
  proper := by
    intro x y a
    rw [← Homeomorph.preimage_interior, ← Complex.dist_conj_conj]
    exact fun ha hb => H.proper ha hb

lemma region_reflect (a : Color) : H.reflect a = conj ⁻¹' H a := rfl

@[simp] lemma mem_reflect (x : ℂ) (a : Color) : x ∈ H.reflect a ↔ conj x ∈ H a := Iff.rfl

@[simp] lemma M_reflect (x : ℂ) : H.reflect.M x = H.M (conj x) := by
  ext; simp [mem_M]

lemma continuous_reflect : Continuous reflect :=
  continuous_of_isClosed fun a =>
    isClosed_mem_of continuous_fst (Complex.continuous_conj.comp continuous_snd) a

@[simp] lemma reflect_reflect : H.reflect.reflect = H := by ext; simp

lemma shift_reflect (z : ℂ) : H.reflect.shift z = (H.shift (conj z)).reflect := by
  ext; simp

private lemma preimage_mem_conj {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) :
    conj ⁻¹' s ∈ 𝓝 (conj x) := by
  exact Complex.continuous_conj.continuousAt.preimage_mem_nhds (by simpa using hs)

private lemma conj_surj : Function.Surjective (starRingEnd ℂ) :=
  Function.Involutive.surjective starRingEnd_self_apply

@[simp] lemma live_reflect (x : ℂ) (p : Palette) :
    H.reflect.Live x p ↔ H.Live (conj x) p := by
  unfold Live
  conv_rhs => rw [conj_surj.forall]
  simp

@[simp] lemma hard_reflect (x : ℂ) : H.reflect.Hard x ↔ H.Hard (conj x) := by
  unfold Hard
  conv_rhs =>
    enter [a, _]
    rw [conj_surj.exists]
  simp

@[simp] lemma reading_reflect (x : ℂ) (t : ℝ) (p : Palette) :
    H.reflect.Reading x t p ↔ H.Reading (conj x) (-t) p := by
  have hm : 𝓝 (-t) = map (fun s => -s) (𝓝 t) := ((Homeomorph.neg ℝ).map_nhds_eq t).symm
  rw [Reading, Reading, hm, eventually_map]
  simp [ray_neg]

@[simp] lemma regular_reflect (x : ℂ) (t : ℝ) :
    H.reflect.Regular x t ↔ H.Regular (conj x) (-t) := by simp [Regular, ray_neg]

@[simp] lemma letter_reflect (x : ℂ) (p : Palette) :
    H.reflect.Letter x p ↔ H.Letter (conj x) p := by
  unfold Letter
  conv_rhs => rw [neg_surjective.exists]
  simp

@[simp] lemma blocker_reflect (x : ℂ) (p : Palette) :
    H.reflect.Blocker x p ↔ H.Blocker (conj x) p := by simp [Blocker]

private lemma edge_of_reflect {x : ℂ} {a b : Color} (h : H.reflect.Edge x a b) :
    H.Edge (conj x) a b := by
  refine ⟨h.1, ?_⟩
  intro U hU hd
  apply h.2 (conj ⁻¹' U) (Complex.continuous_conj.continuousAt.preimage_mem_nhds hU)
  intro K hK hc hp y hy z hz
  have hsub : conj '' K ⊆ U ∩ (H a ∩ H b) := image_subset_iff.mpr hK
  exact Complex.isometry_conj.injective
    (hd hsub (hc.image Complex.continuous_conj)
      (hp.image _ Complex.continuous_conj.continuousOn) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz))

@[simp] lemma edge_reflect (x : ℂ) (a b : Color) :
    H.reflect.Edge x a b ↔ H.Edge (conj x) a b := by
  refine ⟨edge_of_reflect H, ?_⟩
  simpa using edge_of_reflect H.reflect (x := conj x) (a := a) (b := b)

private lemma reflect_persist {B : Set ℂ} {P : Cover → Prop}
    (h : ∀ᶠ K in 𝓝 H, AgreeOff (conj ⁻¹' B) K H → P K) :
    ∀ᶠ K in 𝓝 H.reflect, AgreeOff B K H.reflect → P K.reflect := by
  have ht := continuous_reflect.continuousAt (x := H.reflect)
  rw [ContinuousAt, reflect_reflect] at ht
  filter_upwards [ht.eventually h] with K hK ha
  exact hK (fun z hz a => by simpa using ha (conj z) hz a)

private lemma conj_bd {B : Set ℂ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (conj ⁻¹' B) :=
  Complex.isometry_conj.antilipschitzWith.isBounded_preimage hB

instance [H.Good] : H.reflect.Good where
  persistence_multi hu _ hB := by
    filter_upwards [H.reflect_persist
      (Good.persistence_multi H (preimage_mem_conj hu) (conj_bd hB))] with K hK ha
    obtain ⟨x, hx, h⟩ := hK ha
    exact ⟨conj x, hx, h⟩
  persistence_pair hd _ _ hu hv _ hB := by
    filter_upwards [H.reflect_persist
      (Good.persistence_pair H (by simpa using hd) (preimage_mem_conj hu)
        (preimage_mem_conj hv) (conj_bd hB))] with K hK ha
    obtain ⟨x, hx, y, hy, hd', h⟩ := hK ha
    exact ⟨conj x, hx, conj y, hy, by simpa using hd', h⟩
  persistence_ray q _ _ hu _ hB := by
    filter_upwards [H.reflect_persist
      (Good.persistence_ray H (-q) (preimage_mem_conj hu) (conj_bd hB))] with K hK ha
    obtain ⟨x, hx, h₁, h₂⟩ := hK ha
    exact ⟨conj x, hx, h₁, by simpa [ray_neg] using h₂⟩
  persistence_arc := by
    intro n x t U hu p hp B hB
    have hu' : conj ⁻¹' U ∈ 𝓝 (conj x + (n:ℝ) • ray (-t)) := by
      simpa only [map_add, conj_smul, ray_neg] using preimage_mem_conj hu
    have hp' : ∀ᶠ s in 𝓝 (-t), ∀ a ∈ p, conj x + (n:ℝ) • ray s ∈ H a := by
      have hm : 𝓝 (-t) = map (fun s => -s) (𝓝 t) := ((Homeomorph.neg ℝ).map_nhds_eq t).symm
      rw [hm, eventually_map]
      simpa only [mem_reflect, map_add, conj_smul, ray_neg] using hp
    filter_upwards [H.reflect_persist (Good.persistence_arc H n hu' p hp' (conj_bd hB))] with K hK ha
    obtain ⟨z, hz⟩ := hK ha
    refine ⟨conj z, ?_⟩
    simpa only [mem_preimage, mem_reflect, map_add, conj_smul, ray_neg, starRingEnd_self_apply]
      using continuous_neg.continuousAt.eventually hz
  recurrence := by
    refine ((Good.recurrence H).preimage (Homeomorph.neg ℝ).isOpenMap).mono ?_
    rintro t ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    change Tendsto (fun i => H.shift ((n i:ℝ) • ray (-t))) atTop (𝓝 H) at h
    simp_rw [ray_neg] at h
    simp_rw [shift_reflect, conj_smul]
    exact continuous_reflect.continuousAt.tendsto.comp h

end Cover
end OAI.Geometry.PlaneColoring
