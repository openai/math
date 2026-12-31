module

public import OAI.Geometry.PlaneColoring.LocalPalettes
public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Elementary palette properties

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover) {x y : ℂ} {a b : Color} {p q : Palette} {s t : ℝ}

lemma M_nonempty (x : ℂ) : (H.M x).Nonempty := by
  obtain ⟨a, ha⟩ := H.cover x
  exact ⟨a, H.mem_M.mpr ha⟩

lemma eventually_M_subset_pair (x : ℂ) :
    ∀ᶠ z : Cover × ℂ in 𝓝 (H, x), z.1.M z.2 ⊆ H.M x := by
  change ∀ᶠ z : Cover × ℂ in 𝓝 (H, x), ∀ a, a ∈ z.1.M z.2 → a ∈ H.M x
  rw [eventually_all]
  intro a
  simp only [mem_M]
  by_cases hx : x ∈ H a
  · exact Eventually.of_forall fun _ _ => hx
  · obtain ⟨K, hK, hxK, hKa⟩ := exists_compact_subset (H.closed a).isOpen_compl hx
    have ho : IsOpen {G : Cover | Disjoint (G a) K} := by
      exact TopologicalSpace.GenerateOpen.basic _ ⟨a, K, hK, rfl⟩
    have he : ∀ᶠ G : Cover in 𝓝 H, Disjoint (G a) K :=
      ho.mem_nhds (disjoint_left.mpr fun _ ha hk => hKa hk ha)
    have he' : ∀ᶠ y in 𝓝 x, y ∈ K := mem_interior_iff_mem_nhds.mp hxK
    filter_upwards [continuous_fst.continuousAt.eventually he,
      continuous_snd.continuousAt.eventually he'] with z hz hk ha
    exact (disjoint_left.mp hz ha hk).elim

lemma eventually_M_subset (x : ℂ) : ∀ᶠ y in 𝓝 x, H.M y ⊆ H.M x :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (H.eventually_M_subset_pair x)

lemma frequently_interior (ha : x ∈ H a) : ∃ᶠ y in 𝓝 x, y ∈ interior (H a) := by
  rw [← mem_closure_iff_frequently, H.regular]
  exact ha

lemma eq_of_mem_of_interior (ha : x ∈ H a) (hb : x ∈ interior (H b)) : a = b := by
  obtain ⟨_, ha', hb'⟩ :=
    ((H.frequently_interior ha).and_eventually (isOpen_interior.eventually_mem hb)).exists
  exact H.unique ha' hb'

lemma M_eq_singleton : H.M x = {a} ↔ x ∈ interior (H a) := by
  constructor
  · intro h
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [H.eventually_M_subset x] with y hy
    rw [h] at hy
    obtain ⟨b, hb⟩ := H.M_nonempty y
    obtain rfl := Finset.mem_singleton.mp (hy hb)
    exact H.mem_M.mp hb
  · intro ha
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨H.mem_M.mpr (interior_subset ha),
      fun _ hb => H.eq_of_mem_of_interior (H.mem_M.mp hb) ha⟩

lemma dense_interior : Dense {x | ∃ a, x ∈ interior (H a)} := by
  intro x
  obtain ⟨a, ha⟩ := H.cover x
  exact mem_closure_iff_frequently.mpr <| (H.frequently_interior ha).mono fun _ h => ⟨a, h⟩

lemma isClosed_locus (p : Palette) : IsClosed (H.locus p) := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨_, (hy : p ⊆ _), h⟩ := (hx.and_eventually (H.eventually_M_subset x)).exists
  exact hy.trans h

lemma isClosed_card_M (n : ℕ) : IsClosed {x | n ≤ (H.M x).card} := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨_, (hy : n ≤ _), h⟩ := (hx.and_eventually (H.eventually_M_subset x)).exists
  exact hy.trans (Finset.card_le_card h)

lemma M_subset_used {s : Set ℂ} (hx : x ∈ s) : H.M x ⊆ H.used s :=
  fun _ ha => H.mem_used.mpr ⟨x, hx, ha⟩

lemma used_subset {s : Set ℂ} (h : ∀ x ∈ s, H.M x ⊆ p) : H.used s ⊆ p := by
  intro a ha
  obtain ⟨x, hx, hx'⟩ := H.mem_used.mp ha
  exact h x hx hx'

@[simp] lemma M_shift (x z : ℂ) : (H.shift z).M x = H.M (x + z) := by
  ext; simp only [mem_M, mem_shift]

lemma live_iff_ray :
    H.Live x p ↔ p ⊆ H.M x ∧ ∀ t, ¬ H.M (x + ray t) ⊆ p := by
  constructor
  · exact fun h => ⟨h.1, fun t => h.2 _ (dist_add_ray x t)⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun y hd => ?_⟩
    obtain ⟨t, rfl⟩ := exists_add_ray_eq hd
    exact h t

lemma isClosed_live_pair (p : Palette) :
    IsClosed {z : Cover × ℂ | z.1.Live z.2 p} := by
  rw [isClosed_iff_frequently]
  simp only [mem_ofPred, live_iff_ray]
  rintro ⟨H, x⟩ hf

  constructor
  · obtain ⟨_, ⟨hp, -⟩, h⟩ := (hf.and_eventually (H.eventually_M_subset_pair x)).exists
    exact hp.trans h
  · intro t ht
    have hm : Tendsto (fun z : Cover × ℂ => (z.1, z.2 + ray t)) (𝓝 (H, x))
        (𝓝 (H, x + ray t)) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousAt
    obtain ⟨_, ⟨-, hp⟩, h⟩ :=
      (hf.and_eventually (hm.eventually (H.eventually_M_subset_pair _))).exists
    exact hp t (h.trans ht)

lemma isClosed_live (p : Palette) : IsClosed {x | H.Live x p} :=
  (isClosed_live_pair p).preimage (continuous_const.prodMk continuous_id)

lemma dense_M_locallyConstant {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) :
    Dense {x : X | ∀ᶠ y in 𝓝 x, H.M (f y) = H.M (f x)} := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  have hm : ∃ n, ∃ x ∈ U, (H.M (f x)).card = n := ⟨_, x, hx, rfl⟩
  obtain ⟨y, hy, hyn⟩ := Nat.find_spec hm
  refine ⟨y, hy, ?_⟩
  change ∀ᶠ z in 𝓝 y, _
  filter_upwards [hf.continuousAt.eventually (H.eventually_M_subset (f y)),
    hU.eventually_mem hy] with z hz hzU
  exact Finset.eq_of_subset_of_card_le hz (hyn.le.trans (Nat.find_min' hm ⟨z, hzU, rfl⟩))

lemma dense_regular (x : ℂ) : Dense {t | H.Regular x t} :=
  H.dense_M_locallyConstant (continuous_const.add continuous_ray)

lemma frequently_regular (x : ℂ) (t : ℝ) : ∃ᶠ s in 𝓝 t, H.Regular x s :=
  mem_closure_iff_frequently.mp (H.dense_regular x t)

variable {H}

lemma Live.subset (h : H.Live x p) : p ⊆ H.M x := h.1

lemma Reading.eq (h : H.Reading x t p) : H.M (x + ray t) = p :=
  (show ∀ᶠ s in 𝓝 t, H.M (x + ray s) = p from h).self_of_nhds

lemma Reading.eventually (h : H.Reading x t p) : ∀ᶠ s in 𝓝 t, H.Reading x s p :=
  eventually_eventually_nhds.mpr h

lemma Reading.regular (h : H.Reading x t p) : H.Regular x t := by
  unfold Regular
  rw [h.eq]
  exact h

lemma Regular.reading (h : H.Regular x t) : H.Reading x t (H.M (x + ray t)) := h

lemma Regular.eventually (h : H.Regular x t) : ∀ᶠ s in 𝓝 t, H.Regular x s :=
  h.reading.eventually.mono fun _ h => h.regular

lemma Reading.congr_ray (h : H.Reading x t p) (heq : ray s = ray t) :
    H.Reading x s p := by
  have he : map ray (𝓝 s) = map ray (𝓝 t) := by rw [map_ray_nhds, map_ray_nhds, heq]
  change ∀ᶠ u in map ray (𝓝 s), H.M (x + u) = p
  rw [he]
  exact h

lemma Regular.congr_ray (h : H.Regular x t) (heq : ray s = ray t) : H.Regular x s :=
  (h.reading.congr_ray heq).regular

lemma isOpen_regular (H : Cover) (x : ℂ) : IsOpen {t | H.Regular x t} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Regular.eventually h

lemma Reading.letter (h : H.Reading x t p) : H.Letter x p := ⟨_, h⟩

lemma Reading.blocker (h : H.Reading x t p) (hp : 2 ≤ p.card) : H.Blocker x p :=
  ⟨h.letter, hp⟩

lemma Regular.letter (h : H.Regular x t) : H.Letter x (H.M (x + ray t)) := h.reading.letter

lemma Letter.nonempty (h : H.Letter x p) : p.Nonempty := by
  obtain ⟨_, hr⟩ := h
  rw [← hr.eq]
  exact H.M_nonempty _

lemma Letter.not_live (h : H.Letter x p) : ¬ H.Live x p := by
  obtain ⟨t, hr⟩ := h
  exact fun hl => hl.2 _ (dist_add_ray x t) (le_of_eq hr.eq)

lemma Blocker.letter (h : H.Blocker x p) : H.Letter x p := h.1

lemma Blocker.card_ge (h : H.Blocker x p) : 2 ≤ p.card := h.2

lemma Blocker.not_live (h : H.Blocker x p) : ¬ H.Live x p := h.letter.not_live

end OAI.Geometry.PlaneColoring.Cover
