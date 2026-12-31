module

public import OAI.Geometry.PlaneColoring.Cover.LiveInterfaceGraph
import OAI.GeometricTopology.Continuum.BoundaryBumping
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Fourfold dust

-/

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

lemma used_card_ge_three (h : IsConnected K) (hd : ∀ x ∈ K, ∃ y ∈ K, dist x y = 1) :
    3 ≤ (H.used K).card := by
  by_contra! hn
  -- Every palette singleton: otherwise it is the whole used palette of
  -- size two, impossible since it is live and sees a neighbor in K.
  have hint : ∀ x ∈ K, ∀ a, x ∈ H a → x ∈ interior (H a) := by
    intro x hx a ha
    have hs := Finset.singleton_subset_iff.mpr (H.mem_M.mpr ha)
    have hxsub := H.M_subset_used hx
    have hl := H.live_card_le_two ((Finset.card_le_card hxsub).trans (by omega))
    have hne : H.M x ≠ H.used K := by
      obtain ⟨y, hy, hxy⟩ := hd x hx
      exact fun h => hl.2 y hxy (by rw [h]; exact H.M_subset_used hy)
    have hc : (H.M x).card < (H.used K).card :=
      lt_of_not_ge fun h => hne (Finset.eq_of_subset_of_card_le hxsub h)
    exact H.M_eq_singleton.mp
      (Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton]; omega)).symm
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨y, hy, hxy⟩ := hd x hx
  obtain ⟨a, ha⟩ := H.cover x
  have hya : y ∉ H a := fun h => H.interior_dist_ne (hint x hx a ha) h hxy
  have hcov : K ⊆ interior (H a) ∪ (H a)ᶜ := by
    intro z hz
    by_cases ha : z ∈ H a
    · exact .inl (hint z hz a ha)
    · exact .inr ha
  obtain ⟨_, _, hz, hz'⟩ := h.isPreconnected _ _ isOpen_interior (H.closed a).isOpen_compl
    hcov ⟨x, hx, hint x hx a ha⟩ ⟨y, hy, hya⟩
  exact hz' (interior_subset hz)

/-- An arc of 120 degrees needs three colors. -/
private lemma three_on_arc (z : ℂ) (t : ℝ) :
    3 ≤ (H.used ((fun s => z + ray s) '' Icc (t-1) (t+1))).card := by
  apply H.used_card_ge_three
  · exact (isConnected_Icc (by linarith)).image _ (by fun_prop)
  rintro _ ⟨s, ⟨lo, hi⟩, rfl⟩
  rcases le_total s t with hs | hs
  · refine ⟨_, ⟨s + 1, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [dist_add_left, dist_ray_add_one]
  · refine ⟨_, ⟨s - 1, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [dist_add_left, dist_comm]
    simpa using dist_ray_add_one (s - 1)

open scoped RealInnerProductSpace

private lemma pack_arc (hne : x ≠ y) (hd : dist x y ≤ 1) :
    ∃ z t, ∀ s ∈ Icc (t-1) (t+1), dist (z + ray s) y < 1 ∧ 1 < dist (z + ray s) x := by
  obtain ⟨t, ht⟩ := exists_ray_eq
    (NormedSpace.norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne.symm))
  let r := dist x y / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  have hr' : r < 1 := by dsimp [r]; linarith
  have hy : y = x + (r+r) • ray t := by
    rw [ht, show r+r = dist x y from add_halves _, dist_comm, dist_eq_norm,
      NormedSpace.norm_smul_normalize, add_sub_cancel]
  refine ⟨x + r • ray t, t, fun s hs => ?_⟩
  have hinner : 1/2 ≤ ⟪ray s, ray t⟫ := by
    have hst : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hone : ⟪ray 1, ray 0⟫ = 1/2 := by
      rw [inner_ray, sub_zero, one_mul, Real.cos_pi_div_three]
    rw [← hone, ← not_lt, inner_ray_lt_iff (hst.trans (by norm_num)) (by norm_num)]
    simpa using hst
  let w := x + r • ray t + ray s
  have hey : w - y = ray s - r • ray t := by
    rw [hy, add_smul]
    dsimp only [w]
    abel
  have hex : w - x = ray s + r • ray t := by dsimp only [w]; abel
  change dist w y < 1 ∧ 1 < dist w x
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one, ← sq_lt_sq₀ zero_le_one dist_nonneg,
    dist_eq_norm, dist_eq_norm, hey, hex, norm_sub_sq_real, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.le, norm_ray, norm_ray]
  constructor <;> nlinarith only [hr, hr', mul_le_mul_of_nonneg_left hinner hr.le]

private lemma four_dust (hp : 4 ≤ p.card) : Dust (H.locus p) := by
  intro K hK _ hc x hx y hy
  by_contra hne
  have hsub : ∀ a ∈ p, K ⊆ H a := fun _ ha _ hz => H.mem_M.mp (hK hz ha)
  obtain ⟨z, t, ht⟩ := pack_arc hne (by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
    exact H.dist_le_one hc (hsub a ha) hx hy)
  have hsmall : H.used ((fun s => z + ray s) '' Icc (t-1) (t+1)) ⊆ pᶜ := by
    apply H.used_subset
    rintro _ ⟨s, hs, rfl⟩ a ha
    exact Finset.mem_compl.mpr fun hap =>
      H.straddle hc (hsub a hap) ⟨y, hy, (ht s hs).1⟩ ⟨x, hx, (ht s hs).2⟩ (H.mem_M.mp ha)
  have hsize := (H.three_on_arc z t).trans (Finset.card_le_card hsmall)
  rw [Finset.card_compl, show Fintype.card Color = 6 from Fintype.card_fin 6] at hsize
  omega

lemma fourfold_dust : Dust {x | 4 ≤ (H.M x).card} := by
  have h : Dust (univ ∩ ⋃ p : {p : Palette // 4 ≤ p.card}, H.locus p) :=
    dust_inter_iUnion (fun p => (H.four_dust p.2).mono inter_subset_right) (fun _ => H.isClosed_locus _)
  exact h.mono fun x hx => ⟨trivial, mem_iUnion.mpr ⟨⟨H.M x, hx⟩, Finset.Subset.refl _⟩⟩

variable {H}

lemma Blocker.card_le (h : H.Blocker x p) : p.card ≤ 3 := by
  by_contra! hc
  obtain ⟨t, ht⟩ := h.letter
  have he : ∀ᶠ s in 𝓝 t, x + ray s ∈ H.locus p :=
    ht.eventually.mono fun _ h => le_of_eq h.eq.symm
  obtain ⟨_, hco, hpc, hnt, hK, -⟩ := unit_arc_continuum he
  exact (not_subsingleton_iff.mpr hnt) (H.four_dust hc hK hco hpc)

lemma Letter.singleton_or_blocker (h : H.Letter x p) :
    (∃ a, a ∉ H.M x ∧ p = {a}) ∨ H.Blocker x p := by
  by_cases hc : 2 ≤ p.card
  · exact .inr ⟨h, hc⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp
    (show p.card = 1 by have := Finset.card_pos.mpr h.nonempty; omega)
  exact .inl ⟨a, fun ha => h.not_live (H.live_singleton ha), rfl⟩

variable (H)

lemma exists_blocker (hm : 5 ≤ (H.M x).card) : ∃ p, H.Blocker x p := by
  obtain ⟨t, ht⟩ := (H.frequently_regular x 0).exists
  have hs : ∀ᶠ s in 𝓝 (t + 1), H.Regular x (s - 1) := by
    have hsub : Tendsto (fun s => s - 1) (𝓝 (t + 1)) (𝓝 t) := by
      simpa only [add_sub_cancel_right, id_eq] using
        ((tendsto_id (x := 𝓝 (t + 1))).sub_const 1)
    exact hsub.eventually ht.eventually
  obtain ⟨s, hs, hs'⟩ := ((H.frequently_regular x (t + 1)).and_eventually hs).exists
  by_contra! hn
  obtain ⟨a, ha, he⟩ := hs'.letter.singleton_or_blocker.resolve_right (hn _)
  obtain ⟨b, hb, he'⟩ := hs.letter.singleton_or_blocker.resolve_right (hn _)
  have hd := hs'.reading.disjoint_ray (s := s) (by simpa using dist_ray_add_one (s - 1))
  rw [he, he'] at hd
  have hne : a ≠ b := by simpa using hd
  have hsize := Finset.card_le_card (show ({a,b} : Palette) ⊆ (H.M x)ᶜ from
    Finset.insert_subset (Finset.mem_compl.mpr ha)
      (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hb)))
  rw [Finset.card_pair hne, Finset.card_compl,
    show Fintype.card Color = 6 from Fintype.card_fin 6] at hsize
  omega

end OAI.Geometry.PlaneColoring.Cover
