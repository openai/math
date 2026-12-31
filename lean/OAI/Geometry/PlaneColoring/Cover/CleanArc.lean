module

public import OAI.Geometry.PlaneColoring.Cover.StrokeRule
public import OAI.Geometry.PlaneColoring.Cover.PalettePairSeparation

/-!
# No Burst and the Clean Arc Rule

A multiply covered open arc on radius two would propagate outwards by
hardness and radiality on regular arcs. Recurrence brings expanding arcs
back as lines, contradicting density of singleton palettes. In particular,
on a regular arc of the unit circle of multiplicity at least two, all colors
must be present at the center.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

lemma isOpen_no_burst (x : ℂ) : IsOpen
    {t | Disjoint (H.M (x + ray t)) (H.M (x + (2 : ℝ) • ray t))} := by
  have c₁ : Continuous (fun t => x + ray t) := by fun_prop
  have c₂ : Continuous (fun t => x + (2 : ℝ) • ray t) := by fun_prop
  rw [isOpen_iff_mem_nhds]
  intro t ht
  filter_upwards [c₁.continuousAt.eventually (H.eventually_M_subset (x + ray t)),
    c₂.continuousAt.eventually (H.eventually_M_subset (x + (2 : ℝ) • ray t))] with s h₁ h₂
  exact Disjoint.mono h₁ h₂ ht

private lemma radial_dist (x : ℂ) (r s t : ℝ) (h : s - r = 1) :
    dist (x + r • ray t) (x + s • ray t) = 1 := by
  rw [dist_add_left, dist_comm, dist_eq_norm, ← sub_smul, h, one_smul, norm_ray]

private lemma frequently_regular_both {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : ∃ᶠ s in 𝓝 t, (∀ᶠ u in 𝓝 s, H.M (f u) = H.M (f s)) ∧
      (∀ᶠ u in 𝓝 s, H.M (g u) = H.M (g s)) := by
  intro hn
  obtain ⟨s, hs, hn'⟩ := ((mem_closure_iff_frequently.mp (H.dense_M_locallyConstant hf t)).and_eventually
    (eventually_eventually_nhds.mpr hn)).exists
  obtain ⟨u, hu, hf', hn''⟩ := ((mem_closure_iff_frequently.mp (H.dense_M_locallyConstant hg s)).and_eventually
    ((eventually_eventually_nhds.mpr hs).and hn')).exists
  exact hn'' ⟨by rw [hf'.self_of_nhds]; exact hf', hu⟩

variable [H.Good]

/-- Multiplicity on an arc propagates outward. At simultaneous regular
angles for the inner and current circles (radii n-1 and n), the inner palette
is live, so some current color is not in it. This color must have a radial
contact; that can only be outward. -/
private lemma outward {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ᶠ s in 𝓝 t, 2 ≤ (H.M (x + (n : ℝ) • ray s)).card) :
    2 ≤ (H.M (x + ((n : ℝ) + 1) • ray t)).card := by
  let r : ℝ := n
  have hr : 2 ≤ r := by unfold r; exact_mod_cast hn
  have cont (u : ℝ) : Continuous (fun s => x + u • ray s) := by fun_prop
  obtain ⟨s, ⟨hinner, hcur⟩, hcard, hsub⟩ :=
    ((H.frequently_regular_both (cont (r-1)) (cont r) t).and_eventually
      (h.and ((cont (r+1)).continuousAt.eventually (H.eventually_M_subset _)))).exists
  apply le_trans _ (Finset.card_le_card hsub)
  let y := x + (r-1) • ray s
  let z := x + r • ray s
  have he : ∀ᶠ u in 𝓝 s, x + (r-1) • ray u ∈ H.locus (H.M y) :=
    hinner.mono fun _ hu => le_of_eq hu.symm
  obtain ⟨K, -, hc, hnt, hK, hk⟩ := arc_continuum (by linarith : r - 1 ≠ 0) he
  have hl : H.Live y (H.M y) := H.live_on_common_set hc hnt hK hk.self_of_nhds
  have hyz : dist y z = 1 := radial_dist _ _ _ _ (by ring)
  obtain ⟨a, ha, hninner⟩ := Finset.not_subset.mp (hl.2 z hyz)
  have hh : H.Hard z := H.hard_of_arc_constant (n := n) (by omega) hcard hcur
  obtain ⟨w, hd, hw⟩ := hh a ha
  have harc : ∀ᶠ u in 𝓝 s, a ∈ H.M (x + r • ray u) :=
    hcur.mono fun _ hu => hu.symm ▸ ha
  rcases H.arc_radial_general (by linarith : r ≠ 0) harc hw hd with rfl | rfl
  · exact (hninner hw).elim
  · exact H.two_le_of_contact (by rw [dist_comm]; exact hd) hw ha

open scoped Real

private lemma expanding_arc_limit (t d : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
      Tendsto (fun i => r i • (ray (u i) - ray t)) atTop (𝓝 (d • ray (t + 3/2))) := by
  let c := d / (π/3)
  have hc : c * (π/3) = d := div_mul_cancel₀ _ (by positivity)
  let f (z : ℝ) := t + z * c
  have hf : HasDerivAt f c 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const c).const_add t
  have hz : f 0 = t := by simp [f]
  have hder := (hasDerivAt_ray _).scomp 0 hf
  rw [hz, smul_smul, hc] at hder
  have hi : Tendsto (fun i => (r i)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp hr
  have hi' : Tendsto (fun i => (r i)⁻¹) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi,
      (hr.eventually (eventually_gt_atTop 0)).mono fun _ h => inv_ne_zero h.ne'⟩
  refine ⟨_, hz ▸ hf.continuousAt.tendsto.comp hi, ?_⟩
  simpa only [Function.comp_def, zero_add, hz, inv_inv] using hder.tendsto_slope_zero.comp hi'

private lemma return_lines {I : Set ℝ} (oI : IsOpen I)
    (h : ∀ n : ℕ, 2 ≤ n → ∀ t ∈ I, 2 ≤ (H.M (x + (n : ℝ) • ray t)).card)
    (ht : t ∈ I) (d : ℝ) : 2 ≤ (H.M (x + d • ray (t + 3/2))).card := by
  have hc : Continuous (fun t => x + d • ray (t + 3/2)) := by fun_prop
  obtain ⟨s, ⟨n, hn, hr⟩, hs, hsub⟩ :=
    ((mem_closure_iff_frequently.mp (Good.recurrence H t)).and_eventually
      ((oI.eventually_mem ht).and (hc.continuousAt.eventually (H.eventually_M_subset _)))).exists
  apply le_trans _ (Finset.card_le_card hsub)
  have hn' : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨u, hu, hu'⟩ := expanding_arc_limit s d hn'
  obtain ⟨i, hMi, hni, hui⟩ :=
    (((hr.prodMk_nhds (hu'.const_add x)).eventually (H.eventually_M_subset_pair _)).and
      ((hn.eventually (eventually_ge_atTop 2)).and (hu.eventually (oI.eventually_mem hs)))).exists
  apply le_trans _ (Finset.card_le_card hMi)
  simpa only [M_shift, smul_sub, add_assoc, sub_add_cancel] using h (n i) hni _ hui

lemma no_burst (x : ℂ) : Dense
    {t | Disjoint (H.M (x + ray t)) (H.M (x + (2 : ℝ) • ray t))} := by
  rw [dense_iff_inter_open]
  rintro I oI ⟨t, ht⟩
  by_contra hm
  have h : ∀ n : ℕ, 2 ≤ n → ∀ t ∈ I, 2 ≤ (H.M (x + (n : ℝ) • ray t)).card := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro s hs
      rw [Nat.cast_ofNat]
      have hn : ¬ Disjoint (H.M (x + ray s)) (H.M (x + (2:ℝ) • ray s)) :=
        fun he => hm ⟨s, hs, he⟩
      obtain ⟨_, ha, ha'⟩ := Finset.not_disjoint_iff.mp hn
      refine H.two_le_of_contact ?_ ha' ha
      rw [dist_comm]
      simpa only [one_smul] using radial_dist x 1 2 s (by norm_num)
    | succ n hn ih =>
      intro s hs
      rw [Nat.cast_succ]
      exact H.outward hn ((oI.eventually_mem hs).mono ih)
  -- These lines cover an open sector, contradicting the density of interiors.
  obtain ⟨e, he, hI⟩ := Metric.mem_nhds_iff.mp (oI.mem_nhds ht)
  rw [Real.ball_eq_Ioo] at hI
  have hsec : (sector x (t + 3/2) e).Nonempty :=
    ⟨_, e/2, ⟨by linarith, by linarith⟩, t + 3/2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨d, -, s, ⟨lo, hi⟩, rfl⟩, a, ha⟩ :=
    H.dense_interior.inter_open_nonempty _ (isOpen_sector _ _ _) hsec
  have hs : s - 3/2 ∈ I := hI ⟨by linarith, by linarith⟩
  have hc := H.return_lines oI h hs d
  rw [sub_add_cancel, H.M_eq_singleton.mpr ha, Finset.card_singleton] at hc
  omega

/-! ## Clean Arc Rule -/

variable {H}

lemma Blocker.subset (h : H.Blocker x p) : p ⊆ H.M x := by
  obtain ⟨t, ht⟩ := h.letter
  obtain ⟨s, (hs : Disjoint _ _), hs'⟩ :=
    ((mem_closure_iff_frequently.mp (H.no_burst x t)).and_eventually ht.eventually).exists
  intro a ha
  have harc : ∀ᶠ u in 𝓝 s, a ∈ H.M (x + ray u) :=
    hs'.eventually.mono fun _ hu => hu.eq.symm ▸ ha
  obtain ⟨y, hd, hy⟩ := hs'.hard h.card_ge a harc.self_of_nhds
  rcases H.arc_radial harc hy hd with rfl | rfl
  · exact hy
  · exact (Finset.disjoint_left.mp hs harc.self_of_nhds hy).elim

lemma Blocker.hard (h : H.Blocker x p) : H.Hard x :=
  H.hard_of_not_live (fun hl => h.not_live (hl.mono h.subset))

open scoped RealInnerProductSpace

lemma Blocker.two_more (h : H.Blocker x p) : p.card + 2 ≤ (H.M x).card := by
  obtain ⟨t, ht⟩ := h.letter
  have he (s : ℝ) (hp : ⟪ray s, ray t⟫ = 0) : ∀ᶠ y in beam x s, H.M y ⊆ H.M x \ p := by
    filter_upwards [ht.beam hp, (H.eventually_M_subset x).filter_mono (beam_le_nhds x s)]
      with y hd hsub a ha
    exact Finset.mem_sdiff.mpr ⟨hsub ha, Finset.disjoint_right.mp hd ha⟩
  have hc := h.hard.beams _ (he _ (inner_ray_quarter t))
    (he _ (by rw [ray_add_three, inner_neg_left, inner_ray_quarter, neg_zero]))
  rw [Finset.card_sdiff_of_subset h.subset] at hc
  omega

variable (H)

lemma live_card_le_three (hm : (H.M x).card ≤ 3) : H.Live x (H.M x) := by
  rw [H.live_iff Finset.Subset.rfl]
  intro q h _
  have := h.two_more
  have := h.card_ge
  omega

end OAI.Geometry.PlaneColoring.Cover
