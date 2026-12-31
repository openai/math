module

public import OAI.Geometry.PlaneColoring.Cover.StraddleRule
public import OAI.Geometry.PlaneColoring.BeamFilter
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exclusion by beams and pair separation

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

open scoped RealInnerProductSpace Real

private lemma crossing {z : ℂ} (hz : z ≠ 0) (hp : ⟪z, ray t⟫ = 0) :
    (∃ᶠ u in 𝓝 t, ⟪z, ray u⟫ < 0) ∧ (∃ᶠ u in 𝓝 t, 0 < ⟪z, ray u⟫) := by
  have hder := (hasDerivAt_const t z).inner ℝ (hasDerivAt_ray t)
  rw [inner_zero_left, add_zero, real_inner_smul_right] at hder
  have hn : ⟪z, ray (t + 3 / 2)⟫ ≠ 0 := by
    intro h
    have he := frame t z
    rw [hp, h, zero_smul, zero_smul, add_zero] at he
    exact hz he.symm
  exact frequently_straddles hder (mul_ne_zero (by positivity) hn) hp

lemma frequent_oblique (s t : ℝ) : ∃ᶠ u in 𝓝 t, ⟪ray s, ray u⟫ ≠ 0 := by
  by_cases hp : ⟪ray s, ray t⟫ = 0
  · exact (crossing (ray_ne_zero _) hp).1.mono fun _ => ne_of_lt
  · exact fun h => h.self_of_nhds hp

/-- Strict sign of projection persists as a strict distance comparison on a beam. -/
private lemma beam_signs (x : ℂ) (s t : ℝ) :
    (0 < ⟪ray s, ray t⟫ → ∀ᶠ y in beam x s, dist y (x + ray t) < 1) ∧
    (⟪ray s, ray t⟫ < 0 → ∀ᶠ y in beam x s, 1 < dist y (x + ray t)) := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 s
  have hr : ∀ᶠ p in l, 0 < p.1 := tendsto_fst self_mem_nhdsWithin
  let f (p : ℝ × ℝ) := 2 * ⟪ray p.2, ray t⟫ - p.1
  have hf : Tendsto f l (𝓝 (2 * ⟪ray s, ray t⟫ - 0)) :=
    (tendsto_const_nhds.mul ((continuous_ray.continuousAt.tendsto.comp tendsto_snd).inner
      tendsto_const_nhds)).sub (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have hd (p : ℝ × ℝ) (hp : 0 < p.1) :
      dist (x + p.1 • ray p.2) (x + ray t) ^ 2 = 1 ^ 2 - p.1 * f p := by
    rw [dist_add_left, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_of_nonneg hp.le, norm_ray, norm_ray]
    unfold f; ring
  simp only [beam, eventually_map]
  constructor
  · intro h
    filter_upwards [hr, hf.eventually_const_lt (u := 0) (by linarith)] with p hp hfp
    rw [← sq_lt_sq₀ dist_nonneg zero_le_one, hd p hp]
    exact sub_lt_self _ (mul_pos hp hfp)
  · intro h
    filter_upwards [hr, hf.eventually_lt_const (u := 0) (by linarith)] with p hp hfp
    rw [← sq_lt_sq₀ zero_le_one dist_nonneg, hd p hp]
    linarith only [mul_neg_of_pos_of_neg hp hfp]

lemma Reading.beam {H : Cover} (h : H.Reading x t p) (hp : ⟪ray s, ray t⟫ = 0) :
    ∀ᶠ y in OAI.Geometry.PlaneColoring.beam x s, Disjoint p (H.M y) := by
  have he : ∀ᶠ u in 𝓝 t, x + ray u ∈ H.locus p :=
    h.eventually.mono fun _ hu => le_of_eq hu.eq.symm
  obtain ⟨K, -, hc, -, hK, he'⟩ := unit_arc_continuum he
  obtain ⟨hf, hg⟩ := crossing (ray_ne_zero _) hp
  obtain ⟨u, hu, huK⟩ := (hf.and_eventually he').exists
  obtain ⟨v, hv, hvK⟩ := (hg.and_eventually he').exists
  filter_upwards [(beam_signs x s u).2 hu, (beam_signs x s v).1 hv] with y hyu hyv
  rw [Finset.disjoint_left]
  intro a ha hy
  exact H.straddle hc (fun _ hz => H.mem_M.mp (hK hz ha)) ⟨_, hvK, hyv⟩ ⟨_, huK, hyu⟩
    (H.mem_M.mp hy)

private lemma beam_stable (h : ∀ᶠ y in beam x t, y ∈ K) :
    ∀ᶠ u in 𝓝 t, ∀ᶠ y in beam x u, y ∈ K := by
  simp only [beam_eq_comap, eventually_comap] at h ⊢
  exact (continuous_const.prodMk continuous_ray).continuousAt.eventually
    (eventually_eventually_nhds.mpr h)

private lemma into_component (h : ∀ᶠ y in beam x t, y ∈ H a) :
    ∀ᶠ y in beam x t, y ∈ connectedComponentIn (H a) x := by
  obtain ⟨d, hd, hdK⟩ := (beam_basis x t).mem_iff.mp h
  have hs := (isPreconnected_sector x t d).closure.subset_connectedComponentIn
    (vertex_mem_closure_sector x t hd) (closure_minimal hdK (H.closed a))
  filter_upwards [sector_mem_beam x t hd] with y hy
  exact hs (subset_closure hy)

/-- Opposite monochromatic beams would both enter the same component.
Nudge the directions so that projection onto a given contact direction takes
both signs; then distances to the contact straddle. -/
private lemma no_opposite (ha : x + ray s ∈ H a)
    (h₁ : ∀ᶠ y in beam x t, y ∈ H a)
    (h₂ : ∀ᶠ y in beam x (t + 3), y ∈ H a) : False := by
  let K := connectedComponentIn (H a) x
  have e₁ : ∀ᶠ u in 𝓝 t, ∀ᶠ y in beam x u, y ∈ K := beam_stable (H.into_component h₁)
  have e₂ : ∀ᶠ u in 𝓝 t, ∀ᶠ y in beam x (u + 3), y ∈ K :=
    (tendsto_id.add_const 3).eventually (beam_stable (H.into_component h₂))
  obtain ⟨u, hn, k₁, k₂⟩ := ((frequent_oblique s t).and_eventually (e₁.and e₂)).exists
  have aux {u v : ℝ} (p₁ : ∀ᶠ y in beam x u, y ∈ K) (p₂ : ∀ᶠ y in beam x v, y ∈ K)
      (pos : 0 < ⟪ray u, ray s⟫) (neg : ⟪ray v, ray s⟫ < 0) : False := by
    obtain ⟨_, hy, hy'⟩ := (p₁.and ((beam_signs x u s).1 pos)).exists
    obtain ⟨_, hz, hz'⟩ := (p₂.and ((beam_signs x v s).2 neg)).exists
    rw [dist_comm] at hy' hz'
    exact H.straddle isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨_, hy, hy'⟩ ⟨_, hz, hz'⟩ ha
  rw [real_inner_comm] at hn
  rcases lt_or_gt_of_ne hn with neg | pos
  · exact aux k₂ k₁ (by rwa [ray_add_three, inner_neg_left, neg_pos]) neg
  · exact aux k₁ k₂ pos (by rwa [ray_add_three, inner_neg_left, neg_neg_iff_pos])

lemma Hard.beams {H : Cover} (h : H.Hard x) (t : ℝ)
    (h₁ : ∀ᶠ y in beam x t, H.M y ⊆ p)
    (h₂ : ∀ᶠ y in beam x (t + 3), H.M y ⊆ p) : 2 ≤ p.card := by
  by_contra! hc
  obtain ⟨z, hp, hx⟩ := (h₁.and ((H.eventually_M_subset x).filter_mono (beam_le_nhds x t))).exists
  obtain ⟨a, ha⟩ := H.M_nonempty z
  obtain rfl : p = {a} := Eq.symm <|
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hp ha))
      (by rw [Finset.card_singleton]; omega)
  obtain ⟨y, hd, hy⟩ := h a (hx ha)
  obtain ⟨s, rfl⟩ := exists_add_ray_eq hd
  have aux : ∀ y, H.M y ⊆ {a} → y ∈ H a := by
    intro y hy
    obtain ⟨b, hb⟩ := H.M_nonempty y
    obtain rfl := Finset.mem_singleton.mp (hy hb)
    exact H.mem_M.mp hb
  exact H.no_opposite (H.mem_M.mp hy) (h₁.mono aux) (h₂.mono aux)

lemma Hard.beams_freq {H : Cover} (h : H.Hard x) (t : ℝ) :
    ∃ a ∈ H.M x, ∃ b ∈ H.M x, a ≠ b ∧
      ∀ c ∈ ({a,b} : Palette), (∃ᶠ y in beam x t, c ∈ H.M y) ∨
        (∃ᶠ y in beam x (t + 3), c ∈ H.M y) := by
  classical
  let F (s : ℝ) (a : Color) := ∃ᶠ y in beam x s, a ∈ H.M y
  let q := (H.M x).filter fun a => F t a ∨ F (t + 3) a
  have he (s : ℝ) (hs : s = t ∨ s = t + 3) : ∀ᶠ y in beam x s, H.M y ⊆ q := by
    have hf : ∀ᶠ y in beam x s, ∀ a ∈ H.M y, F s a := by
      rw [eventually_all]
      intro a
      by_cases h : F s a
      · exact Eventually.of_forall fun _ _ => h
      · exact (not_frequently.mp h).mono fun _ hn ha => (hn ha).elim
    filter_upwards [hf, (H.eventually_M_subset x).filter_mono (beam_le_nhds x s)] with y hy hx a ha
    refine Finset.mem_filter.mpr ⟨hx ha, ?_⟩
    rcases hs with rfl | rfl
    · exact .inl (hy a ha)
    · exact .inr (hy a ha)
  obtain ⟨a, ha, b, hb, hn⟩ :=
    Finset.one_lt_card.mp (h.beams t (he _ (.inl rfl)) (he _ (.inr rfl)))
  have hsub : ({a,b} : Palette) ⊆ q :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hn,
    fun _ hc => (Finset.mem_filter.mp (hsub hc)).2⟩

/-! ## Pair Separation

For y colored a in a small neighborhood, b covers a whole arc y + ray s
for s in a common angle interval: these points can have colors only a,b
and cannot have palette {a}. For nearby z colored b the arc's distances
from z therefore don't straddle. Expanding this condition excludes an open
range of tangential directions for the line from y to z.
-/

private lemma common_arcs (h : H.M (x + ray t) ⊆ {a,b}) :
    ∃ A ∈ 𝓝 x, ∃ S ∈ 𝓝 t, IsPreconnected S ∧ ∀ y ∈ A ∩ H a, ∀ s ∈ S, y + ray s ∈ H b := by
  have he : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,t), H.M (p.1 + ray p.2) ⊆ H.M (x + ray t) :=
    (continuous_fst.add (continuous_ray.comp continuous_snd)).continuousAt.eventually
      (H.eventually_M_subset _)
  rw [nhds_prod_eq] at he
  obtain ⟨A, hA, T, hT, hsub⟩ := mem_prod_iff.mp he
  obtain ⟨d, hd, hdT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨A, hA, _, Metric.ball_mem_nhds t hd, ?_, fun y hy s hs => ?_⟩
  · rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo
  rw [← H.mem_M]
  have hpair : H.M (y + ray s) ⊆ {a,b} := (hsub (a := (y,s)) ⟨hy.1, hdT hs⟩).trans h
  by_contra hn
  apply (H.live_singleton (H.mem_M.mpr hy.2)).2 _ (dist_add_ray y s)
  intro c hc
  rcases Finset.mem_insert.mp (hpair hc) with rfl | hb
  · exact Finset.mem_singleton_self _
  · obtain rfl := Finset.mem_singleton.mp hb
    exact (hn hc).elim

private def testDir (d w : ℂ) (s : ℝ) : ℝ :=
  ⟪w, d⟫ - 2 * ⟪w, ray s⟫

private lemma test_negative_positive (x w : ℂ) {u v : ℝ}
    (hu : 0 < ⟪w, ray u⟫) (hv : ⟪w, ray v⟫ < 0) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, ∀ w' ∈ V,
      testDir (z-y) w' u < 0 ∧ 0 < testDir (z-y) w' v := by
  have hcont (s : ℝ) : Continuous (fun p : (ℂ × ℂ) × ℂ => testDir (p.1.2 - p.1.1) p.2 s) := by
    unfold testDir
    fun_prop
  have hneg := (hcont u).continuousAt (x := ((x,x),w)) |>.tendsto.eventually_lt_const
    (u := 0) (by simp only [sub_self, testDir, inner_zero_right]; linarith)
  have hpos := (hcont v).continuousAt (x := ((x,x),w)) |>.tendsto.eventually_const_lt
    (u := 0) (by simp only [sub_self, testDir, inner_zero_right]; linarith)
  have he := hneg.and hpos
  rw [nhds_prod_eq, nhds_prod_eq] at he
  obtain ⟨W, hW, V, hV, hsub⟩ := mem_prod_iff.mp he
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := mem_prod_iff.mp hW
  exact ⟨_, inter_mem hY hZ, V, hV, fun y hy z hz w' hw =>
    @hsub ((y,z),w') ⟨hYZ ⟨hy.1, hz.2⟩, hw⟩⟩

lemma pair_separation (h : H.M (x + ray t) ⊆ {a,b}) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (ray (t + 3 / 2)),
      ∀ y ∈ U ∩ H a, ∀ z ∈ U ∩ H b, ∀ v ∈ V, ∀ r : ℝ, z = y + r • v → y = z := by
  obtain ⟨A, hA, S, hS, hc, harc⟩ := H.common_arcs h
  obtain ⟨hf, hg⟩ := crossing (ray_ne_zero _) (inner_ray_quarter t)
  obtain ⟨u, hu, huS⟩ := (hg.and_eventually (eventually_mem_set.mpr hS)).exists
  obtain ⟨v, hv, hvS⟩ := (hf.and_eventually (eventually_mem_set.mpr hS)).exists
  obtain ⟨U, hU, V, hV, he⟩ := test_negative_positive x _ hu hv
  refine ⟨_, inter_mem hA hU, V, hV, ?_⟩
  rintro y ⟨⟨hyA, hyU⟩, hy⟩ z ⟨⟨-, hzU⟩, hz⟩ w hw r hr
  obtain ⟨hneg, hpos⟩ := he y hyU z hzU w hw
  have hd (s : ℝ) :
      dist z (y + ray s) ^ 2 = 1 ^ 2 + r * testDir (z-y) w s := by
    have hzy : r • w = z - y := by rw [hr, add_sub_cancel_left]
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, norm_ray, testDir, mul_sub,
      mul_left_comm r 2, ← real_inner_smul_left w, ← real_inner_smul_left w, hzy,
      real_inner_self_eq_norm_sq]
    ring
  have aux {i j : ℝ} (hi : i ∈ S) (hj : j ∈ S)
      (hn : r * testDir (z-y) w i < 0) (hp : 0 < r * testDir (z-y) w j) : False := by
    have hk := hc.image (fun s => y + ray s) (by fun_prop)
    refine H.straddle hk (image_subset_iff.mpr (harc y ⟨hyA, hy⟩)) ⟨_, mem_image_of_mem _ hi, ?_⟩
      ⟨_, mem_image_of_mem _ hj, ?_⟩ hz
    · rw [← sq_lt_sq₀ dist_nonneg zero_le_one, hd]
      linarith only [hn]
    · rw [← sq_lt_sq₀ zero_le_one dist_nonneg, hd]
      linarith only [hp]
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · exact (aux hvS huS (mul_neg_of_neg_of_pos hn hpos) (mul_pos_of_neg_of_neg hn hneg)).elim
  · rw [hr, zero_smul, add_zero]
  · exact (aux huS hvS (mul_neg_of_pos_of_neg hp hneg) (mul_pos hp hpos)).elim

end OAI.Geometry.PlaneColoring.Cover
