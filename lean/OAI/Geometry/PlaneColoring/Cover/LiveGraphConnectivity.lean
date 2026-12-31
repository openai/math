module

public import OAI.Geometry.PlaneColoring.Cover.InterfaceSeparations
public import OAI.Geometry.PlaneColoring.Cover.PalettePairSeparation
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Module

/-!
# The Live Graph Lemma

We implement the double projection in the proof by selecting specific
projected points and computing secant directions on two scales. Suppose a
deletion separates parts p, q, with p the smaller, consisting of a, a'
(possibly equal). Use coordinates (horizontal, vertical) about x so the
q-arc is centered at (0,1), the p-arc centered at (0,-1). We have

* z in color b of q at displacement about (0,δ), with signed δ approaching 0;
* w on the q-arc at abscissa dδ, in color b' of q;
* y on the p-arc at abscissa dδ + eδ².

Choose b first, then d nonzero so (-d,1) is a forbidden a,b direction;
then b', then e so (-e,d²) is a forbidden a',b' direction.
All choices can be fixed while still taking δ arbitrarily small. But z-y
and w-y have precisely these leading coefficients at orders δ and δ²,
respectively, excluding both a and a' from y, impossible.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

open scoped RealInnerProductSpace

variable {H : Cover} {x : ℂ} {a a' b b' c : Color} {p q : Palette} {d e t : ℝ}

private def Forbidden (H : Cover) (x : ℂ) (a b : Color) (v : ℂ) : Prop :=
  ∀ {I : Type} {l : Filter I} {y z u : I → ℂ},
    Tendsto y l (𝓝 x) → Tendsto z l (𝓝 x) → Tendsto u l (𝓝 v) →
    ∀ᶠ i in l, ∀ r : ℝ, r ≠ 0 → z i - y i = r • u i → b ∈ H.M (z i) → a ∉ H.M (y i)

/-- Every blocker pair has a forbidden direction with vertical component k
(adapting to any chosen vertical axis), and nonzero horizontal component. -/
private lemma forbidden (hb : H.Blocker x {a,b}) (t : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∃ e : ℝ, e ≠ 0 ∧ Forbidden H x a b (k • ray t - e • ray (t + 3/2)) := by
  obtain ⟨s, hs⟩ := hb.letter
  obtain ⟨U, hU, V, hV, hsep⟩ := H.pair_separation (le_of_eq hs.eq)
  change V ∈ 𝓝 (ray (s + 3/2)) at hV
  -- Choose an oblique unit direction inside V.
  have hV' : ∀ᶠ u in 𝓝 (s + 3/2), ray u ∈ interior V :=
    continuous_ray.continuousAt.eventually (isOpen_interior.eventually_mem
      (mem_interior_iff_mem_nhds.mpr hV))
  obtain ⟨u, htu, hu⟩ := ((frequent_oblique t (s + 3/2)).and_eventually hV').exists
  have htu' : ∀ᶠ u' in 𝓝 u, ⟪ray t, ray u'⟫ ≠ 0 :=
    (continuous_const.inner continuous_ray).continuousAt.eventually (eventually_ne_nhds htu)
  obtain ⟨w, hh, hv, hw⟩ := ((frequent_oblique (t + 3/2) u).and_eventually (htu'.and
    (continuous_ray.continuousAt.eventually (isOpen_interior.eventually_mem hu)))).exists
  -- Rescale the direction in the ray frame.
  rw [real_inner_comm] at hh hv
  let m := k / ⟪ray w, ray t⟫
  have hm : m ≠ 0 := div_ne_zero hk hv
  refine ⟨-(m * ⟪ray w, ray (t + 3/2)⟫), neg_ne_zero.mpr (mul_ne_zero hm hh), ?_⟩
  rw [neg_smul, sub_neg_eq_add]
  have hc : m * ⟪ray w, ray t⟫ = k := div_mul_cancel₀ k hv
  rw [← hc, mul_smul, mul_smul, ← smul_add, frame]
  intro I l y z u hy hz hu
  have ht : Tendsto (fun i => m⁻¹ • u i) l (𝓝 (ray w)) := by
    simpa only [inv_smul_smul₀ hm] using (tendsto_const_nhds (x := m⁻¹)).smul hu
  filter_upwards [hy hU, hz hU, ht (mem_interior_iff_mem_nhds.mp hw),
    hu.eventually (eventually_ne_nhds (smul_ne_zero hm (ray_ne_zero _)))]
    with i hyi hzi hvi hne r hr he hzib hyia
  have he' : z i = y i + (r*m) • (m⁻¹ • u i) := by
    rw [mul_smul, smul_inv_smul₀ hm, ← he, add_sub_cancel]
  have eq := hsep (y i) ⟨hyi, H.mem_M.mp hyia⟩ (z i) ⟨hzi, H.mem_M.mp hzib⟩ _ hvi _ he'
  rw [eq, sub_self] at he
  exact smul_ne_zero hr hne he.symm

/-! ### Secant calculation

Work with arbitrary orthonormal vectors v (vertical) and h (horizontal).
Write an arc point centered at x+v at abscissa δs using height δ² * coeff δ s;
the coefficient tends to d²/2 when δ → 0 and s → d. -/

private def coeff (δ s : ℝ) : ℝ :=
  s^2 / (1 + Real.sqrt (1 - (δ*s)^2))

private def pt (x v h : ℂ) (δ s : ℝ) : ℂ :=
  x + (δ*s) • h + (δ^2 * coeff δ s) • v

section
variable {I : Type} {l : Filter I} {v h : ℂ} {δ s : I → ℝ}

private lemma coeff_limit (hδ : Tendsto δ l (𝓝 0)) (hs : Tendsto s l (𝓝 d)) :
    Tendsto (fun i => coeff (δ i) (s i)) l (𝓝 (d^2 / 2)) := by
  have h := (hs.pow 2).div ((tendsto_const_nhds (x := 1)).add
    (((tendsto_const_nhds (x := 1)).sub ((hδ.mul hs).pow 2)).sqrt)) (by positivity)
  simpa [coeff, one_add_one_eq_two] using! h

private lemma pt_limit (x v h : ℂ) (hδ : Tendsto δ l (𝓝 0)) (hs : Tendsto s l (𝓝 d)) :
    Tendsto (fun i => pt x v h (δ i) (s i)) l (𝓝 x) := by
  have h := ((tendsto_const_nhds (x := x)).add
    ((hδ.mul hs).smul (tendsto_const_nhds (x := h)))).add
    (((hδ.pow 2).mul (coeff_limit hδ hs)).smul (tendsto_const_nhds (x := v)))
  simpa only [pt, zero_mul, zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0)] using h

private lemma pt_in_branch (ha : H.ArcData x c p (x + v))
    (hv : ‖v‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪h, v⟫ = 0)
    (hδ : Tendsto δ l (𝓝 0)) (hs : Tendsto s l (𝓝 d)) :
    ∀ᶠ i in l, pt x v h (δ i) (s i) ∈ H.branchRegion p := by
  have he : ∀ᶠ i in l, (δ i * s i)^2 < 1 :=
    ((hδ.mul hs).pow 2).eventually_lt_const (by simp)
  filter_upwards [(pt_limit x v h hδ hs).eventually ha.covered, he] with i hi hlt
  apply hi
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  let z := Real.sqrt (1 - (δ i * s i)^2)
  have hz : z^2 = 1 - (δ i * s i)^2 := Real.sq_sqrt (by linarith)
  have hc : (δ i)^2 * coeff (δ i) (s i) = 1 - z := by
    change _ * ((s i)^2 / (1 + z)) = _
    rw [← mul_div_assoc, div_eq_iff (by unfold z; positivity)]
    linear_combination hz
  have hdiff : pt x v h (δ i) (s i) - (x + v) = (δ i * s i) • h - z • v := by
    rw [pt, hc, sub_smul, one_smul]; abel
  rw [dist_eq_norm, hdiff, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    ho, norm_smul, norm_smul, hh, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  linear_combination hz

private lemma double_projection
    (hv : ‖v‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪h, v⟫ = 0)
    (harc : H.ArcData x c {a,a'} (x + -v))
    (h₁ : Forbidden H x a b (v - d • h))
    (h₂ : Forbidden H x a' b' (d^2 • v - e • h))
    (hδ : Tendsto δ l (𝓝 0)) {u : I → ℂ} (hu : Tendsto u l (𝓝 v))
    (hf : ∃ᶠ i in l, δ i ≠ 0 ∧ b ∈ H.M (x + δ i • u i) ∧ b' ∈ H.M (pt x v h (δ i) d)) :
    False := by
  let s (i : I) := d + δ i * e
  let y i := pt x (-v) h (δ i) (s i)
  let z i := x + δ i • u i
  let w i := pt x v h (δ i) d
  have hs : Tendsto s l (𝓝 d) := by
    simpa only [zero_mul, add_zero, s] using
      (tendsto_const_nhds (x := d)).add (hδ.mul (tendsto_const_nhds (x := e)))
  have hy : Tendsto y l (𝓝 x) := pt_limit _ _ _ hδ hs
  have hz : Tendsto z l (𝓝 x) := by
    simpa only [zero_smul, add_zero, z] using (tendsto_const_nhds (x := x)).add (hδ.smul hu)
  have hw : Tendsto w l (𝓝 x) := pt_limit _ _ _ hδ tendsto_const_nhds
  -- The two directional limits.
  let D i := u i - s i • h + (δ i * coeff (δ i) (s i)) • v
  let E i := (coeff (δ i) d + coeff (δ i) (s i)) • v - e • h
  have hD : Tendsto D l (𝓝 (v - d • h)) := by
    simpa only [zero_mul, zero_smul, add_zero, D] using
      (hu.sub (hs.smul (tendsto_const_nhds (x := h)))).add
        ((hδ.mul (coeff_limit hδ hs)).smul (tendsto_const_nhds (x := v)))
  have hE : Tendsto E l (𝓝 (d^2 • v - e • h)) := by
    simpa only [add_halves, E] using
      (((coeff_limit hδ (tendsto_const_nhds (x := d))).add (coeff_limit hδ hs)).smul
        (tendsto_const_nhds (x := v))).sub (tendsto_const_nhds (x := e • h))
  have hyarc := pt_in_branch harc (by rwa [norm_neg]) hh (by rw [inner_neg_right, ho, neg_zero]) hδ hs
  obtain ⟨i, ⟨hne, hb, hb'⟩, ha, ha', iCol, hiCol, hi⟩ :=
    (hf.and_eventually ((h₁ hy hz hD).and ((h₂ hy hw hE).and hyarc))).exists
  have hd : z i - y i = δ i • D i := by
    dsimp only [z, y, pt, D]
    module
  have he : w i - y i = δ i ^ 2 • E i := by
    dsimp only [w, y, pt, E, s]
    module
  rw [Finset.mem_insert, Finset.mem_singleton] at hiCol
  rcases hiCol with rfl | rfl
  · exact ha _ hne hd hb hi
  · exact ha' _ (pow_ne_zero _ hne) he hb' hi

end

/-! ### Choosing points, colors, and directions -/

private lemma frequent_branch_color {I : Type} {l : Filter I} {P : I → Prop} {z : I → ℂ}
    (hf : ∃ᶠ i in l, P i ∧ z i ∈ H.branchRegion q) :
    ∃ b ∈ q, ∃ᶠ i in l, P i ∧ b ∈ H.M (z i) := by
  have hf' : ∃ᶠ i in l, ∃ b : q, P i ∧ (b:Color) ∈ H.M (z i) :=
    hf.mono (by rintro i ⟨hi, b, hb, hb'⟩; exact ⟨⟨b, hb⟩, hi, hb'⟩)
  obtain ⟨⟨b, hb⟩, hf⟩ := frequently_exists.mp hf'
  exact ⟨b, hb, hf⟩

private lemma choose
    (hp : H.ArcData x c {a,a'} (x - ray t))
    (hq : H.ArcData x c q (x + ray t))
    (hblock : ∀ i ∈ ({a,a'} : Palette), ∀ j ∈ q, H.Blocker x {i,j}) :
    False := by
  have hf := hq.normal
  rw [add_sub_cancel_left] at hf
  let l := 𝓝 ((0:ℝ), ray t)
  have hδ : Tendsto Prod.fst l (𝓝 0) := continuous_fst.continuousAt
  have hu : Tendsto Prod.snd l (𝓝 (ray t)) := continuous_snd.continuousAt
  obtain ⟨b, hb, hf⟩ := frequent_branch_color hf
  obtain ⟨d, hd, h₁⟩ := forbidden (hblock a (by simp) b hb) t one_ne_zero
  rw [one_smul] at h₁
  obtain ⟨b', hb', hf⟩ := frequent_branch_color (hf.and_eventually
    (pt_in_branch hq (norm_ray _) (norm_ray _) (inner_ray_quarter t)
      hδ (tendsto_const_nhds (x := d))))
  obtain ⟨e, -, h₂⟩ := forbidden (hblock a' (by simp) b' hb') t (pow_ne_zero 2 hd)
  rw [sub_eq_add_neg] at hp
  exact double_projection (norm_ray _) (norm_ray _) (inner_ray_quarter t)
    hp h₁ h₂ hδ hu (hf.mono fun _ => and_assoc.mp)

variable [H.Good]

private lemma not_cut_small (d : BranchData (H.M x) c p q) (hsmall : p.card ≤ q.card)
    (hcut : ∀ a ∈ p, ∀ b ∈ q, ¬ H.Live x {a,b}) : False := by
  have : ∃ a a', p = {a,a'} := by
    have hc := Finset.card_le_univ (H.M x)
    rw [show Fintype.card Color = 6 from Fintype.card_fin _] at hc
    have hj := Finset.card_pos.mpr d.left
    have hd := d.card
    have : p.card = 1 ∨ p.card = 2 := by omega
    rcases this with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨a, a, by simp⟩
    · obtain ⟨a, a', -, he⟩ := Finset.card_eq_two.mp h
      exact ⟨a, a', he⟩
  obtain ⟨a, a', rfl⟩ := this
  obtain ⟨t, hp, hq⟩ := EdgeCut.arcs ⟨d, fun _ ha _ hb he => hcut _ ha _ hb he.live⟩
  exact choose hp hq (fun _ ha _ hb => by
    by_contra hn
    exact hcut _ ha _ hb ((H.live_pair_iff (d.sub' ha) (d.symm.sub' hb)).mpr hn))

/-! ### Live graph conclusion -/

variable (H)

lemma live_erase_connected (x : ℂ) (c : Color) :
    PaletteConnected ((H.M x).erase c) (fun a b => H.Live x {a,b}) := by
  by_cases hc : c ∈ H.M x
  · intro p hp hp' hq
    by_contra! hcut
    have d : BranchData (H.M x) c p ((H.M x).erase c \ p) :=
      ⟨hc, hp', hq, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hp⟩
    rcases le_total p.card ((H.M x).erase c \ p).card with hs | hs
    · exact not_cut_small d hs hcut
    · refine not_cut_small d.symm hs (fun b hb a ha => ?_)
      rw [Finset.pair_comm]
      exact hcut a ha b hb
  · rw [Finset.erase_eq_of_notMem hc]
    exact H.live_connected x

lemma live_degree (hm : 3 ≤ (H.M x).card) (ha : a ∈ H.M x) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H.Live x {a,b} ∧ H.Live x {a,c} := by
  obtain ⟨b, hb, hne, hl⟩ := palette_neighbor_of_conn (H.live_connected x) (by omega) ha
  obtain ⟨c, hc, hne', hl'⟩ := palette_neighbor_of_conn (H.live_erase_connected x b)
    (by rw [Finset.card_erase_of_mem hb]; omega) (Finset.mem_erase.mpr ⟨hne, ha⟩)
  exact ⟨b, c, hne, hne', (Finset.mem_erase.mp hc).1.symm, hl, hl'⟩

end OAI.Geometry.PlaneColoring.Cover
