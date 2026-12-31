module

public import OAI.Geometry.PlaneColoring.PolarInnerProduct
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Geometry of arcs

-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring

open scoped Real RealInnerProductSpace

lemma sphere_inter_finite {x y : ℂ} (hne : x ≠ y) (r s : ℝ) :
    (Metric.sphere x r ∩ Metric.sphere y s).Finite := by
  rcases (Metric.sphere x r ∩ Metric.sphere y s).subsingleton_or_nontrivial with
    h | ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩
  · exact h.finite
  refine ((finite_singleton b).insert a).subset ?_
  rintro z ⟨hz, hz'⟩
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hne hab ha hb hz ha' hb' hz'

/-- A preconnected set with at least two points determines the center of
any circle containing it. -/
lemma circle_center_unique {K : Set ℂ} {x y : ℂ} {r s : ℝ}
    (hc : IsPreconnected K) (hnt : K.Nontrivial)
    (hx : K ⊆ Metric.sphere x r) (hy : K ⊆ Metric.sphere y s) : x = y := by
  by_contra hne
  have hf := (sphere_inter_finite hne r s).subset (subset_inter hx hy)
  exact hnt.not_subsingleton (hc.isDiscrete_iff_subsingleton.mp hf.isDiscrete)

/-- A nondegenerate connected set on a unit circle contains an arc. -/
lemma ray_relInterior {x : ℂ} {K : Set ℂ} (h : IsPreconnected K) (hnt : K.Nontrivial)
    (hK : K ⊆ Metric.sphere x 1) :
    ∃ t, ∀ᶠ s in 𝓝 t, x + ray s ∈ K := by
  by_cases hfull : ∀ a, x + ray a ∈ K
  · exact ⟨0, Eventually.of_forall hfull⟩
  obtain ⟨a, ha⟩ := not_forall.mp hfull
  let f (s : ℝ) := x + ray s
  have fc : Continuous f := continuous_const.add continuous_ray
  have hcov : K ⊆ f '' Ico a (a + 6) := by
    intro y hy
    have hd : ‖y - x‖ = 1 := by rw [← dist_eq_norm]; exact hK hy
    obtain ⟨t, ht, he⟩ := exists_ray_eq_Ico a hd
    exact ⟨t, ht, by dsimp [f]; rw [he, add_sub_cancel]⟩
  have : ∃ s ∈ Ico a (a + 6), ∃ t ∈ Ico a (a + 6), f s ∈ K ∧ f t ∈ K ∧ s < t := by
    obtain ⟨y, hy, z, hz, hne⟩ := hnt
    obtain ⟨s, hs, rfl⟩ := hcov hy
    obtain ⟨t, ht, rfl⟩ := hcov hz
    rcases lt_or_gt_of_ne (ne_of_apply_ne f hne) with hst | hts
    · exact ⟨s, hs, t, ht, hy, hz, hst⟩
    · exact ⟨t, ht, s, hs, hz, hy, hts⟩
  obtain ⟨s, hs, t, ht, hKs, hKt, hst⟩ := this
  obtain ⟨v, hsv, hvt⟩ := exists_between hst
  refine ⟨v, ?_⟩
  filter_upwards [Ioo_mem_nhds hsv hvt] with u hu
  -- Split at u; a point of K in both arcs can only be f u.
  have cov : K ⊆ f '' Icc a u ∪ f '' Icc u (a + 6) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hcov hz
    exact (le_total w u).imp (fun h => ⟨_, ⟨hw.1, h⟩, rfl⟩) (fun h => ⟨_, ⟨h, hw.2.le⟩, rfl⟩)
  obtain ⟨_, hz, ⟨p, hp, rfl⟩, q, hq, he⟩ := isPreconnected_closed_iff.mp h _ _
    (isCompact_Icc.image fc).isClosed (isCompact_Icc.image fc).isClosed cov
    ⟨_, hKs, _, ⟨hs.1, hu.1.le⟩, rfl⟩ ⟨_, hKt, _, ⟨hu.2.le, ht.2.le⟩, rfl⟩
  have hlt : q < a + 6 := hq.2.lt_of_ne fun eq => ha (by simpa [← he, eq, f] using hz)
  obtain rfl := ray_injOn_Ico a ⟨hs.1.trans (hu.1.le.trans hq.1), hlt⟩
    ⟨hp.1, hp.2.trans_lt (hu.2.trans ht.2)⟩ (add_left_cancel he)
  obtain rfl := hp.2.antisymm hq.1
  exact hz

namespace LocalGeometry

/-- Orthogonal coordinates adapted to a ray. -/
lemma frame (t : ℝ) (z : ℂ) :
    ⟪z, ray t⟫ • ray t + ⟪z, ray (t + 3 / 2)⟫ • ray (t + 3 / 2) = z := by
  rw [ray_add_three_halves, Complex.inner, Complex.inner]
  have h : (ray t).re * (ray t).re + (ray t).im * (ray t).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_ray, one_pow]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
  · linear_combination z.re * h
  · linear_combination z.im * h

lemma eq_or_neg {t : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (hp : ⟪z, ray (t + 3 / 2)⟫ = 0) :
    z = ray t ∨ z = -ray t := by
  have h := frame t z
  rw [hp, zero_smul, add_zero] at h
  rw [← h, norm_smul, norm_ray, mul_one, Real.norm_eq_abs] at hz
  rcases (abs_eq zero_le_one).mp hz with he | he
  · rw [he, one_smul] at h
    exact .inl h.symm
  · rw [he, neg_smul, one_smul] at h
    exact .inr h.symm

lemma frequently_straddles {f : ℝ → ℝ} {t c d : ℝ} (h : HasDerivAt f d t) (hd : d ≠ 0)
    (hc : f t = c) : (∃ᶠ s in 𝓝 t, f s < c) ∧ (∃ᶠ s in 𝓝 t, c < f s) := by
  subst c
  constructor
  · intro he
    have hmin : IsLocalMin f t := he.mono fun _ => le_of_not_gt
    exact hd (hmin.hasDerivAt_eq_zero h)
  · intro he
    have hmax : IsLocalMax f t := he.mono fun _ => le_of_not_gt
    exact hd (hmax.hasDerivAt_eq_zero h)

/-- Transverse crossing of circles. -/
lemma arc_straddles {x y : ℂ} {r t : ℝ} (hr : r ≠ 0)
    (hd : dist (x + r • ray t) y = 1)
    (hl : y ≠ x + (r - 1) • ray t) (hu : y ≠ x + (r + 1) • ray t) :
    (∃ᶠ s in 𝓝 t, dist (x + r • ray s) y < 1) ∧
    (∃ᶠ s in 𝓝 t, 1 < dist (x + r • ray s) y) := by
  rw [dist_eq_norm] at hd
  have hn : ⟪x + r • ray t - y, ray (t + 3 / 2)⟫ ≠ 0 := by
    intro hp
    rcases eq_or_neg hd hp with h | h
    · exact hl (by rw [sub_smul, one_smul]; linear_combination (norm := abel) -h)
    · exact hu (by rw [add_smul, one_smul]; linear_combination (norm := abel) -h)
  have hder := ((((hasDerivAt_ray t).fun_const_smul r).const_add x).sub_const y).norm_sq
  rw [real_inner_smul_right, real_inner_smul_right] at hder
  have hπ : 0 < π / 3 := by positivity
  obtain ⟨hf, hg⟩ := frequently_straddles hder
    (mul_ne_zero (by norm_num) (mul_ne_zero hr (mul_ne_zero hπ.ne' hn)))
    (congrArg (· ^ 2) hd)
  simp only [dist_eq_norm]
  exact ⟨hf.mono fun _ => (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp,
    hg.mono fun _ => (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp⟩

lemma dist_two (x : ℂ) (t : ℝ) : dist x (x + (2 : ℝ) • ray t) = 2 := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_ray]
  norm_num

end LocalGeometry

lemma ray_straddle {x y : ℂ} {t : ℝ} (hne : x ≠ y) (hlt : dist x y < 2)
    (hd : dist (x + ray t) y = 1) :
    (∃ᶠ s in 𝓝 t, dist (x + ray s) y < 1) ∧ (∃ᶠ s in 𝓝 t, 1 < dist (x + ray s) y) := by
  have hne' : y ≠ x + (2 : ℝ) • ray t := by
    intro he
    rw [he, LocalGeometry.dist_two] at hlt
    exact lt_irrefl _ hlt
  simpa only [one_smul] using
    (@LocalGeometry.arc_straddles x y 1 t one_ne_zero (by rwa [one_smul])
      (by simpa using hne.symm) (by rwa [one_add_one_eq_two]))

namespace LocalGeometry

lemma frequent_ray_ne (t : ℝ) : ∃ᶠ s in 𝓝 t, ray s ≠ ray t := by
  have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  have hd : ∀ᶠ s in 𝓝[≠] t, s ∈ Metric.ball t 6 :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (by norm_num))
  exact ((hne.and hd).frequently.filter_mono nhdsWithin_le_nhds).mono fun _ h he =>
    h.1 (ray_inj (by rw [← Real.dist_eq]; exact h.2) he)

lemma arc_continuum {S : Set ℂ} {x : ℂ} {t r : ℝ} (hr : r ≠ 0)
    (h : ∀ᶠ s in 𝓝 t, x + r • ray s ∈ S) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ K.Nontrivial ∧ K ⊆ S ∧
      ∀ᶠ s in 𝓝 t, x + r • ray s ∈ K := by
  obtain ⟨d, hd, hdS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let f (s : ℝ) := x + r • ray s
  have hc : Continuous f := by unfold f; fun_prop
  let K := f '' Metric.closedBall t d
  have he : ∀ᶠ s in 𝓝 t, x + r • ray s ∈ K := by
    filter_upwards [Metric.closedBall_mem_nhds t hd] with s hs
    exact ⟨s, hs, rfl⟩
  refine ⟨K, (isCompact_closedBall t d).image hc, ?_, ?_, image_subset_iff.mpr hdS, he⟩
  · apply IsPreconnected.image _ _ hc.continuousOn
    rw [Real.closedBall_eq_Icc]
    exact isPreconnected_Icc
  · obtain ⟨s, hs, hsK⟩ := ((frequent_ray_ne t).and_eventually he).exists
    exact ⟨_, hsK, _, he.self_of_nhds, fun eq => hs ((smul_right_inj hr).mp (add_left_cancel eq))⟩

lemma unit_arc_continuum {S : Set ℂ} {x : ℂ} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, x + ray s ∈ S) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ K.Nontrivial ∧ K ⊆ S ∧
      ∀ᶠ s in 𝓝 t, x + ray s ∈ K := by
  simpa only [one_smul] using
    (arc_continuum (S := S) (x := x) (t := t) one_ne_zero (by simpa only [one_smul]))

end LocalGeometry

end OAI.Geometry.PlaneColoring
