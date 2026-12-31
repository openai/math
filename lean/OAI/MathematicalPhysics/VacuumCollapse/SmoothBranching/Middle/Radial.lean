module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Approximately radial labels in the middle

A coordinate convention for the exterior (middle box and transition
to far coordinates). Labels for large-distance geometry on the
three-dimensional spatial coordinates may have angular dependence,
but are strictly decreasing outwards on rays in the range of interest.
Here is basic calculus for this convention. The label has units like
minus log radius. The warp uses it to change spatial coordinates
without changing directions.

See V Q6, Iq, for the regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Real
open scoped ContDiff

/-- Conditions on a label `A` with region of interest `A ≤ hi`. -/
structure Radial (k : ℕ∞ω) (A : V 3 → ℝ) (hi : ℝ) : Prop where
  one : 1 ≤ k
  cont : Continuous A
  center : hi < A 0
  tail : Tendsto A (cocompact _) atBot
  cd {x} : A x ≤ hi → ContDiffAt ℝ k A x
  neg {x} : A x ≤ hi → fderiv ℝ A x x < 0

/-- Rename the radial coordinate, preserving angle. -/
def warp (A : V 3 → ℝ) (x : V 3) : V 3 := exp (-A x) • dir x

def unwarp (A : V 3 → ℝ) : V 3 → V 3 := Function.invFun (warp A)

/-- From the label and unit direction. -/
def radialPt (A : V 3 → ℝ) (p : ℝ × V 3) : V 3 := unwarp A (exp (-p.1) • p.2)

variable {k : ℕ∞ω} {A : V 3 → ℝ} {hi : ℝ} {x y θ : V 3} {s t : ℝ}

lemma warp_zero (A : V 3 → ℝ) : warp A 0 = 0 := by simp [warp]

lemma rad_warp (A : V 3 → ℝ) (hx : x ≠ 0) : rad (warp A x) = exp (-A x) := by
  rw [warp, rad_smul, rad_dir hx, mul_one, abs_of_pos (exp_pos _)]

lemma dir_warp (A : V 3 → ℝ) (x : V 3) : dir (warp A x) = dir x := by
  rw [warp, dir_smul (exp_pos _), dir_dir]

lemma le_rad_warp_iff : exp (-t) ≤ rad (warp A x) ↔ x ≠ 0 ∧ A x ≤ t := by
  by_cases hx : x = 0
  · rw [hx, warp_zero, rad_zero]
    exact iff_of_false (exp_pos _).not_ge (fun h => h.1 rfl)
  rw [rad_warp A hx, exp_le_exp, neg_le_neg_iff, and_iff_right hx]

namespace Radial

variable (h : Radial k A hi)
include h

lemma ne_zero (hx : A x ≤ hi) : x ≠ 0 := by
  rintro rfl
  exact h.center.not_ge hx

lemma mono (ht : t ≤ hi) : Radial k A t :=
  ⟨h.one, h.cont, ht.trans_lt h.center, h.tail, fun hx => h.cd (hx.trans ht),
    fun hx => h.neg (hx.trans ht)⟩

lemma of_le {j : ℕ∞ω} (hj : 1 ≤ j) (hjk : j ≤ k) : Radial j A hi :=
  { h with one := hj, cd := fun hx => (h.cd hx).of_le hjk }

lemma k_ne_zero : k ≠ 0 := (zero_lt_one.trans_le h.one).ne'

lemma diff (hx : A x ≤ hi) : DifferentiableAt ℝ A x :=
  (h.cd hx).differentiableAt h.k_ne_zero

lemma deriv_ray (θ : V 3) (ht : A (t • θ) ≤ hi) :
    HasDerivAt (fun r : ℝ => A (r • θ)) (fderiv ℝ A (t • θ) θ) t := by
  have hd : HasDerivAt (fun r : ℝ => r • θ) θ t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const θ
  exact (h.diff ht).hasFDerivAt.comp_hasDerivAt _ hd

lemma neg_ray (ht : 0 ≤ t) (hx : A (t • θ) ≤ hi) : fderiv ℝ A (t • θ) θ < 0 := by
  have hn := h.neg hx
  rw [map_smul, smul_eq_mul] at hn
  exact lt_of_not_ge (fun h => hn.not_ge (mul_nonneg ht h))

lemma compact (t : ℝ) : IsCompact {x | t ≤ A x} := by
  have ht : ∀ᶠ x in cocompact _, A x < t := h.tail.eventually (eventually_lt_atBot _)
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp ht
  refine hK.of_isClosed_subset (isClosed_le continuous_const h.cont) ?_
  intro x hx
  by_contra hh
  have : A x < t := hK' hh
  exact this.not_ge hx

lemma cont_ray (θ : V 3) : Continuous (fun r : ℝ => A (r • θ)) :=
  h.cont.comp (continuous_id.smul continuous_const)

private lemma down (hs : 0 ≤ s) (hx : A (s • θ) ≤ hi) (hst : s < t) :
    ∃ r ∈ Ioc s t, A (r • θ) < A (s • θ) := by
  have hlim := (h.deriv_ray θ hx).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  have he := hlim.eventually (gt_mem_nhds (h.neg_ray hs hx))
  obtain ⟨r, hr, hlt⟩ := (he.and (Ioc_mem_nhdsGT hst)).exists
  change slope _ s r < 0 at hr
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt.1), zero_mul] at hr
  exact ⟨r, hlt, sub_neg.mp hr⟩

/-- Strict decrease, starting when already in range. -/
lemma decreasing (hs : 0 ≤ s) (hx : A (s • θ) ≤ hi) (hst : s < t) :
    A (t • θ) < A (s • θ) := by
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst.le)
    (h.cont_ray θ).continuousOn
  obtain ⟨z, hz, hz'⟩ := h.down hs hx hst
  have hlt : A (r • θ) < A (s • θ) := (hm (Ioc_subset_Icc_self hz)).trans_lt hz'
  rcases hr.2.eq_or_lt with rfl | hrt
  · exact hlt
  obtain ⟨z', hz', hz''⟩ := h.down (hs.trans hr.1) (hlt.le.trans hx) hrt
  exact (hz''.not_ge (hm ⟨hr.1.trans hz'.1.le, hz'.2⟩)).elim

lemma ray_lt (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : A (s • θ) ≤ hi) :
    A (t • θ) < A (s • θ) ↔ s < t := by
  refine ⟨fun hlt => ?_, h.decreasing hs hx⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hst
  · exact (lt_irrefl _ hlt).elim
  exact (hlt.not_ge (h.decreasing ht (hlt.le.trans hx) hts).le).elim

lemma ray_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : A (s • θ) ≤ hi) :
    A (t • θ) ≤ A (s • θ) ↔ s ≤ t := by
  constructor
  · intro hle
    exact not_lt.mp (fun hts => (h.decreasing ht (hle.trans hx) hts).not_ge hle)
  intro hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact (h.decreasing hs hx hlt).le

lemma dir_lt (hx : A x ≤ hi) (he : dir y = dir x) :
    A y < A x ↔ rad x < rad y := by
  have hs : A (rad x • dir x) ≤ hi := by rw [rad_smul_dir]; exact hx
  have hlt := h.ray_lt (rad_nonneg x) (rad_nonneg y) hs
  rwa [rad_smul_dir, ← he, rad_smul_dir] at hlt

lemma dir_le (hx : A x ≤ hi) (he : dir y = dir x) :
    A y ≤ A x ↔ rad x ≤ rad y := by
  have hs : A (rad x • dir x) ≤ hi := by rw [rad_smul_dir]; exact hx
  have hle := h.ray_le (rad_nonneg x) (rad_nonneg y) hs
  rwa [rad_smul_dir, ← he, rad_smul_dir] at hle

lemma dir_unique (hx : A x ≤ hi) (hy : A y = A x) (he : dir y = dir x) : y = x := by
  have hr : rad x = rad y := (h.dir_le hx he).mp hy.le |>.antisymm <|
    not_lt.mp (fun hlt => ((h.dir_lt hx he).mpr hlt).ne hy)
  exact (rad_smul_dir y).symm.trans (by rw [← hr, he, rad_smul_dir])

lemma dir_exists (ht : t ≤ hi) (hθ : rad θ = 1) : ∃ x, A x = t ∧ dir x = θ := by
  obtain ⟨M, hM⟩ := (h.compact t).bddAbove_image continuous_rad.continuousOn
  obtain ⟨R, hR⟩ := exists_gt (max M 0)
  obtain ⟨hRM, hR0⟩ := max_lt_iff.mp hR
  have hend : A (R • θ) ≤ t := by
    by_contra! hh
    have := hM (mem_image_of_mem rad hh.le)
    rw [rad_smul, hθ, mul_one, abs_of_pos hR0] at this
    exact hRM.not_ge this
  have hstart : t < A ((0 : ℝ) • θ) := by rw [zero_smul]; exact ht.trans_lt h.center
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' hR0.le (h.cont_ray θ).continuousOn
    ⟨hend, hstart.le⟩
  rcases hr.1.eq_or_lt with rfl | hpos
  · exact (hstart.ne hr'.symm).elim
  exact ⟨r • θ, hr', (dir_smul hpos θ).trans (dir_eq hθ)⟩

lemma le_warp (hx : A x ≤ hi) : exp (-hi) ≤ rad (warp A x) :=
  le_rad_warp_iff.mpr ⟨h.ne_zero hx, hx⟩

lemma warp_unique (hx : A x ≤ hi) (he : warp A y = warp A x) : y = x := by
  have hym := h.le_warp hx
  rw [← he, le_rad_warp_iff] at hym
  apply h.dir_unique hx
  · have hr := congrArg rad he
    rwa [rad_warp A (h.ne_zero hx), rad_warp A hym.1, exp_eq_exp, neg_inj] at hr
  · rw [← dir_warp A y, ← dir_warp A x, he]

lemma unwarp_warp (hx : A x ≤ hi) : unwarp A (warp A x) = x :=
  h.warp_unique hx (Function.invFun_eq ⟨x, rfl⟩)

lemma warp_unwarp (hy : exp (-hi) ≤ rad y) : warp A (unwarp A y) = y := by
  have hpos := (exp_pos _).trans_le hy
  have ht : -log (rad y) ≤ hi := by
    rw [← neg_le_neg_iff, neg_neg, ← exp_le_exp, exp_log hpos]
    exact hy
  obtain ⟨x, hx, hxy⟩ := h.dir_exists ht (rad_dir (rad_pos_iff.mp hpos))
  apply Function.invFun_eq
  exact ⟨x, by rw [warp, hx, neg_neg, exp_log hpos, hxy, rad_smul_dir]⟩

lemma unwarp_le (hy : exp (-hi) ≤ rad y) : A (unwarp A y) ≤ hi :=
  (le_rad_warp_iff.mp (by rw [h.warp_unwarp hy]; exact hy)).2

lemma unwarp_lt (hy : exp (-hi) < rad y) : A (unwarp A y) < hi := by
  have hn := h.ne_zero (h.unwarp_le hy.le)
  rw [← h.warp_unwarp hy.le, rad_warp A hn,
    exp_lt_exp, neg_lt_neg_iff] at hy
  exact hy

lemma radialPt_spec (ht : t ≤ hi) (hθ : rad θ = 1) :
    A (radialPt A (t, θ)) = t ∧ dir (radialPt A (t, θ)) = θ := by
  obtain ⟨x, rfl, rfl⟩ := h.dir_exists ht hθ
  change A (unwarp A (warp A x)) = _ ∧ dir (unwarp A (warp A x)) = _
  rw [h.unwarp_warp ht]
  exact ⟨rfl, rfl⟩

lemma radialPt_self (hx : A x ≤ hi) : radialPt A (A x, dir x) = x :=
  h.unwarp_warp hx

lemma cd_warp (hx : A x ≤ hi) : ContDiffAt ℝ k (warp A) x :=
  (h.cd hx).neg.exp.smul (contDiffAt_dir (h.ne_zero hx))

lemma warp_deriv_injective (hx : A x ≤ hi) :
    Function.Injective (fderiv ℝ (warp A) x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hd := (h.cd_warp hx).differentiableAt h.k_ne_zero
  have hx0 := h.ne_zero hx
  have hw := (exp_pos _).trans_le (h.le_warp hx)
  have hw0 := rad_pos_iff.mp hw
  -- Angular identity forces kernel vector to be radial.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, v = c • x := by
    have hvd : fderiv ℝ (dir ∘ warp A) x v = 0 := by
      rw [fderiv_comp x (differentiableAt_dir hw0) hd, ContinuousLinearMap.comp_apply, hv,
        map_zero]
    rw [show dir ∘ warp A = dir from funext (dir_warp A), fderiv_dir hx0,
      smul_eq_zero] at hvd
    have he := hvd.resolve_left (inv_ne_zero (rad_pos_iff.mpr hx0).ne')
    rw [dir, smul_smul] at he
    exact ⟨_, sub_eq_zero.mp he⟩
  -- But the radial label differential is nonzero on this line.
  let τ (y : V 3) := -log (rad y)
  have hdτ : DifferentiableAt ℝ τ (warp A x) :=
    ((differentiableAt_rad hw0).log hw.ne').neg
  have he : τ ∘ warp A =ᶠ[𝓝 x] A := by
    filter_upwards [eventually_ne_nhds hx0] with z hz
    change -log (rad (warp A z)) = _
    rw [rad_warp A hz, log_exp, neg_neg]
  have hvA : fderiv ℝ A x v = 0 := by
    rw [← he.fderiv_eq, fderiv_comp x hdτ hd, ContinuousLinearMap.comp_apply, hv, map_zero]
  rw [hc, map_smul, smul_eq_zero] at hvA
  rw [hc, hvA.resolve_right (h.neg hx).ne, zero_smul]

lemma invertible (hx : A x ≤ hi) : (fderiv ℝ (warp A) x).IsInvertible := by
  let L := (fderiv ℝ (warp A) x).toLinearMap
  have hi : Function.Injective L := h.warp_deriv_injective hx
  let hb := LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨hb.toContinuousLinearEquiv, rfl⟩

lemma cd_unwarp (hy : exp (-hi) < rad y) : ContDiffAt ℝ k (unwarp A) y := by
  let x := unwarp A y
  have he : warp A x = y := h.warp_unwarp hy.le
  have hx : A x ≤ hi := h.unwarp_le hy.le
  have hc := h.cd_warp hx
  obtain ⟨L, hL⟩ := h.invertible hx
  have hd : HasFDerivAt (warp A) (L : V 3 →L[ℝ] V 3) x := by
    rw [hL]
    exact (hc.differentiableAt h.k_ne_zero).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph (warp A) hd h.k_ne_zero
  have hm : warp A x ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hd h.k_ne_zero
  have hc' : ContDiffAt ℝ k e.symm (warp A x) := hc.to_localInverse hd h.k_ne_zero
  rw [he] at hm hc'
  apply hc'.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hm,
    continuous_rad.continuousAt.eventually (lt_mem_nhds hy)] with z hz hlt
  symm
  apply h.warp_unique (h.unwarp_le (le_of_lt hlt))
  rw [h.warp_unwarp (le_of_lt hlt)]
  exact e.right_inv hz

lemma cd_radialPt (ht : t < hi) (hθ : rad θ = 1) :
    ContDiffAt ℝ k (radialPt A) (t, θ) := by
  have hr : exp (-hi) < rad (exp (-t) • θ) := by
    rw [rad_smul, hθ, mul_one, abs_of_pos (exp_pos _), exp_lt_exp, neg_lt_neg_iff]
    exact ht
  exact (h.cd_unwarp hr).comp (f := fun p => exp (-p.1) • p.2) (t, θ)
    (contDiffAt_fst.neg.exp.smul contDiffAt_snd)

end Radial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
