module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding
import OAI.Analysis.AsymptoticField.SpatialIntegral.SpaceIntegralRepresentatives
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.AsymptoticField.MatrixCD
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Compactly supported change of variables

For `spaceIntegral` on `AsymptoticVector d`. The change of variables `f` is an embedding
on an open set `S` (see `IsChange`); the integrand `g` on the target is
nearly internal, supported in the image of a compact set `K ⊆ S`.

We apply classical change of variables to smooth representatives.
For `f` we use smooth lifting on `S`. For `g` we arrange that even
the internal support consists of representatives of points of `f(K)`.

We must also choose the internal domain for the integral. Using a
cutoff equal to one on `K`, we take an internal closed neighborhood
of representatives of points of `K`, staying in representatives of
a compact `L ⊆ S`. The lift of `f` is injective there; and the interior
image contains the support we need, by exact lifting over fibers.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SpatialIntegral
open Filter Set Function
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] {d : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {F : ℕ → Type} [Model Y F] [ModelVectorSpace Y F]

namespace IsChange

variable {S K : Set (AsymptoticVector d)}
  {f : AsymptoticVector d → AsymptoticVector d} {g : AsymptoticVector d → Y}

/-! ## Scalar case: classical change of variables on representatives -/

section Raw
open _root_.MeasureTheory
local notation "E" => (Fin d → ℝ)

variable {φ : ℕ → (Fin d → ℝ) → Fin d → ℝ}

private theorem represents_det (ho : IsOpen S) (h : SMRepOn φ f S) {x z}
    (hz : z ∈ S) (hx : Represents x z) :
    Represents (fun i ↦ (fderiv ℝ (φ i) (x i)).det) (jacobianWithin univ f z).det := by
  rw [← jacobianWithin_of_mem_nhds (ho.mem_nhds hz)]
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact (h.jacobian_max ho.uniqueDiffOn).det.repOn hz hx

private def RawSupport (G : ℕ → E → ℝ) (K : Set (AsymptoticVector d)) : Prop :=
  ∀ x, (Ev i, x i ∈ tsupport (G i)) → Reps K x

private theorem rawInt {g : AsymptoticVector d → 𝓡} {G : ℕ → E → ℝ}
    (hk : KSet K) (hr : RepOn G g univ)
    (hc : Ev i, Continuous (G i)) (hs : RawSupport G K) :
    Represents (fun i ↦ ∫ x, G i x) (spaceIntegral g) := by
  obtain ⟨R, hR⟩ := hk.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ : ∃ a, R < Real.exp a := (Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop R)).exists
  refine RepOn.spaceIntegral hr (represents_cpowN a).poly ?_ hc
  nonstandard
  intro x hx
  by_contra hn
  obtain ⟨z, hz, rx⟩ := hs x ((holds_not.mpr hn).mono fun _ hi ↦ subset_tsupport _ hi)
  obtain ⟨i, hi, hi'⟩ := (hx.and (rx.eventually_lt ((hR z hz).trans_lt ha))).exists
  exact hi.not_gt hi'

private theorem exists_raw {g : AsymptoticVector d → 𝓡} (hk : KSet K) (hg : NearlyInternal g)
    (hs : support g ⊆ K) :
    ∃ G, RepOn G g univ ∧ (∀ i, Continuous (G i)) ∧ RawSupport G K := by
  obtain ⟨k, hk, rfl⟩ := hk
  obtain ⟨_, hr, hn⟩ := NearlyInternalOn.exists_rep_support hg OpenRep.univ k (fun _ _ hz ↦ hs hz)
  obtain ⟨G, hr, hc, hn⟩ := RepOn.exists_smooth_support hr hn
  refine ⟨_, hr, fun i ↦ (hc i).continuous, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hn.tsupport hx
  obtain ⟨z, ry⟩ := hk y hy
  exact ⟨_, ⟨_, hy, ry⟩, ry.congr_rapid hxy⟩

private theorem tube (hk : KSet K) (hs : K ⊆ S) (ho : OpenRep S) :
    ∃ L, KSet L ∧ L ⊆ S ∧
      ∃ U : ℕ → Set E, (∀ i, IsClosed (U i)) ∧
        (∀ x, (Ev i, x i ∈ U i) → Reps L x) ∧
        ∀ x, Reps K x → Ev i, x i ∈ interior (U i) := by
  obtain ⟨c, hc, hck, L, hL, hsub, hLS⟩ := KSet.exists_mask hk hs ho
  obtain ⟨C, hr, hC, hCL⟩ := exists_raw hL hc hsub
  refine ⟨L, hL, hLS, _, fun i ↦ isClosed_tsupport _, hCL, ?_⟩
  rintro x ⟨z, hz, hx⟩
  have hpos : 0 < c z := by rw [hck z hz]; exact zero_lt_one
  exact (Represents.zero.lt (hr trivial hx) hpos).mono fun i hi ↦
    interior_maximal (subset_tsupport (C i)) (hC i).isOpen_support hi.ne'

open scoped ContDiff

omit [Scale] in
private theorem change_raw {U : Set E} (hu : IsClosed U) {ψ : E → E}
    (hc : ContDiff ℝ ∞ ψ) (hi : InjOn ψ U) {G : E → ℝ}
    (hg : Continuous G) (hs : support G ⊆ ψ '' interior U) :
    let P := U.indicator fun x ↦ |(fderiv ℝ ψ x).det| • G (ψ x)
    Continuous P ∧ ∫ x, P x = ∫ x, G x := by
  dsimp only
  constructor
  · apply Continuous.indicator
    · intro x hx
      have hz : G (ψ x) = 0 := by
        by_contra hn
        obtain ⟨y, hy, he⟩ := hs hn
        obtain rfl := hi (interior_subset hy) (hu.frontier_subset hx) he
        exact hx.2 hy
      rw [hz, smul_zero]
    · exact (ContinuousLinearMap.continuous_det.comp
        (hc.continuous_fderiv (by simp))).abs.smul (hg.comp hc.continuous)
  · rw [integral_indicator hu.measurableSet,
      ← integral_image_eq_integral_abs_det_fderiv_smul volume hu.measurableSet
        (fun x _ ↦ (hc.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hi]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
      Classical.byContradiction fun hn ↦ hx (image_mono interior_subset (hs hn))

private theorem change_scalar (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    {g : AsymptoticVector d → 𝓡} (hg : NearlyInternal g) (hsub : support g ⊆ f '' K) :
    spaceIntegral (pullVol S f g) = spaceIntegral g := by
  obtain ⟨φ, hf, hc⟩ := RegOn.exists_sMRepOn h.reg h.op
  have ho := h.op.isOpen
  have hd z (hz : z ∈ S) : Bijective (fderivWithin 𝓡 f S z) := by
    rw [fderivWithin_of_isOpen ho hz]
    exact h.bijective z hz
  have hk' := hk.image (h.reg.ni.mono hs)
  obtain ⟨G, hG, hg, hgs⟩ := exists_raw hk' hg hsub
  obtain ⟨L, hL, hLS, U, hu, hul, hku⟩ := tube hk hs h.op
  have hus x (hx : Ev i, x i ∈ U i) : Reps S x :=
    let ⟨_, hz, rx⟩ := hul x hx
    ⟨_, hLS hz, rx⟩
  -- We can apply classical change of variables
  have hi := hf.eventually_injOn ho h.inj (fun z hz ↦ (h.bijective z hz).1) hus
  have hj : Ev i, ∀ y ∈ support (G i), y ∈ φ i '' interior (U i) := by
    nonstandard
    intro y hy
    obtain ⟨_, ⟨z, hz, rfl⟩, ry⟩ := hgs y (hy.mono fun _ e ↦ subset_tsupport _ e)
    obtain ⟨x, rx, he⟩ := hf.surj_reps (hs hz)
      (ho.uniqueDiffOn _ (hs hz)) (hd _ (hs hz)).2 ry
    exact ((hku x ⟨_, hz, rx⟩).and he).mono fun i h ↦ ⟨_, h.1, h.2⟩
  let P (i) := (U i).indicator fun x ↦ |(fderiv ℝ (φ i) x).det| • G i (φ i x)
  have hp : Ev i, Continuous (P i) ∧ ∫ x, P i x = ∫ x, G i x :=
    (hi.and hj).mono fun i h ↦ change_raw (hu i) (hc i) h.1 (hg i) (fun _ ↦ h.2 _)
  -- Descend both integrals
  have hr : RepOn P (pullVol S f g) univ := by
    intro x z _ rx
    by_cases hx : Ev i, x i ∈ U i
    · have hz : z ∈ S := (Rep.mem_iff rx).mpr (hus x hx)
      rw [pullVol, indicator_of_mem hz]
      exact ((represents_det ho hf hz rx).abs.smul (hG trivial (hf.repOn hz rx))).congr
        (hx.mono fun _ hi ↦ by simp only [P, indicator_of_mem hi])
    · have hz : pullVol S f g z = 0 := by
        by_contra hn
        exact hx ((hku x ⟨_, h.support_pullVol hs hsub hn, rx⟩).mono
          fun _ hi ↦ interior_subset hi)
      rw [hz]
      exact Represents.zero.congr ((holds_not.mpr hx).mono fun _ hi ↦ (indicator_of_notMem hi _).symm)
  have hs' : RawSupport P L := fun x hx ↦ hul x (hx.mono fun i e ↦
    closure_minimal support_indicator_subset (hu i) e)
  exact (rawInt hL hr (holds_and.mp hp).1 hs').eq_of_eq
    (rawInt hk' hG (Eventually.of_forall hg) hgs) (holds_and.mp hp).2

end Raw

/-! ## General case by separation -/

private theorem eq_of_forms {x y : Y}
    (h : ∀ L : Y →L[𝓡] 𝓡, NearlyInternal L → L x = L y) : x = y := by
  obtain ⟨L, hL, -, e⟩ := ModelVectorSpace.dc_norming (x - y)
  rwa [map_sub, h L hL, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at e

/-- Change of variables, weighted pullback version. -/
theorem spaceIntegral_pullVol (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    (hg : NearlyInternal g) (hsub : support g ⊆ f '' K) :
    spaceIntegral (pullVol S f g) = spaceIntegral g := by
  have hg' := spaceable_of_support OpenRep.univ (hk.image (h.reg.ni.mono hs))
    (subset_univ _) hg hsub
  apply eq_of_forms
  intro L hL
  have he : (fun x ↦ L (pullVol S f g x)) = pullVol S f (fun y ↦ L (g y)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [pullVol, hx]
  rw [← spaceIntegral_map (h.spaceable_pullVol hk hs hg hsub) hL,
    ← spaceIntegral_map hg' hL, he]
  exact h.change_scalar hk hs (hL.after hg) ((support_comp_subset (map_zero L) g).trans hsub)

/-- Change of variables, pushforward version. -/
theorem spaceIntegral_chartPush (h : IsChange S f) (hk : KSet K) (hs : K ⊆ S)
    (hg : NearlyInternalOn g S) (hsub : S ∩ support g ⊆ K) :
    spaceIntegral (chartPush S f g) =
      spaceIntegral (S.indicator (fun x ↦ |(jacobianWithin univ f x).det| • g x)) := by
  rw [← h.spaceIntegral_pullVol hk hs (h.spaceable_chartPush hk hs hg hsub).ni
    (h.support_chartPush hsub)]
  exact congrArg _ (indicator_congr fun _ hx ↦ by rw [h.chartPush_apply hx])

end IsChange

/-! ## Whole-space formulas -/

theorem IsChange.pull_global {φ : AsymptoticVector d → AsymptoticVector d} (hc : IsChange univ φ)
    (hs : Surjective φ) {g : AsymptoticVector d → Y} (hg : Spaceable g) :
    Spaceable (fun x ↦ |(jacobianWithin univ φ x).det| • g (φ x)) ∧
    spaceIntegral (fun x ↦ |(jacobianWithin univ φ x).det| • g (φ x)) = spaceIntegral g := by
  obtain ⟨_, hk, incl⟩ := hc.cover_global hs hg.supp.isBounded
  simpa only [pullVol, indicator_univ] using
    And.intro (hc.spaceable_pullVol hk (subset_univ _) hg.ni incl)
      (hc.spaceIntegral_pullVol hk (subset_univ _) hg.ni incl)

theorem spaceIntegral_dilate {g : AsymptoticVector d → Y} (hg : Spaceable g)
    (y : AsymptoticVector d) {r : 𝓡} (hr : 0 < r) (c : 𝓡) :
    c • spaceIntegral g = spaceIntegral (fun h ↦ (c * r ^ d) • g (y + r • h)) := by
  let φ (h : AsymptoticVector d) := y + r • h
  have hφ : IsChange univ φ :=
    ⟨OpenRep.univ, (RegularOn.const _).add ((RegularOn.const _).smul RegularOn.id),
     fun _ _ _ _ e ↦ smul_right_injective _ hr.ne' (add_left_cancel e),
     fun x _ ↦ (det_jacobianWithin_shift_scale y r x).trans_ne (pow_ne_zero _ hr.ne')⟩
  have hs : Surjective φ := fun x ↦
    ⟨r⁻¹ • (x - y), by simp only [φ, smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  obtain ⟨hp, he⟩ := hφ.pull_global hs hg
  rw [← he, ← spaceIntegral_smul hp]
  simp only [φ, det_jacobianWithin_shift_scale, abs_of_nonneg (pow_nonneg hr.le _), smul_smul]

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
