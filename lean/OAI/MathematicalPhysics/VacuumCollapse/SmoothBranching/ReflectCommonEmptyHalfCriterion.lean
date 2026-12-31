module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.ExtendFrom

/-!
# Criteria for smoothness up to the wall

An ambient function is Cᵏ up to the boundary of a slab if continuous
and frame derivatives through order k exist in the interior (Cᵏ there)
and have limits up to the boundary. Also the C^∞ variant assuming just
boundedness locally at each boundary point, for complete target.

More generally works with an analytic spanning frame on a set identified
in some global chart with the closure of an open convex set. We use the
criterion also with temporal boundaries.

Also some extension corollaries: linearity, sampling dependence,
through a wall of the whole (half-)cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

section
namespace ADS

variable {m p : ℕ} {M : Mfd m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### General criterion -/

structure ConvexPatch (M : Mfd m) (e : OpenPartialHomeomorph M (V m))
    (s : Set M) : Prop where
  chart : IsChart M 1 e
  target : e.target = univ
  source : closure s ⊆ e.source
  open' : IsOpen s
  convex : Convex ℝ (e.symm ⁻¹' s)

namespace ConvexPatch

variable {e : OpenPartialHomeomorph M (V m)} {s : Set M}
variable {fr : M → Mat m p} {co : M → Mat p m}
variable {f : M → E} {g : Fin p → M → E}

lemma mem_target (P : ConvexPatch M e s) (z) : z ∈ e.target := P.target.symm ▸ mem_univ _

lemma closure_symm (P : ConvexPatch M e s) :
    e.symm ⁻¹' closure s = closure (e.symm ⁻¹' s) := by
  simpa only [OpenPartialHomeomorph.symm_source, P.target, univ_inter] using
    e.symm.preimage_closure s

lemma symm_continuous (P : ConvexPatch M e s) : Continuous e.symm :=
  continuous_iff_continuousAt.mpr fun y => e.symm.continuousAt (P.mem_target y)

/-- Extend one order of derivatives. -/
lemma hasMDerivWithinAt (P : ConvexPatch M e s) (H : IsDFrame M fr co)
    (hf : ContinuousOn f (closure s)) (hg : ∀ i, ContinuousOn (g i) (closure s))
    (hd : ∀ x ∈ s, HasMDerivAt M f (frAssemble (co x) (fun i => g i x)) x) :
    ∀ x ∈ closure s, HasMDerivWithinAt M f (frAssemble (co x) (fun i => g i x)) (closure s) x := by
  let u := e.symm ⁻¹' s
  have map : MapsTo e.symm (closure u) (closure s) := P.closure_symm.ge
  let A := fun z => co (e.symm z) * jac (flat m) M e.symm z
  let D := fun z => frAssemble (A z) (fun i => g i (e.symm z))
  have cA : Continuous A :=
    continuous_iff_continuousAt.mpr fun z =>
      ((P.chart.symm_cdAt (P.mem_target z)).co_mat H (r := 0) (by simp)).continuousAt
  have cD : ContinuousOn D (closure u) :=
    (contDiff_frAssemble (k := 0)).continuous.comp_continuousOn
      (f := fun z => (A z, fun i => g i (e.symm z)))
      (cA.continuousOn.prodMk (continuousOn_pi.mpr fun i =>
        (hg i).comp P.symm_continuous.continuousOn map))
  have deriv : ∀ z ∈ u, HasFDerivAt (f ∘ e.symm) (D z) z :=
    fun z hz => (hasMDerivAt_assemble_chart P.chart (P.mem_target z)).mp (hd _ hz)
  intro x hx
  have hx' : e x ∈ closure u := P.closure_symm.le (by
    simpa only [mem_preimage, e.left_inv (P.source hx)] using hx)
  rw [← e.left_inv (P.source hx),
    hasMDerivWithinAt_assemble_chart P.chart (P.mem_target (e x)), P.closure_symm]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (deriv z hz).differentiableAt.differentiableWithinAt)
    P.convex (P.open'.preimage P.symm_continuous)
    (fun z hz => ((hf.comp P.symm_continuous.continuousOn map) z hz).mono subset_closure)
    (Tendsto.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => (deriv z hz).fderiv.symm)
      ((cD _ hx').mono subset_closure))

/-- A continuous tower of derivatives on the closure. -/
lemma cmOn_tower (P : ConvexPatch M e s) (H : IsDFrame M fr co) (k : ℕ)
    {F : List (Fin p) → M → E}
    (hc : ∀ w, w.length ≤ k → ContinuousOn (F w) (closure s))
    (hd : ∀ w, w.length < k → ∀ x ∈ s,
      HasMDerivAt M (F w) (frAssemble (co x) (fun i => F (i :: w) x)) x) :
    CmOn M k (F []) (closure s) := by
  suffices h : ∀ (n : ℕ) w, w.length + n ≤ k → CmOn M n (F w) (closure s)
    from h k [] (by simp)
  intro n
  induction n with
  | zero =>
      intro w hw
      rw [Nat.cast_zero, cmOn_zero]
      exact hc w hw
  | succ n ih =>
      intro w hw
      rw [Nat.cast_succ]
      refine H.cmOn_succ_of_assemble (W := fun i => F (i :: w))
        (P.hasMDerivWithinAt H (hc w (by omega))
          (fun i => hc (i :: w) (by simp; omega))
          (hd w (by omega)))
        fun i => ih _ (by simp; omega)

lemma cmOn_lim_nat (P : ConvexPatch M e s) (H : IsDFrame M fr co) (k : ℕ)
    (hc : ContinuousOn f (closure s)) (hf : ∀ x ∈ s, CmAt M k f x)
    (h : ∀ w : List (Fin p), w.length ≤ k → ∀ x ∈ closure s,
      ∃ v, Tendsto (frDs M fr w f) (𝓝[s] x) (𝓝 v)) :
    CmOn M k f (closure s) := by
  let F := fun w => extendFrom s (frDs M fr w f)
  have he : EqOn f (F []) (closure s) :=
    fun x hx => (extendFrom_eq hx ((hc x hx).mono subset_closure)).symm
  have eq (w : List (Fin p)) (hw : w.length ≤ k) : EqOn (F w) (frDs M fr w f) s :=
    fun x hx => extendFrom_eq (subset_closure hx)
      (((hf x hx).frDs H w (r := 0) (by simpa using hw)).continuousAt.continuousWithinAt)
  refine CmOn.congr (P.cmOn_tower H k
    (fun w hw => continuousOn_extendFrom subset_rfl (h w hw)) ?_) he
  intro w hw x hx
  have hd := (hf x hx).frDs H w (r := 1)
    (by exact_mod_cast (show 1 + w.length ≤ k by omega))
  have ei : (fun i => F (i :: w) x) =
      (fun i => frD M fr i (frDs M fr w f) x) :=
    funext fun i => eq (i :: w) (by simpa) hx
  rw [ei, H.assemble]
  exact (hd.hasMDerivAt le_rfl).congr_of_eventuallyEq
    (eventually_of_mem (P.open'.mem_nhds hx) fun _ hy => eq w hw.le hy)

lemma cmOn_lim (P : ConvexPatch M e s) (H : IsDFrame M fr co) (k : ℕ∞)
    (hc : ContinuousOn f (closure s)) (hf : ∀ x ∈ s, CmAt M k f x)
    (h : ∀ w : List (Fin p), w.length ≤ k → ∀ x ∈ closure s,
      ∃ v, Tendsto (frDs M fr w f) (𝓝[s] x) (𝓝 v)) :
    CmOn M k f (closure s) := by
  induction k with
  | top =>
      exact cmOn_infty.mpr fun n =>
        P.cmOn_lim_nat H n hc (fun x hx => (hf x hx).order n) fun w _ => h w le_top
  | coe n =>
      exact P.cmOn_lim_nat H n hc hf fun w hw => h w (Nat.cast_le.mpr hw)

variable [CompleteSpace E]

lemma has_limit (P : ConvexPatch M e s) (H : IsDFrame M fr co)
    (hf : ∀ x ∈ s, CmAt M 1 f x) {x : M} (hx : x ∈ closure s) {C : ℝ}
    (h : ∀ᶠ y in 𝓝[s] x, frNorm M fr 1 f y ≤ C) :
    ∃ v, Tendsto f (𝓝[s] x) (𝓝 v) := by
  have he : x ∈ e.source := P.source hx
  let cost := frChartCost M fr co 1 e
  let A := cost x + 1
  have hb : ∀ᶠ y in 𝓝[s] x, cost y ≤ A :=
    nhdsWithin_le_nhds ((H.continuousAt_frChartCost (k := 1) P.chart he)
      (ge_mem_nhds (lt_add_one (cost x))))
  have sym : Tendsto e.symm (𝓝[e.symm ⁻¹' s] (e x)) (𝓝[s] x) := by
    nth_rw 2 [← e.left_inv he]
    exact P.symm_continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage ..)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp (sym.eventually (hb.and h))
  let u := Metric.ball (e x) r ∩ e.symm ⁻¹' s
  have deriv (z) (hz : z ∈ u) :
      DifferentiableAt ℝ (f ∘ e.symm) z ∧ ‖fderiv ℝ (f ∘ e.symm) z‖ ≤ A * C := by
    have ez := P.mem_target z
    have cz := hf _ hz.2
    rw [← e.right_inv ez]
    have es := e.map_target ez
    have nn : 0 ≤ A := (frChartCost_nonneg (k := 1)).trans (hr' hz).1
    exact ⟨((cmAt_iff P.chart es).mp cz).differentiableAt one_ne_zero,
      ((fderiv_le_jnorm (k := 1) le_rfl).trans (H.jnorm_le_frNorm cz P.chart es)).trans
      (mul_le_mul (hr' hz).1 (hr' hz).2 frNorm_nonneg nn)⟩
  have ce := (e.continuousAt he).continuousWithinAt (s := s)
  have map : ∀ᶠ y in 𝓝[s] x, e y ∈ u ∧ e.symm (e y) = y := by
    filter_upwards [ce (Metric.ball_mem_nhds (e x) hr), self_mem_nhdsWithin] with y hy hy'
    have ey := e.left_inv (P.source (subset_closure hy'))
    exact ⟨⟨hy, mem_preimage.mpr (ey.symm ▸ hy')⟩, ey⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply cauchy_iff_exists_le_nhds.mp
  refine cauchy_map_iff.mpr ⟨this, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (g := fun p => A*C * dist (e p.1) (e p.2)) ?_ ?_
  · filter_upwards [tendsto_fst.eventually map, tendsto_snd.eventually map] with p h₁ h₂
    have h := ((convex_ball ..).inter P.convex).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (deriv z hz).1) (fun z hz => (deriv z hz).2) h₂.1 h₁.1
    simpa only [dist_eq_norm, Function.comp_apply, h₁.2, h₂.2] using h
  · simpa only [dist_self, mul_zero, Function.comp_apply] using
      ((ce.tendsto.comp tendsto_fst).dist (ce.tendsto.comp tendsto_snd)).const_mul (A*C)

lemma cmOn_bdd (P : ConvexPatch M e s) (H : IsDFrame M fr co)
    (hc : ContinuousOn f (closure s)) (hf : ∀ x ∈ s, CmAt M ∞ f x)
    (h : ∀ k, ∀ x ∈ closure s, ∃ C, ∀ᶠ y in 𝓝[s] x, frNorm M fr k f y ≤ C) :
    CmOn M ∞ f (closure s) := by
  refine P.cmOn_lim H ⊤ hc hf fun w _ x hx => ?_
  obtain ⟨C,hC⟩ := h (1 + w.length) x hx
  exact P.has_limit H (fun y hy => ((hf y hy).frDs_infty H w).one) hx
    (hC.mono fun y hy => (frNorm_frDs le_rfl).trans hy)

end ConvexPatch

/-! ### Convex patches -/

lemma ConvexPatch.prod {n : ℕ} {N : Mfd n} {e e'} {s : Set M} {t : Set N}
    (P : ConvexPatch M e s) (Q : ConvexPatch N e' t) :
    ConvexPatch (M ×ᵐ N) (prodChart M N e e') (s ×ˢ t) where
  chart := P.chart.prod Q.chart
  target := eq_univ_iff_forall.mpr fun _ => ⟨trivial,P.mem_target _, Q.mem_target _⟩
  source := by
    rw [closure_prod_eq]
    exact fun _ h => ⟨⟨P.source h.1,Q.source h.2⟩, trivial⟩
  open' := P.open'.prod Q.open'
  convex := (P.convex.prod Q.convex).linear_preimage (vprod m n).symm.toLinearMap

lemma convexPatch_time {I : Set ℝ} (hI : IsOpen I) (h : Convex ℝ I) :
    ConvexPatch line (line.chart 0) I where
  chart := line.isChart _
  target := rfl
  source := fun _ _ => trivial
  open' := hI
  convex := h.linear_preimage (LinearMap.proj 0 : V 1 →ₗ[ℝ] ℝ)

private lemma convex_rad_lt (r : ℝ) : Convex ℝ {x : V m | rad x < r} := by
  have h : ConvexOn ℝ univ (rad (n := m)) := by
    refine ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ => (rad_add_le ..).trans ?_⟩
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact le_rfl
  simpa using h.convex_lt r

lemma convexPatch_hemisphere (b : Bool) :
    ConvexPatch (sph m) (sph.stereo b) {q | 0 < sph.sign b * q.1 (Fin.last m)} := by
  have cz : Continuous (fun q : sph m => sph.sign b * q.1 (Fin.last m)) :=
    continuous_const.mul ((continuous_apply _).comp continuous_subtype_val)
  refine ⟨sph.isChart _ _, sph.stereo_target _, ?_, isOpen_lt continuous_const cz, ?_⟩
  · intro q hq
    have h : 0 ≤ sph.sign b * q.1 (Fin.last m) :=
      closure_minimal (fun _ h => le_of_lt h) (isClosed_le continuous_const cz) hq
    exact (add_pos_of_pos_of_nonneg zero_lt_one h).ne'
  · convert convex_rad_lt (m := m) 1 using 1
    ext x
    simp only [mem_preimage, mem_ofPred_eq, sph.val_stereo_symm, sph.param_last]
    rw [← mul_assoc, sph.sign_mul_self, one_mul, sub_pos, sph.factor,
      lt_div_iff₀ (sph.one_add_dot_pos x), ← rad_sq,
      ← sq_lt_sq₀ (rad_nonneg x) (by norm_num : (0:ℝ) ≤ 1)]
    constructor <;> intro h <;> linarith

namespace SlabLaw

lemma closure_neg : closure {q | S3.z q < 0} = {q | S3.z q ≤ 0} := by
  have cz := (S3.cm_z (k := 0)).continuous
  apply le_antisymm (closure_minimal (fun _ h => le_of_lt h) (isClosed_le cz continuous_const))
  have hm : MapsTo S3.mirror {q | 0 < S3.z q} {q | S3.z q < 0} :=
    fun q h => (S3.z_mirror q).trans_lt (neg_neg_of_pos h)
  intro q h
  rw [← S3.mirror_mirror q]
  apply hm.closure (S3.cd_mirror (k := 0)).continuous
  rwa [closure_pos, mem_ofPred_eq, S3.z_mirror, neg_nonneg]

@[expose] def strict (I : Set ℝ) := Slab I ∩ ESU.phys
@[expose] def strictD (I : Set ℝ) := Slab I ∩ {p | ESU.z p < 0}

lemma closure_strict (I : Set ℝ) : closure (strict I) = iSlab (closure I) := by
  change closure (I ×ˢ {q | 0 < S3.z q}) = _
  rw [closure_prod_eq, closure_pos]; rfl

lemma closure_strictD (I : Set ℝ) : closure (strictD I) = iSlabD (closure I) := by
  change closure (I ×ˢ {q | S3.z q < 0}) = _
  rw [closure_prod_eq, closure_neg]; rfl

variable {I : Set ℝ} {f : ESU → E}

lemma patch_strict (hI : IsOpen I) (hv : Convex ℝ I) :
    ConvexPatch ESU (prodChart line S3 (line.chart 0) (sph.stereo true)) (strict I) := by
  have h := convexPatch_hemisphere (m := 3) true
  simp [sph.sign] at h
  exact (convexPatch_time hI hv).prod h

lemma patch_strictD (hI : IsOpen I) (hv : Convex ℝ I) :
    ConvexPatch ESU (prodChart line S3 (line.chart 0) (sph.stereo false)) (strictD I) := by
  have h := convexPatch_hemisphere (m := 3) false
  simp [sph.sign] at h
  exact (convexPatch_time hI hv).prod h

lemma criterion_lim (k : ℕ∞) (hI : IsOpen I) (hv : Convex ℝ I)
    (hc : ContinuousOn f (iSlab (closure I))) (hf : ∀ x ∈ strict I, CmAt ESU k f x)
    (h : ∀ w : List (Fin 4), w.length ≤ k → ∀ x ∈ iSlab (closure I),
      ∃ v, Tendsto (Ederivs w f) (𝓝[strict I] x) (𝓝 v)) :
    CmOn ESU k f (iSlab (closure I)) := by
  rw [← closure_strict] at hc h ⊢
  exact (patch_strict hI hv).cmOn_lim ESU.isDFrame k hc hf h

lemma criterion_bdd [CompleteSpace E] (hI : IsOpen I) (hv : Convex ℝ I)
    (hc : ContinuousOn f (iSlab (closure I))) (hf : ∀ x ∈ strict I, CmAt ESU ∞ f x)
    (h : ∀ k, ∀ x ∈ iSlab (closure I), ∃ C, ∀ᶠ y in 𝓝[strict I] x, eNorm k f y ≤ C) :
    CmOn ESU ∞ f (iSlab (closure I)) := by
  rw [← closure_strict] at hc h ⊢
  exact (patch_strict hI hv).cmOn_bdd ESU.isDFrame hc hf h

lemma criterion_limD (k : ℕ∞) (hI : IsOpen I) (hv : Convex ℝ I)
    (hc : ContinuousOn f (iSlabD (closure I))) (hf : ∀ x ∈ strictD I, CmAt ESU k f x)
    (h : ∀ w : List (Fin 4), w.length ≤ k → ∀ x ∈ iSlabD (closure I),
      ∃ v, Tendsto (Ederivs w f) (𝓝[strictD I] x) (𝓝 v)) :
    CmOn ESU k f (iSlabD (closure I)) := by
  rw [← closure_strictD] at hc h ⊢
  exact (patch_strictD hI hv).cmOn_lim ESU.isDFrame k hc hf h

lemma criterion_bddD [CompleteSpace E] (hI : IsOpen I) (hv : Convex ℝ I)
    (hc : ContinuousOn f (iSlabD (closure I))) (hf : ∀ x ∈ strictD I, CmAt ESU ∞ f x)
    (h : ∀ k, ∀ x ∈ iSlabD (closure I), ∃ C, ∀ᶠ y in 𝓝[strictD I] x, eNorm k f y ≤ C) :
    CmOn ESU ∞ f (iSlabD (closure I)) := by
  rw [← closure_strictD] at hc h ⊢
  exact (patch_strictD hI hv).cmOn_bdd ESU.isDFrame hc hf h

lemma bdd_of_words (l : Filter ESU) (k : ℕ)
    (h : ∀ w : List (Fin 4), ∃ C, ∀ᶠ y in l, ‖Ederivs w f y‖ ≤ C) :
    ∃ C, ∀ᶠ y in l, eNorm k f y ≤ C := by
  choose C hC using h
  obtain ⟨B, hB⟩ := Finite.exists_le (fun w : frameWords k => C w)
  refine ⟨B, ((eventually_all_finset (frameWords k)).mpr (fun w _ => hC w)).mono fun y hy => ?_⟩
  exact frNorm_le_iff.mpr fun w hw =>
    (hy w (mem_frameWords.mpr hw)).trans (hB ⟨w,mem_frameWords.mpr hw⟩)

lemma strict_univ : strict univ = ESU.phys :=
  Set.ext fun _ => and_iff_right trivial

lemma strictD_univ : strictD univ = {q | ESU.z q < 0} :=
  Set.ext fun _ => and_iff_right trivial

lemma iSlab_univ : iSlab univ = ESU.half :=
  Set.ext fun _ => and_iff_right trivial

lemma iSlabD_univ : iSlabD univ = {q | ESU.z q ≤ 0} :=
  Set.ext fun _ => and_iff_right trivial

end SlabLaw
end ADS
end

/-! ## Extension corollaries -/

section
namespace Seeley

variable {F G : Type*} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

@[expose] def lineLinear (t : ℝ) : (ℝ → F) →ₗ[ℝ] F where
  toFun f := line f t
  map_add' f g := by
    unfold line
    split
    · rfl
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    unfold line
    split
    · rfl
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ c _

lemma line_zero (t : ℝ) : line (0 : ℝ → F) t = 0 :=
  (lineLinear t).map_zero

lemma line_map (L : F →ₗ[ℝ] G) (f : ℝ → F) (t : ℝ) :
    line (fun x => L (f x)) t = L (line f t) :=
  extend_map L (fun x : ℝ × ℝ => f x.2) (0,t)

end Seeley
end

namespace ADS

/-! ### Linearity, support and symmetry -/

section

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {a b : ℝ} {f g : ESU → F} {p : ESU}

lemma halfExt_congr_slice (hp : ∀ q, 0 ≤ S3.z q → f (p.1,q) = g (p.1,q)) :
    halfExt f p = halfExt g p := by
  rcases le_or_gt 0 (ESU.z p) with h|h
  · rw [halfExt_half h, halfExt_half h]; exact hp _ h
  · refine Seeley.line_congr (fun t ht => hp _ ?_)
    have hn := Seeley.nonneg_of_mem ht
    rwa [S3.z_latitude _ (show t ∈ Icc (-1) 1 from
      ⟨by linarith, (Seeley.touch_bounds h ht).2.1.trans (by norm_num)⟩)]

lemma halfExt_congr (h : EqOn f g ESU.half) : halfExt f = halfExt g :=
  funext fun _ => halfExt_congr_slice fun _ hq => h hq

lemma halfExt_idem (f : ESU → F) : halfExt (halfExt f) = halfExt f :=
  halfExt_congr fun _ => halfExt_half

lemma halfExt_period {s : ℝ} (hf : ∀ x ∈ ESU.half, f (ESU.shift s x) = f x) (p : ESU) :
    halfExt f (ESU.shift s p) = halfExt f p :=
  congrFun (halfExt_congr (f := f ∘ ESU.shift s) hf) p

lemma halfExt_map_slice (L : ℝ → F →ₗ[ℝ] G) :
    halfExt (fun x => L x.1 (f x)) p = L p.1 (halfExt f p) :=
  Seeley.line_map (L p.1) _ _

lemma halfExt_zero : halfExt (0 : ESU → F) = 0 :=
  funext fun _ => Seeley.line_zero _

lemma halfExt_zero_slice (hp : ∀ q, 0 ≤ S3.z q → f (p.1,q) = 0) : halfExt f p = 0 :=
  (halfExt_congr_slice hp).trans (congrFun halfExt_zero p)

lemma timeExt_congr_slice (hp : b ≤ p.1)
    (h : ∀ s ∈ Icc (b-1/8) b, f (s,p.2) = g (s,p.2)) :
    timeExt b f p = timeExt b g p := by
  refine Seeley.line_congr (fun t ht => h _ ⟨?_,sub_le_self _ (Seeley.nonneg_of_mem ht)⟩)
  rcases lt_or_ge (b-p.1) 0 with hn|hn
  · linarith [(Seeley.touch_bounds hn ht).2.1]
  · rw [Seeley.touch_nonneg hn, mem_singleton_iff] at ht
    linarith

lemma timeExt_map_slice (L : S3 → F →ₗ[ℝ] G) :
    timeExt b (fun x => L x.2 (f x)) p = L p.2 (timeExt b f p) :=
  Seeley.line_map (L p.2) _ _

lemma timeExt_zero : timeExt b (0 : ESU → F) = 0 :=
  funext fun _ => Seeley.line_zero _

lemma timeExt_zero_slice (hp : b ≤ p.1) (h : ∀ s ∈ Icc (b-1/8) b, f (s,p.2) = 0) :
    timeExt b f p = 0 :=
  (timeExt_congr_slice hp h).trans (congrFun timeExt_zero p)

lemma earlyExt_congr_slice (hp : p.1 ≤ a)
    (h : ∀ s ∈ Icc a (a+1/8), f (s,p.2) = g (s,p.2)) :
    earlyExt a f p = earlyExt a g p := by
  refine Seeley.line_congr (fun t ht => h _ ⟨le_add_of_nonneg_right (Seeley.nonneg_of_mem ht), ?_⟩)
  rcases lt_or_ge (p.1-a) 0 with hn|hn
  · linarith [(Seeley.touch_bounds hn ht).2.1]
  · rw [Seeley.touch_nonneg hn, mem_singleton_iff] at ht
    linarith

private lemma linear_of_line (t : ESU → ℝ) (sample : ESU → ℝ → ESU) :
    IsLinearMap ℝ (fun f : ESU → F => fun x => Seeley.line (f ∘ sample x) (t x)) where
  map_add f g :=
    funext fun x => (Seeley.lineLinear (t x)).map_add (f ∘ sample x) (g ∘ sample x)
  map_smul c f :=
    funext fun x => (Seeley.lineLinear (t x)).map_smul c (f ∘ sample x)

lemma halfExt_linear : IsLinearMap ℝ (halfExt (F := F)) :=
  linear_of_line ESU.z (fun p t => (p.1,S3.latitude (S3.foot p.2) t))

lemma timeExt_linear (b : ℝ) : IsLinearMap ℝ (timeExt (F := F) b) :=
  linear_of_line (fun p => b-p.1) (fun p t => (b-t,p.2))

lemma earlyExt_linear (a : ℝ) : IsLinearMap ℝ (earlyExt (F := F) a) :=
  linear_of_line (fun p => p.1-a) (fun p t => (a+t,p.2))

lemma slabExt_linear (a b : ℝ) : IsLinearMap ℝ (slabExt (F := F) a b) :=
  (((earlyExt_linear (F := F) a).mk' _).comp ((timeExt_linear b).mk' _)).isLinear

lemma iSlabExt_linear (a b : ℝ) : IsLinearMap ℝ (iSlabExt (F := F) a b) :=
  (((slabExt_linear (F := F) a b).mk' _).comp (halfExt_linear.mk' _)).isLinear

end

/-! ### Sup bounds -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ESU → F} {k : ℕ} {B : ℝ} {s t : Set ESU}

lemma dSup_iff : DSup k f s B ↔ ∀ x ∈ s, eNorm k f x ≤ B :=
  ⟨fun h _ hx => frNorm_le_iff.mpr fun _ hi => h _ hi _ hx,
    fun h _ hi _ hx => frNorm_le_iff.mp (h _ hx) _ hi⟩

lemma DSup.mono (h : DSup k f s B) (ht : t ⊆ s) : DSup k f t B :=
  fun _ hi _ hx => h _ hi _ (ht hx)

lemma DSup.congr (h : DSup k f s B) (hs : IsOpen s) (hg : EqOn g f s) : DSup k g s B := by
  intro i hi x hx
  rw [Ederivs, frDs_congr _ _ (hg.eventuallyEq_of_mem (hs.mem_nhds hx))]
  exact h i hi x hx

lemma DSup.closure (h : DSup k f s B) (hf : ∀ x ∈ closure s, CmAt ESU k f x) :
    DSup k f (closure s) B :=
  dSup_iff.mpr fun x hx =>
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
    le_of_tendsto ((hf x hx).continuousAt_frNorm ESU.isDFrame).continuousWithinAt
      (eventually_of_mem self_mem_nhdsWithin fun _ hy => dSup_iff.mp h _ hy)

/-- Use the slab sup estimate from bounds only on an open core and
`CmOn` on the closed domain if extending globally. -/
lemma SlabExtension.dSup_le_of_open {C : ℕ → ℝ} {ext : (ESU → F) → ESU → F} {μ ν}
    (h : SlabExtension C ext s univ μ ν)
    (hf : CmOn ESU k f s) (he : EqOn (ext f) f s) (ht : IsOpen t)
    (hts : closure t = s) (hB : 0 ≤ B) (hb : DSup k f t B) :
    DSup k (ext f) univ (C k * B) := by
  subst s
  have cg : Cm ESU k (ext f) := cmOn_univ.mp (h.cmOn (WithTop.coe_le_coe.mpr (le_top (a := (k:ℕ∞)))) hf)
  have hb' := (hb.congr ht (he.mono subset_closure)).closure (fun x _ => cg x)
  exact (h.dSup_le (fun x _ => cg x) hB hb').congr isOpen_univ (h.congr he.symm)

end

variable [HalfTheory]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ESU → F}
  {a b : ℝ} {B : ℝ}

/-! ### Half extension -/

lemma cm_halfExt {k : ℕ∞ω} (hk : k ≤ ∞) (hf : CmOn ESU k f ESU.half) :
    Cm ESU k (halfExt f) := by
  intro p
  have ha : p.1 - 1 < p.1 := by linarith
  have hb : p.1 < p.1 + 1 := by linarith
  exact ((halfExtension (ha.trans hb)).cmOn hk (hf.mono fun _ h => h.2)).cmAt
    (continuous_fst.continuousAt (Icc_mem_nhds ha hb))

lemma dSup_halfExt {k : ℕ} (hf : CmOn ESU k f ESU.half)
    (hB : 0 ≤ B) (hb : DSup k f ESU.phys B) :
    DSup k (halfExt f) univ (extCost k * B) := by
  have cg := cm_halfExt (WithTop.coe_le_coe.mpr (le_top (a := (k:ℕ∞)))) hf
  have he : EqOn (halfExt f) f ESU.phys := fun p hp => halfExt_half (show 0 ≤ ESU.z p from le_of_lt hp)
  have ho : IsOpen ESU.phys := isOpen_lt continuous_const SlabLaw.continuous_z
  have hb' : DSup k (halfExt f) ESU.half B :=
    SlabLaw.closure_phys ▸ (hb.congr ho he).closure (fun x _ => cg x)
  rw [← halfExt_idem f]
  intro i hi p _
  exact (halfExtension (show p.1 < p.1+1 by linarith)).dSup_le
    (fun x _ => cg x) hB (hb'.mono fun _ h => h.2) i hi p ⟨le_rfl,by linarith⟩

/-! ### Through the top -/

/-- Extension in time, from a cylinder unbounded to the past. -/
lemma cm_timeExt {k : ℕ∞ω} (hk : k ≤ ∞) (hf : CmOn ESU k f (Slab (Iic b))) :
    Cm ESU k (timeExt b f) := by
  intro p
  have ha : min p.1 b - 1 + 1/4 ≤ b := by linarith [min_le_right p.1 b]
  exact ((timeExtension ha).cmOn hk (hf.mono fun _ h => h.2)).cmAt
    (continuous_fst.continuousAt
      (Ici_mem_nhds (by linarith [min_le_left p.1 b])))

lemma cmOn_timeExt {k : ℕ∞ω} (hk : k ≤ ∞) (hf : CmOn ESU k f (iSlab (Iic b))) :
    CmOn ESU k (timeExt b f) ESU.half := by
  intro p hp
  have ha : min p.1 b - 1 + 1/4 ≤ b := by linarith [min_le_right p.1 b]
  have ht : min p.1 b - 1 < p.1 := by linarith [min_le_left p.1 b]
  have hg := (timeExtension_i ha).cmOn hk (hf.mono fun _ h => ⟨h.1.2,h.2⟩)
  exact (hg p ⟨ht.le,hp⟩).mono_of_mem_nhdsWithin
    (inter_mem (nhdsWithin_le_nhds (continuous_fst.continuousAt (Ici_mem_nhds ht))) self_mem_nhdsWithin)

lemma cmAt_timeExt {k : ℕ∞ω} (hk : k ≤ ∞)
    (hf : ∀ p ∈ iSlab (Iic b), CmAt ESU k f p) :
    ∀ p ∈ ESU.half, CmAt ESU k (timeExt b f) p := by
  intro p hp
  have ha : min p.1 b - 1 + 1/4 ≤ b := by linarith [min_le_right p.1 b]
  exact (timeExtension_i ha).cmAt hk (fun _ h => hf _ ⟨h.1.2,h.2⟩)
    p ⟨show min p.1 b - 1 ≤ p.1 by linarith [min_le_left p.1 b], hp⟩

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
