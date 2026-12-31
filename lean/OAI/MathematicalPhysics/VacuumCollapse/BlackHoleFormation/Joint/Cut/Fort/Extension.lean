module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.FortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Three tools for extending the far fields

* Mixed regularity by interpolation.
* Seeley reflection on a band: regularity *and stability* across both edges.
* Restoring DN after reflection, by a one-component correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

open SmoothBranching.Far Set Filter
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

/-!
## C¹ with locally half-Hölder first jet
-/
section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {f : E → F} {x : E}

@[expose] public def Half (f : E → F) (x : E) : Prop :=
  ∃ C : ℝ, ∀ᶠ p : E × E in 𝓝 (x, x), ‖f p.1 - f p.2‖ ≤ C * √‖p.1 - p.2‖

theorem Half.pos (h : Half f x) :
    ∃ C > (0 : ℝ), ∀ᶠ p : E × E in 𝓝 (x, x), ‖f p.1 - f p.2‖ ≤ C * √‖p.1 - p.2‖ := by
  obtain ⟨D, h⟩ := h
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right ..), h.mono fun _ hp =>
    hp.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))⟩

theorem Half.congr (h : Half f x) {g} (he : g =ᶠ[𝓝 x] f) : Half g x := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [h, continuousAt_fst.eventually he, continuousAt_snd.eventually he]
    with p hp h₁ h₂
  rwa [h₁, h₂]

theorem Half.prodMk (h : Half f x) {g : E → G} (hg : Half g x) :
    Half (fun x => (f x, g x)) x := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, hg⟩ := hg
  refine ⟨max C D, ?_⟩
  filter_upwards [h, hg] with p hf hg
  rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact max_le_max hf hg

theorem Half.cont (h : Half f x) : ContinuousAt f x := by
  obtain ⟨C, h⟩ := h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((continuousAt_id.prodMk continuousAt_const).eventually h) ?_
  simpa using ((tendsto_id (x := 𝓝 x)).sub_const x).norm.sqrt.const_mul C

theorem Half.ev (h : Half f x) : ∀ᶠ y in 𝓝 x, Half f y := by
  obtain ⟨C, h⟩ := h
  exact ((continuousAt_id.prodMk continuousAt_id).eventually
    h.eventually_nhds).mono fun _ hp => ⟨C, hp⟩

theorem halfId : Half id x := by
  refine ⟨1, ?_⟩
  filter_upwards [((continuousAt_fst.sub continuousAt_snd).norm).eventually
    (gt_mem_nhds (show ‖x-x‖ < 1 by simp))] with p hp
  rw [one_mul]
  exact Real.le_sqrt_of_sq_le (pow_le_of_le_one (norm_nonneg _) hp.le (by decide))

/-- Precomposition; relative form also for a derivative defined only on a half-space. -/
theorem halfPre {g : F → G} {K C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ p : E × E in 𝓝 (x, x), ‖f p.1 - f p.2‖ ≤ K * ‖p.1-p.2‖)
    (h : ∀ᶠ p : E × E in 𝓝 (x, x),
      ‖g (f p.1) - g (f p.2)‖ ≤ C * √‖f p.1-f p.2‖) :
    Half (g ∘ f) x := by
  refine ⟨C * √K, (hf.and h).mono fun p ⟨hf, h⟩ => h.trans ?_⟩
  rw [mul_assoc, ← Real.sqrt_mul' _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) hC

theorem Half.post [NormedSpace ℝ F] [NormedSpace ℝ G]
    (h : Half f x) {g : F → G} (hg : ContDiffAt ℝ 1 g (f x)) :
    Half (g ∘ f) x := by
  obtain ⟨K, s, hs, hg⟩ := hg.exists_lipschitzOnWith
  have hc := h.cont
  obtain ⟨C, h⟩ := h
  refine ⟨K*C, ?_⟩
  filter_upwards [h, continuousAt_fst (hc hs), continuousAt_snd (hc hs)]
    with p hp h₁ h₂
  rw [mul_assoc]
  exact (hg.norm_sub_le h₁ h₂).trans (mul_le_mul_of_nonneg_left hp K.prop)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Half.pre {g : F → G} (hg : Half g (f x)) (hf : ContDiffAt ℝ 1 f x) :
    Half (g ∘ f) x := by
  obtain ⟨K, s, hs, h⟩ := hf.exists_lipschitzOnWith
  obtain ⟨C, hC, hg⟩ := hg.pos
  refine halfPre (K := K) hC.le ?_ (((hf.continuousAt.comp (x := (x, x)) continuousAt_fst).prodMk
    (hf.continuousAt.comp (x := (x, x)) continuousAt_snd)).eventually hg)
  filter_upwards [continuousAt_fst hs, continuousAt_snd hs] with p h₁ h₂
  exact h.norm_sub_le h₁ h₂

public structure Strong (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ 1 f x
  half : Half (fderiv ℝ f) x

theorem strongOf {A : E → E →L[ℝ] F} (h : ∀ᶠ y in 𝓝 x, HasFDerivAt f (A y) y)
    (ha : Half A x) : Strong f x := by
  refine ⟨contDiffAt_one_iff.mpr ⟨A, _, h.and ha.ev, ?_, fun _ hy => hy.1⟩,
    ha.congr (h.mono fun _ hd => hd.fderiv)⟩
  exact fun _ hy => hy.2.cont.continuousWithinAt

public theorem Strong.congr (h : Strong f x) {f'} (he : f' =ᶠ[𝓝 x] f) : Strong f' x :=
  ⟨h.cd.congr_of_eventuallyEq he, h.half.congr he.fderiv⟩

public theorem strongCd (h : ContDiffAt ℝ 2 f x) : Strong f x :=
  ⟨h.of_le (by decide), halfId.post (h.fderiv_right le_rfl)⟩

theorem Strong.der (h : Strong f x) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
  (h.cd.eventually (by decide)).mono fun _ hc => (hc.differentiableAt one_ne_zero).hasFDerivAt

variable [NormedSpace ℝ G]

public theorem Strong.comp {g : F → G} (hg : Strong g (f x)) (h : Strong f x) :
    Strong (g ∘ f) x := by
  refine strongOf ((h.der.and (h.cd.continuousAt.eventually hg.der)).mono
    fun y ⟨h, hg⟩ => hg.comp y h) ?_
  have h' := ((hg.half.pre h.cd).prodMk h.half).post (contDiffAt_fst.clm_comp contDiffAt_snd)
  simpa only [Function.comp_def] using h'

public theorem Strong.prodMk (h : Strong f x) {g : E → G} (hg : Strong g x) :
    Strong (fun x => (f x, g x)) x := by
  refine strongOf ((h.der.and hg.der).mono fun y ⟨h, hg⟩ => h.prodMk hg) ?_
  have h' := (h.half.prodMk hg.half).post
    ((ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ).contDiff.contDiffAt)
  simpa only [Function.comp_def, ContinuousLinearMap.prodL_apply] using h'

end

/-!
## Interpolating across the face

A C¹ function with locally 1/2-Hölder derivative and also uniformly C⁸ along
a direction has a **C¹** directional derivative.
We show the first difference quotients along that direction are Cauchy in C¹.

At scale s→0 we compare directional slopes with steps ≍s³. To compare their
derivatives in any direction w we need slopes of the function a=D_w f. Approximate
a itself by a w-slope with step s⁸, giving error O(s⁴) and hence slope error O(s).
By 1D interpolation at radius s, the approximant has second derivative along the
line O(s⁻²), thus slope variation O(s) too.
-/
section

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {s C : ℝ}

private theorem slopeBound {f : E → F} {x w : E} (hw : ‖w‖ = 1) (hs : 0 < s)
    (h : ∀ y ∈ closedBall x s, DifferentiableAt ℝ f y ∧
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C) :
    dist (s⁻¹ • (f (x+s • w)-f x)) (fderiv ℝ f x w) ≤ C := by
  have he : ‖x+s • w-x‖ = s := by
    rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_of_nonneg hs.le]
  have hb := (convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (h y hy).1) (fun y hy => (h y hy).2)
    (mem_closedBall_self hs.le) (show x+s • w ∈ closedBall x s by
      rw [mem_closedBall, dist_eq_norm, he])
  rw [he, add_sub_cancel_left, map_smul] at hb
  rw [dist_eq_norm, ← mul_le_mul_iff_right₀ hs]
  rw (occs := .pos [1]) [← Real.norm_of_nonneg hs.le]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ hs.ne']
  exact hb.trans_eq (mul_comm _ _)

private def cost (C : ℝ) := Ultra.interpC 8 * (2*C) + 2*C

private theorem cost_nonneg (hc : 0 ≤ C) : 0 ≤ cost C := by
  have := Ultra.interpC_pos 8
  unfold cost
  positivity

private theorem swing {a : ℝ → F} (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 ≤ C)
    (h : ∀ t ∈ closedBall (0 : ℝ) (2*s),
      ContDiffAt ℝ 8 g t ∧ ‖g t‖ ≤ 2*C ∧
      ‖iteratedFDeriv ℝ 8 g t‖ ≤ 2*C / s^8 ∧ dist (a t) (g t) ≤ C*s^4)
    {r : ℝ} (hr : s^3 / 8 ≤ r) (hr' : r ≤ s^3) :
    dist (r⁻¹ • (a r - a 0)) (fderiv ℝ g 0 1) ≤ (16*C + cost C)*s := by
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have rs : r ≤ s := hr'.trans (pow_le_of_le_one hs.le hs' (by decide))
  have hsB := closedBall_subset_closedBall (show r ≤ 2*s by rarith [rs, hs]) (x := (0 : ℝ))
  have d2 t (ht : t ∈ closedBall (0 : ℝ) r) :
      ‖fderiv ℝ (fderiv ℝ g) t‖ ≤ cost C / s^2 := by
    have sub : ball t s ⊆ closedBall (0 : ℝ) (2*s) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall' (by rarith [rs, mem_closedBall.mp ht]))
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine (Ultra.norm_iteratedFDeriv_on_ball hs (fun _ ht => (h _ (sub ht)).2.1)
      (fun _ ht => (h _ (sub ht)).2.2.1)
      (fun _ ht => (h _ (sub ht)).1.contDiffWithinAt) (by decide)).trans_eq ?_
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    rfl
  rw [add_mul]
  have h0 : (0 : ℝ) ∈ closedBall 0 r := mem_closedBall_self rp.le
  refine (dist_triangle _ (r⁻¹ • (g r - g 0)) _).trans (add_le_add ?_ ?_)
  · have ht : r ∈ closedBall (0 : ℝ) r := by simp [abs_of_pos rp]
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr rp.le), inv_mul_le_iff₀ rp]
    refine (dist_sub_sub_le ..).trans ((add_le_add (h _ (hsB ht)).2.2.2
      (h _ (hsB h0)).2.2.2).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
    exact le_of_eq (by ring)
  · rw (occs := .pos [2]) [show r = 0 + r • (1 : ℝ) by simp]
    apply slopeBound norm_one rp
    have cd t ht := (h t (hsB ht)).1
    intro t ht
    refine ⟨(cd t ht).differentiableAt (by decide), ?_⟩
    refine ((convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => ((cd t ht).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      d2 h0 ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (((dist_eq_norm ..).symm.trans_le
      (mem_closedBall.mp ht)).trans hr') (div_nonneg (cost_nonneg hc) (sq_nonneg _))).trans_eq ?_
    field_simp

variable {f : E → F} {x y v : E}

private def lineFn (f : E → F) (v y : E) (t : ℝ) := f (y+t • v)

private structure Data (f : E → F) (v : E) (C : ℝ) (y : E) (t : ℝ) (e : E) : Prop where
  cd : ContDiffAt ℝ 1 f (y+t • v+e)
  bound : ‖fderiv ℝ f (y+t • v+e)‖ ≤ C
  swing : ‖fderiv ℝ f (y+t • v+e) - fderiv ℝ f (y+t • v)‖ ≤ C * √‖e‖
  lineCd : ContDiffAt ℝ 8 (lineFn f v (y+e)) t
  high : ‖iteratedFDeriv ℝ 8 (lineFn f v (y+e)) t‖ ≤ C

private theorem data (h : Strong f x)
    (ht : TendsCAt 8 (𝓝 x) (lineFn f v) (lineFn f v x) 0) :
    ∃ C > 0, ∃ R > 0, ∀ y ∈ ball x R, ∀ t ∈ ball 0 R,
      ∀ e, ‖e‖ < R → Data f v C y t e := by
  obtain ⟨K, hK, hf⟩ := h.half.pos
  obtain ⟨C, hC⟩ := exists_gt (max K (max ‖fderiv ℝ f x‖
    ‖iteratedFDeriv ℝ 8 (lineFn f v x) 0‖))
  simp only [max_lt_iff] at hC
  suffices ∀ᶠ p in 𝓝 (x, (0 : ℝ), (0:E)), Data f v C p.1 p.2.1 p.2.2 by
    obtain ⟨R, hR, hr⟩ := eventually_nhds_iff_ball.mp this
    exact ⟨C, hK.trans hC.1, R, hR, fun y hy t ht e he => hr (y, t, e)
      (max_lt (mem_ball.mp hy) (max_lt (mem_ball.mp ht) (by rwa [dist_zero_right])))⟩
  have h₁ := continuousAt_fst (p := (x, (0 : ℝ), (0:E)))
  have h₂ := (continuousAt_snd (p := (x, (0 : ℝ), (0:E))))
  have hz := (h₁.add (h₂.fst.smul_const v)).tendsto
  have he := hz.add h₂.snd
  have hl := (h₁.add h₂.snd).tendsto.prodMk h₂.fst
  simp only [Pi.add_apply, zero_smul, add_zero] at he hz hl
  filter_upwards [he.eventually (h.cd.eventually (by decide)),
    he.eventually ((h.cd.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds hC.2.1)),
    (he.prodMk_nhds hz).eventually hf, hl.eventually (ht.eventually_contDiffAt le_rfl (by decide)),
    hl.eventually ((ht.tendsto_jet 8 (by decide)).norm.eventually (gt_mem_nhds hC.2.2))]
    with p hcd hb hs hl hh
  refine ⟨hcd, hb.le, hs.trans ?_, hl, hh.le⟩
  dsimp
  rw [add_sub_cancel_left]
  gcongr
  exact hC.1.le

private def Q (v : E) (r : ℝ) (f : E → F) (y : E) :=
  r⁻¹ • (f (y+r • v)-f y)

private theorem step (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 ≤ C)
    (h : ∀ t ∈ closedBall 0 (2*s), ∀ e, ‖e‖ ≤ s^8 → Data f v C y t e) :
    dist (Q v (s^3) (fderiv ℝ f) y) (Q v ((s/2)^3) (fderiv ℝ f) y) ≤
      (2 * (16*C + cost C))*s := by
  rw [dist_eq_norm]
  have := cost_nonneg hc
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  let a (t : ℝ) := fderiv ℝ f (y+t • v) w
  let e : E := s^8 • w
  let g := (s^8)⁻¹ • (lineFn f v (y+e) - lineFn f v y)
  have b {r : ℝ} (hr : s^3/8 ≤ r) (hr' : r ≤ s^3) :
      dist (Q v r (fderiv ℝ f) y w) (fderiv ℝ g 0 1) ≤ (16*C + cost C)*s := by
    have ha0 : a 0 = fderiv ℝ f y w := by simp [a]
    change dist (r⁻¹ • (a r - fderiv ℝ f y w)) _ ≤ _
    rw [← ha0]
    refine swing hs hs' hc (fun t ht => ?_) hr hr'
    have hp := pow_pos hs 8
    have h0 := h t ht 0 ((norm_zero).trans_le hp.le)
    have he := h t ht e (by unfold e; rw [norm_smul, Real.norm_of_nonneg hp.le, hw, mul_one])
    have hb := h0.bound
    have hd := h0.lineCd
    have hh := h0.high
    rw [add_zero] at hb hd hh
    have close : dist (g t) (a t) ≤ C*s^4 := by
      change dist ((s^8)⁻¹ • (f (y+e+t • v)-_)) _ ≤ _
      rw [add_right_comm]
      refine slopeBound hw hp (fun z hz => ?_)
      obtain ⟨u, rfl⟩ : ∃ u, y+t • v+u=z := ⟨_, add_sub_cancel ..⟩
      have hu : ‖u‖ ≤ s^8 := by simpa using hz
      exact ⟨(h t ht u hu).cd.differentiableAt one_ne_zero,
        (h t ht u hu).swing.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_iff.mpr ⟨by positivity, hu.trans_eq (by ring)⟩) hc)⟩
    refine ⟨(he.lineCd.sub hd).const_smul _, ?_, ?_, (dist_comm ..).trans_le close⟩
    · refine (norm_le_norm_add_norm_sub' (g t) (a t)).trans ?_
      have ha : ‖a t‖ ≤ C :=
        ((fderiv ℝ f _).le_opNorm w).trans (by rw [hw, mul_one]; exact hb)
      rw [two_mul, ← dist_eq_norm]
      exact add_le_add ha (close.trans (mul_le_of_le_one_right hc (pow_le_one₀ hs.le hs')))
    · have hd₁ : ContDiffAt ℝ (8 : ℕ) _ t := he.lineCd
      have hds : ContDiffAt ℝ (8 : ℕ) (lineFn f v (y+e) - lineFn f v y) t := hd₁.sub hd
      unfold g
      rw [iteratedFDeriv_const_smul_apply hds, iteratedFDeriv_sub_apply hd₁ hd,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
        ((add_le_add he.high hh).trans_eq (two_mul _).symm)) (inv_nonneg.mpr hp.le)
  have hr : s^3/8 ≤ s^3 := div_le_self (by positivity) (by norm_num)
  rw [sub_apply, ← dist_eq_norm, show (s/2)^3=s^3/8 by ring,
    mul_assoc, two_mul]
  exact (dist_triangle_right ..).trans (add_le_add (b hr le_rfl) (b le_rfl hr))

private theorem limit [CompleteSpace F] {S : Set E} {f : ℕ → E → F}
    {f' : ℕ → E → E →L[ℝ] F} {g : E → F}
    (ho : IsOpen S) (hx : x ∈ S)
    (hf : ∀ y ∈ S, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hd : ∀ n y, y ∈ S → HasFDerivAt (f n) (f' n y) y ∧ ContinuousAt (f' n) y)
    (h : ∀ y ∈ S, ∀ n, dist (f' n y) (f' (n+1) y) ≤ C*(1/2)^n) :
    ContDiffAt ℝ 1 g x := by
  let A y := limUnder atTop fun n => f' n y
  have hr : 1/(2 : ℝ) < 1 := by norm_num
  have ha : TendstoUniformlyOn f' A atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).const_mul C).div_const
      (1-1/2)
    rw [mul_zero, zero_div] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn y hy
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ hr (h y hy)
      (cauchySeq_of_le_geometric _ _ hr (h y hy)).le_nhds_lim n).trans_lt hn
  exact contDiffAt_one_iff.mpr ⟨A, S, ho.mem_nhds hx,
    ha.continuousOn (Frequently.of_forall fun n y hy => (hd n y hy).2.continuousWithinAt),
    fun _ hy => hasFDerivAt_of_tendstoUniformlyOn ho ha (fun n y hy => (hd n y hy).1) hf hy⟩

public theorem mixed [CompleteSpace F] (h : Strong f x)
    (ht : TendsCAt 8 (𝓝 x) (fun y (t : ℝ) => f (y+t • v)) (fun t => f (x+t • v)) 0) :
    ContDiffAt ℝ 1 (fun y => fderiv ℝ f y v) x := by
  obtain ⟨C, hC, R, hR, hdata⟩ := data h ht
  obtain ⟨b, hb, hb'⟩ := exists_between (show 0 < min 1 (R/2) by positivity)
  obtain ⟨hb1, hbR⟩ := lt_min_iff.mp hb'
  let s (n : ℕ) := b*(1/2)^n
  have hp n : 0 < s n := by unfold s; positivity
  have hsb n : s n ≤ b := mul_le_of_le_one_right hb.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hpow n {k : ℕ} (hk : k ≠ 0) : s n ^ k < R :=
    (pow_le_of_le_one (hp n).le ((hsb n).trans hb1.le) hk).trans_lt
      ((hsb n).trans_lt (by rarith [hbR, hR]))
  have cd y hy r hr := (hdata y hy r hr 0 ((norm_zero).trans_lt hR)).cd
  simp only [add_zero] at cd
  have cd0 y (hy : y ∈ ball x R) : ContDiffAt ℝ 1 f y :=
    by simpa using cd y hy 0 (mem_ball_self hR)
  refine limit (C := 2 * (16*C + cost C) * b) (f := fun n => Q v (s n^3) f)
    (f' := fun n => Q v (s n^3) (fderiv ℝ f)) isOpen_ball (mem_ball_self hR) ?_ ?_ ?_
  · have ht : Tendsto (fun n => s n^3) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => pow_ne_zero _ (hp n).ne'⟩
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (show 1/(2 : ℝ) < 1 by norm_num)
      simpa [s] using (ht.const_mul b).pow 3
    intro y hy
    exact (((cd0 y hy).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp ht
  · intro n y hy
    have ha := cd y hy (s n^3) (by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (pow_nonneg (hp n).le _)]
      exact hpow n (by decide))
    have hd : HasFDerivAt (fun y => f (y + s n^3 • v)) _ y :=
      ((ha.differentiableAt one_ne_zero).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const (s n^3 • v)))
    exact ⟨(hd.sub ((cd0 y hy).differentiableAt one_ne_zero).hasFDerivAt).const_smul _,
      (((ha.continuousAt_fderiv one_ne_zero).comp (f := fun y => y+s n^3 • v) (x := y)
        (continuousAt_id.add_const _)).sub
        ((cd0 y hy).continuousAt_fderiv one_ne_zero)).const_smul (s n^3)⁻¹⟩
  · intro y hy n
    rw [show s (n+1) = s n/2 by unfold s; ring, mul_assoc _ b]
    exact step (hp n) ((hsb n).trans hb1.le) hC.le (fun t ht e he =>
      hdata y hy t (closedBall_subset_ball (by rarith [hsb n, hbR]) ht)
        e (he.trans_lt (hpow n (by decide))))

end

/-!
## A two-edge Seeley reflection

Write the extension as a fixed weighted sum sampling only inside. The sample
coordinates are continuous (even Lipschitz), but kink at the edges. Because of
two vanishing moments, up to two derivatives may be computed **as though** the
sample coordinates always had their "outer" (affine) derivatives. This form is
also convenient to prove convergence across the join at the gate.
-/
section

@[expose] public section

/-- Offset outside the interval. -/
def gap (G r : ℝ) := min r 0 + max (r-G) 0

/-- Displacements relative to the identity (so the three slopes are −1, −2, −3). -/
def k : Fin 3 → ℝ := ![-2, -3, -4]
def coeff : Fin 3 → ℝ := ![6, -8, 3]

def fold (G : ℝ) (i : Fin 3) (r : ℝ) := r + gap G r * k i
def sample (G : ℝ) (i : Fin 3) (x : V 4) := tx (fold G i (x 0)) (sp x)

end

open Asymptotics

variable {G r : ℝ} {x : V 4}

private def e : V 4 := tx 1 0

private def coord : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private def tilt (i : Fin 3) : ℝ →L[ℝ] V 4 :=
  k i • (ContinuousLinearMap.id ℝ ℝ).smulRight e

private def slope (i : Fin 3) : V 4 →L[ℝ] V 4 :=
  .id ℝ _ + (tilt i).comp coord

private theorem sample_eq (G) (i) (x) :
    sample G i x = x + tilt i (gap G (x 0)) := by
  change tx _ _ = x + k i • gap G (x 0) • tx 1 0
  rw [smul_smul, mul_comm, ← tx_smul, mul_one, smul_zero]
  simpa [fold] using tx_add (x 0) (gap G (x 0) * k i) (sp x) 0

private theorem gapLip (G : ℝ) : ∃ K, LipschitzWith K (gap G) :=
  ⟨_, (LipschitzWith.id.min (.const _)).add
    ((LipschitzWith.id.sub (.const G)).max (.const _))⟩

private theorem lip (G) (i) : ∃ K, LipschitzWith K (sample G i) := by
  rw [funext (sample_eq G i)]
  exact ⟨_, LipschitzWith.id.add ((tilt i).lipschitzWith.comp
    ((gapLip G).choose_spec.comp coord.lipschitzWith))⟩

public theorem cont_sample (G) (i) : Continuous (sample G i) :=
  (lip G i).choose_spec.continuous

public theorem cont_fold (G) (i) : Continuous (fold G i) :=
  continuous_id.add ((gapLip G).choose_spec.continuous.mul_const _)

private theorem gap_neg (hG : 0 < G) (hr : r < 0) : gap G r = r := by
  rw [gap, min_eq_left hr.le, max_eq_right (by rarith [hG, hr]), add_zero]

private theorem gap_pos (hG : 0 < G) (hr : G < r) : gap G r = r-G := by
  rw [gap, min_eq_right (hG.trans hr).le, max_eq_left (by rarith [hr]), zero_add]

public theorem fold_mid (hr : r ∈ Icc 0 G) (i : Fin 3) : fold G i r = r := by
  rw [fold, gap, min_eq_right hr.1, max_eq_right (sub_nonpos.mpr hr.2), zero_add, zero_mul, add_zero]

public theorem sample_mid (hx : x 0 ∈ Icc 0 G) (i : Fin 3) : sample G i x = x := by
  rw [sample, fold_mid hx, tx_sp]

private theorem gap_ev (hG : 0 < G) (hx : x 0 ∉ Icc 0 G) :
    ∀ᶠ y in 𝓝 x, gap G (y 0) - gap G (x 0) = y 0 - x 0 := by
  rcases lt_or_ge (x 0) 0 with h|h
  · filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [gap_neg hG hy, gap_neg hG h]
  have h : G < x 0 := lt_of_not_ge fun h' => hx ⟨h, h'⟩
  filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [gap_pos hG hy, gap_pos hG h]
  ring

public theorem fold_bounds (hG : 0 < G) (hr : r ∈ Ioo (-G/4) (G+G/4)) (i : Fin 3) :
    fold G i r ∈ Icc 0 G ∧ (r ≠ 0 → 0 < fold G i r) := by
  rcases lt_or_ge r 0 with h|h
  · rw [fold, gap_neg hG h]
    fin_cases i <;> simp [k] <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> rarith [hr.1, h]
  rcases le_or_gt r G with h'|h'
  · rw [fold_mid ⟨h, h'⟩]
    exact ⟨⟨h, h'⟩, fun hn => lt_of_le_of_ne h (Ne.symm hn)⟩
  rw [fold, gap_pos hG h']
  fin_cases i <;> simp [k] <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> rarith [hr.2, h']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coeff_reproduce (m : E) : ∑ i, coeff i • m = m := by
  rw [← Finset.sum_smul]
  rw [show ∑ i, coeff i = 1 by norm_num [Fin.sum_univ_succ, coeff], one_smul]

public theorem extend_sum (hG : 0 < G) (m) (x : V 4) :
    extend G m x = ∑ i, coeff i • m (sample G i x) := by
  have he {a} (hg : gap G (x 0) = x 0-a) :
      reflect a m x = ∑ i, coeff i • m (sample G i x) := by
    have e i : sample G i x = point a (1+k i) x := by
      rw [sample, point, fold, hg, show x 0 + (x 0-a)*k i = a+(1+k i)*(x 0-a) by ring]
    simp_rw [e]
    norm_num [reflect, k, Fin.sum_univ_succ, coeff, sub_eq_add_neg, add_assoc]
  unfold extend
  split
  · exact he ((gap_neg hG ‹_›).trans (sub_zero _).symm)
  split
  · exact he (gap_pos hG ‹_›)
  · rename_i h h'
    simp_rw [sample_mid ⟨le_of_not_gt h, le_of_not_gt h'⟩, coeff_reproduce]

local notation "Weights" E:max => Fin 3 → E →L[ℝ] E
local notation "D " E:max => V 4 →L[ℝ] E

private def mix (G : ℝ) (w : Weights E) (f : V 4 → E) (x : V 4) :=
  ∑ i, w i (f (sample G i x))

private def nextW (w : Weights E) : Weights (D E) := fun i =>
  (ContinuousLinearMap.compL ℝ _ _ _ (w i)).comp
    ((ContinuousLinearMap.compL ℝ _ _ _).flip (slope i))

private def kills (w : Weights E) (n : ℕ := 1) : Prop :=
  ∀ v, ∑ i, (k i)^n • w i v = 0

variable {w : Weights E} {f : V 4 → E} {f' : V 4 → D E}

private theorem next_eval (w : Weights E) (i) (L : D E) (v) :
    nextW w i L v = w i (L (slope i v)) := rfl

private theorem kills_next (h : kills w) (h₂ : kills w 2) : kills (nextW w) := by
  intro L
  ext v
  simp only [sum_apply, smul_apply, next_eval,
    zero_apply]
  change ∑ i, (k i)^1 • w i (L (v + k i • (v 0) • e)) = 0
  simp_rw [map_add, smul_add, Finset.sum_add_distrib, h (L v), zero_add]
  simpa only [map_smul, smul_smul, sq, pow_one, mul_assoc] using h₂ (L (v 0 • e))

private theorem cancellation (hG : 0 < G) (h : kills w) (f' : V 4 → D E) (x) :
    ∀ᶠ y in 𝓝 x, ∑ i, w i (f' (sample G i x) (sample G i y - sample G i x))
      = mix G (nextW w) f' x (y-x) := by
  let δ (y : V 4) := gap G (y 0) - gap G (x 0) - (y 0 - x 0)
  have e y i : sample G i y - sample G i x = slope i (y-x) + k i • δ y • Fort.e := by
    rw [sample_eq, sample_eq]
    change _ = (y-x + tilt i (y 0 - x 0)) + tilt i (δ y)
    unfold δ
    simp only [map_sub]
    abel
  suffices ∀ᶠ y in 𝓝 x, ∑ i, w i (f' (sample G i x) (k i • δ y • Fort.e)) = 0 by
    filter_upwards [this] with y hy
    simp only [e, map_add, Finset.sum_add_distrib, hy, add_zero, mix, sum_apply, next_eval]
  by_cases hx : x 0 ∈ Icc 0 G
  · refine .of_forall fun y => ?_
    simpa only [sample_mid hx, map_smul, pow_one] using h (f' x (δ y • Fort.e))
  filter_upwards [gap_ev hG hx] with y hy
  simp [δ, hy]

private theorem derivative (hG : 0 < G) (h : kills w) {S : Set (V 4)}
    (hf : ∀ i, HasFDerivWithinAt f (f' (sample G i x)) S (sample G i x))
    (hm : ∀ i, ∀ᶠ y in 𝓝 x, sample G i y ∈ S) :
    HasFDerivAt (mix G w f) (mix G (nextW w) f' x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  let rem i y :=
    w i (f (sample G i y)) - w i (f (sample G i x)) -
      w i (f' (sample G i x) (sample G i y - sample G i x))
  have little i : rem i =o[𝓝 x] fun y => y-x := by
    have hc := tendsto_nhdsWithin_iff.mpr
      ⟨(cont_sample G i).continuousAt.tendsto, hm i⟩
    refine ((hasFDerivWithinAt_iff_isLittleO.mp
      ((w i).hasFDerivAt.comp_hasFDerivWithinAt _ (hf i))).comp_tendsto hc).trans_isBigO ?_
    exact isBigO_iff.mpr ⟨_, .of_forall fun y => (lip G i).choose_spec.norm_sub_le y x⟩
  refine (IsLittleO.fun_sum (s := Finset.univ) (fun i _ => little i)).congr' ?_ .rfl
  filter_upwards [cancellation hG h f' x] with y hy
  simp only [rem, Finset.sum_sub_distrib, hy]
  rfl

private def W : Weights E := fun i => coeff i • ContinuousLinearMap.id ℝ E

private theorem kills_W {n : ℕ} (hn : n=1 ∨ n=2) : kills (W (E := E)) n := by
  intro v
  change ∑ i, (k i)^n • coeff i • v = 0
  simp_rw [smul_smul, ← Finset.sum_smul]
  rcases hn with rfl|rfl <;> norm_num [Fin.sum_univ_succ, k, coeff]

omit [NormedSpace ℝ E] in
private theorem half_sum (F : Fin 3 → V 4 → E) (h : ∀ i, Half (F i) x) :
    Half (fun x => ∑ i, F i x) x := by
  choose C hc using h
  refine ⟨∑ i, C i, (eventually_all.mpr hc).mono fun p hp => ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => hp i))

private theorem strong_mix (hG : 0 < G) {S : Set (V 4)}
    (hf : ∀ y ∈ S, HasFDerivWithinAt f (f' y) S y)
    (hc : ∃ C, ∀ y ∈ S, ∀ z ∈ S, ‖f' y - f' z‖ ≤ C * √‖y-z‖)
    (hm : ∀ i, ∀ᶠ y in 𝓝 x, sample G i y ∈ S) :
    Strong (mix G W f) x := by
  obtain ⟨C, hc⟩ := hc
  refine strongOf (A := mix G (nextW W) f') ?_ ?_
  · filter_upwards [(eventually_all.mpr hm).eventually_nhds] with y hy
    exact derivative hG (kills_W (.inl rfl)) (fun i => hf _ (hy.self_of_nhds i))
      (eventually_all.mp hy)
  · refine half_sum _ fun i => ?_
    have h : Half (f' ∘ sample G i) x := by
      refine halfPre (le_max_left 0 C) (.of_forall fun p =>
        (lip G i).choose_spec.norm_sub_le p.1 p.2) ?_
      filter_upwards [continuousAt_fst.eventually (hm i),
        continuousAt_snd.eventually (hm i)] with p h₁ h₂
      exact (hc _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_right
        (le_max_right ..) (Real.sqrt_nonneg _))
    exact h.post (nextW W i).contDiff.contDiffAt

variable {ι : Type*} {l : Filter ι} {g : ι → V 4 → E} {n : ℕ}

private def here (n : ℕ) (G : ℝ) (f : V 4 → E) (x : V 4) :=
  ∀ i, ContDiffAt ℝ n f (sample G i x)

private def samples (n : ℕ) (G : ℝ) (l : Filter ι) (g : ι → V 4 → E) (f : V 4 → E) (x : V 4) :=
  ∀ i, TendsJet n (l ×ˢ 𝓝 x) (fun p => g p.1) (fun p => sample G i p.2) f (sample G i x)

private theorem samples.ev (h : samples n G l g f x) :
    ∀ᶠ p in l ×ˢ 𝓝 x, here n G (g p.1) p.2 :=
  eventually_all.mpr fun i => (h i).eventually_cd

private theorem samples.ev₀ (h : samples n G l g f x) :
    ∀ᶠ y in 𝓝 x, here n G f y :=
  eventually_all.mpr fun i => (cont_sample G i).continuousAt.eventually
    ((h i).cd.eventually (by simp))

private theorem samples.tendsto (h : samples n G l g f x) (w : Weights E) :
    Tendsto (fun p => mix G w (g p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 (mix G w f x)) :=
  tendsto_finsetSum _ fun i _ => (w i).continuous.continuousAt.tendsto.comp (h i).tendsto

private theorem here.cont (h : here n G f x) (w : Weights E) :
    ContinuousAt (mix G w f) x := by
  unfold mix
  exact tendsto_finsetSum _ fun i _ => (w i).continuous.continuousAt.tendsto.comp
    ((h i).continuousAt.tendsto.comp (cont_sample G i).continuousAt)

private theorem here.der (h : here (n+1) G f x) (hG : 0 < G) (hw : kills w) :
    HasFDerivAt (mix G w f) (mix G (nextW w) (fderiv ℝ f) x) x :=
  derivative hG hw
    (fun i => ((h i).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun _ => .of_forall fun _ => mem_univ _)

private theorem zero (w : Weights E) (h : samples 0 G l g f x) :
    TendsCAt (0 : ℕ) l (fun i => mix G w (g i)) (mix G w f) x := by
  rw [Nat.cast_zero]
  exact .zero (h.tendsto w) (h.ev.mono fun _ hp => hp.cont w) (h.ev₀.mono fun _ hp => hp.cont w)

private theorem succ (hG : 0 < G) (hw : kills w) (h : samples (n+1) G l g f x)
    (next : samples n G l (fun i => fderiv ℝ (g i)) (fderiv ℝ f) x →
      TendsCAt n l (fun i => mix G (nextW w) (fderiv ℝ (g i)))
        (mix G (nextW w) (fderiv ℝ f)) x) :
    TendsCAt (n+1:ℕ) l (fun i => mix G w (g i)) (mix G w f) x := by
  rw [Nat.cast_add, Nat.cast_one]
  exact .succ_of_hasFDerivAt (h.tendsto w)
    (h.ev.mono fun _ hp => hp.der hG hw) (h.ev₀.mono fun _ hp => hp.der hG hw)
    (next fun i => (h i).fderiv_right le_rfl)

private theorem two (hG : 0 < G) (h : samples 2 G l g f x) :
    TendsCAt (2:ℕ) l (fun i => mix G W (g i)) (mix G W f) x := by
  have hw : kills (W (E := E)) := kills_W (.inl rfl)
  exact succ hG hw h (fun h => succ hG (kills_next hw (kills_W (.inr rfl))) h (zero _))

local notation "MatFn" => (V 4 → Mat 4 4)
variable {m : MatFn}

private theorem extend_mix (hG : 0 < G) : extend G = mix G W := by
  funext m x
  rw [extend_sum hG]
  rfl

public theorem tendsExtend2 (hG : 0 < G) {g : ι → MatFn}
    (h : ∀ i, TendsJet 2 (l ×ˢ 𝓝 x) (fun p => g p.1)
      (fun p => sample G i p.2) m (sample G i x)) :
    TendsCAt 2 l (fun n => extend G (g n)) (extend G m) x := by
  rw [extend_mix hG]
  simpa only [Nat.cast_ofNat] using two hG h

public theorem cdExtend2 (hG : 0 < G) (h : ∀ i, ContDiffAt ℝ 2 m (sample G i x)) :
    ContDiffAt ℝ 2 (extend G m) x := by
  have h' : ∀ i, ContDiffAt ℝ (2:ℕ) m (sample G i x) := by simpa only [Nat.cast_ofNat]
  exact (tendsExtend2 (l := pure ()) (g := fun _ => m) hG
    (fun i => (h' i).tendsJet ((cont_sample G i).continuousAt.tendsto.comp tendsto_snd))).contDiffAt

public theorem strongExtend (hG : 0 < G) {S : Set (V 4)} {A : V 4 → D (Mat 4 4)}
    (hm : ∀ y ∈ S, HasFDerivWithinAt m (A y) S y)
    (hc : ∃ C, ∀ y ∈ S, ∀ z ∈ S, ‖A y - A z‖ ≤ C * √‖y-z‖)
    (hs : ∀ i, ∀ᶠ y in 𝓝 x, sample G i y ∈ S) :
    Strong (extend G m) x := by
  rw [extend_mix hG]
  exact strong_mix hG hm hc hs

end

/-!
## Restoring the double-null gauge
-/
section

variable {x : V 4} {m : Mat 4 4}

public theorem project_dn (h : DN m x) : project x m = m := by
  rw [project, h.null_y, zero_div, zero_smul, add_zero]

/-- Projection behaves well. Only needed in a neighborhood of core DN values. -/
public structure Can (x : V 4) (m : Mat 4 4) : Prop where
  cd : ContDiffAt ℝ 8 (fun p => project p.1 p.2) (x, m)
  fix {G : ℝ} : 0 < G → ∀ f, m = extend G f x →
    (∀ i, DN (f (sample G i x)) (sample G i x)) → DN (project x m) x

private theorem algebra (hx : sp x ≠ 0) (hp : 0 < bil m⁻¹ (dt x) (dy x))
    (hm : Lorentz m) (hl : Lorentz (project x m))
    {F : ℝ} (h : ∀ v, bil m (Pi.single 0 1) v = F * (dt x ⬝ᵥ v)) :
    DN (project x m) x := by
  -- Nullity of dt for the unprojected matrix.
  have hz : bil m⁻¹ (dt x) (dt x) = 0 := by
    have e a : a 0 = F * bil m⁻¹ (dt x) a := by
      have hi := h (m⁻¹ *ᵥ a)
      rw [hm.bil_raise_right, dotProduct_single_one] at hi
      exact hi
    have hF := e (dy x)
    rw [dy_zero hx] at hF
    have hn : F ≠ 0 := left_ne_zero_of_mul ((Real.exp_pos _).trans_eq hF).ne'
    exact (mul_eq_zero.mp ((e (dt x)).symm.trans (dt_zero hx))).resolve_left hn

  -- Rank-one correction of inverse.
  let n := project x m
  let q := bil m⁻¹ (dy x) (dy x) / bil m⁻¹ (dt x) (dy x)^2
  have e a b : bil n⁻¹ a b =
      bil m⁻¹ a b - q * (bil m⁻¹ (dt x) a * bil n⁻¹ (dt x) b) := by
    have E u v : bil n u v = bil m u v + q * ((dt x ⬝ᵥ u) * (dt x ⬝ᵥ v)) := by
      unfold n project q
      rw [add_bil, smul_bil, bil_vecMulVec]
    have hi := E (m⁻¹ *ᵥ a) (n⁻¹ *ᵥ b)
    have hl : Lorentz n := hl
    rw [hm.bil_raise_left, hl.bil_raise_right] at hi
    rw [hm.inv.bil_comm a b]
    exact eq_sub_of_add_eq hi.symm
  have et a : bil n⁻¹ (dt x) a = bil m⁻¹ (dt x) a := by
    rw [e, hz, zero_mul, mul_zero, sub_zero]
  refine ⟨hl, hx, (et _).trans hz, ?_, hp.trans_eq (et _).symm, ?_⟩
  · change bil n⁻¹ _ _ = _
    rw [e, et, ← sq]
    unfold q
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'), sub_self]
  · rw [← bil_single (project x m), project, add_bil, h, smul_bil, bil_vecMulVec, dotProduct_single_one, dt_zero hx]
    simp

public theorem can_dn (h : DN m x) :
    ∀ᶠ p in 𝓝 (x, m), Can p.1 p.2 := by
  have ht : ContDiffAt ℝ 8 (fun p => dt p.1) (x, m) :=
    (contDiffAt_dt h.sp_ne).comp (x, m) (f := Prod.fst) contDiffAt_fst
  have hy : ContDiffAt ℝ 8 (fun p => dy p.1) (x, m) :=
    (contDiffAt_dy h.sp_ne).comp (x, m) (f := Prod.fst) contDiffAt_fst
  have hi : ContDiffAt ℝ 8 (fun p => p.2⁻¹) (x, m) :=
    contDiffAt_snd.matrix_inv h.toLorentz.det_ne
  have ha := hi.bil ht hy
  have cd : ContDiffAt ℝ 8 (fun p => project p.1 p.2) (x, m) :=
    contDiffAt_snd.add (((hi.bil hy hy).div (ha.pow 2) (pow_ne_zero _ h.pos.ne')).smul
      (contDiffAt_matrix.mpr fun i j =>
        (contDiffAt_pi.mp ht i).mul (contDiffAt_pi.mp ht j)))
  have hd : Tendsto (fun p => project p.1 p.2) (𝓝 (x, m)) (𝓝 m) := by
    simpa only [project_dn h] using cd.continuousAt.tendsto
  filter_upwards [cd.eventually (by decide),
    ha.continuousAt.eventually (lt_mem_nhds h.pos),
    continuousAt_snd.eventually h.toLorentz.eventually_symm,
    hd.eventually h.toLorentz.eventually_symm] with ⟨y, n⟩ hc hp hm hl
  refine ⟨hc, fun {G} hG f he hdn => ?_⟩
  dsimp only at hp hm hl he hdn ⊢
  rw [extend_sum hG] at he
  have hs : n.IsSymm := by
    rw [he, Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ => (hdn i).isSymm.smul _
  have hs' : (project y n).IsSymm := hs.add (Matrix.IsSymm.smul
    (Matrix.transpose_vecMulVec ..) _)
  have hy : sp y ≠ 0 := by simpa [sample] using (hdn 0).sp_ne
  refine algebra (F := ∑ i, coeff i * lapse (f (sample G i y)) (sample G i y))
    hy hp (hm hs) (hl hs') (fun v => ?_)
  rw [he, sum_bil, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_bil, (hdn i).bil_Y, dt_dot (hdn i).sp_ne, dt_dot hy, sample, sp_tx, mul_assoc]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort
