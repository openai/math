module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGeometryPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local calculus and AP model tensor for the ideal ingress (VI §JC2)

The proof of `IdealAPI` will use several different coordinate charts.
We always use charts on *neighborhoods* (even at boundaries), and
focus especially on equalities of germs. Here we include some general
calculus and introduce the exact AP tensor of the static end, to be
related to the static double-null charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Chart calculus
-/

section
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-- A chart germ, including its regularity on a neighborhood. -/
structure Chart (k : ℕ∞ω) (f : V 4 → V 4) (p : V 4) : Prop where
  one : 1 ≤ k
  cds : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f q
  det : (jacmat f p).det ≠ 0

variable {f g : V 4 → V 4} {p : V 4} {k : ℕ∞ω}

namespace Chart

lemma cd (h : Chart k f p) : ContDiffAt ℝ k f p := h.cds.self_of_nhds

lemma cont (h : Chart k f p) : ContinuousAt f p := h.cd.continuousAt

lemma nz (h : Chart k f p) : k ≠ 0 := (zero_lt_one.trans_le h.one).ne'

lemma diff (h : Chart k f p) : DifferentiableAt ℝ f p :=
  h.cd.differentiableAt h.nz

lemma invertible (h : Chart k f p) : (fderiv ℝ f p).IsInvertible := fderiv_inv h.det

lemma map_nhds (h : Chart k f p) : map f (𝓝 p) = 𝓝 (f p) :=
  map_of_inv (h.cd.of_le h.one) h.invertible

lemma transfer (h : Chart k f p) {P : V 4 → Prop} (hp : ∀ᶠ q in 𝓝 p, P (f q)) :
    ∀ᶠ q in 𝓝 (f p), P q := by
  rwa [← h.map_nhds, eventually_map]

lemma congr (h : Chart k f p) (he : g =ᶠ[𝓝 p] f) : Chart k g p := by
  refine ⟨h.one, ?_, he.jacmat_eq.symm ▸ h.det⟩
  filter_upwards [h.cds, he.eventuallyEq_nhds] with _ hx he'
  exact hx.congr_of_eventuallyEq he'

lemma ev (h : Chart k f p) : ∀ᶠ x in 𝓝 p, Chart k f x := by
  have hJ := (h.cd.jacmat (r := 0) (by simpa using h.one)).continuousAt
  filter_upwards [h.cds.eventually_nhds, hJ.matrix_det.eventually_ne h.det]
  exact fun _ hx => Chart.mk h.one hx

lemma mono (h : Chart k f p) {l} (h1 : 1 ≤ l) (hle : l ≤ k) : Chart l f p :=
  ⟨h1, h.cds.mono fun _ hx => hx.of_le hle, h.det⟩

lemma comp (hg : Chart k g (f p)) (hf : Chart k f p) : Chart k (g ∘ f) p := by
  refine ⟨hf.one, ?_, ?_⟩
  · filter_upwards [hf.cds, hf.cont.eventually hg.cds]
    exact fun _ hx hy => hy.comp _ hx
  · rw [jacmat_comp hg.diff hf.diff, Matrix.det_mul]
    exact mul_ne_zero hg.det hf.det

lemma deriv (h : Chart k f p) :
    ∃ L : V 4 ≃L[ℝ] V 4, HasFDerivAt f (L : V 4 →L[ℝ] V 4) p := by
  obtain ⟨L, e⟩ := h.invertible
  exact ⟨L, e.symm ▸ h.diff.hasFDerivAt⟩

lemma cd_inverse (h : Chart k f p) (he : g ∘ f =ᶠ[𝓝 p] id) : ContDiffAt ℝ k g (f p) := by
  obtain ⟨L, hL⟩ := h.deriv
  have hs := h.cd.hasStrictFDerivAt' hL h.nz
  exact (h.cd.to_localInverse hL h.nz).congr_of_eventuallyEq (hs.localInverse_unique he)

lemma inverse (h : Chart k f p) (he : g ∘ f =ᶠ[𝓝 p] id) : Chart k g (f p) := by
  refine ⟨h.one, h.transfer ?_, ?_⟩
  · filter_upwards [h.ev, he.eventuallyEq_nhds]
    exact fun _ hx he' => hx.cd_inverse he'
  · have hj := he.jacmat_eq
    rw [jacmat_comp ((h.cd_inverse he).differentiableAt h.nz) h.diff, jacmat_id] at hj
    exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, hj, Matrix.det_one]; exact one_ne_zero)

lemma right (h : Chart k f p) (he : g ∘ f =ᶠ[𝓝 p] id) :
    f ∘ g =ᶠ[𝓝 (f p)] id :=
  h.transfer (he.mono fun _ he' => congrArg f he')

lemma local_inj (h : Chart k f p) : ∃ s ∈ 𝓝 p, InjOn f s := by
  obtain ⟨L, hL⟩ := h.deriv
  have hs := h.cd.hasStrictFDerivAt' hL h.nz
  let F := hs.toOpenPartialHomeomorph f
  exact ⟨_, F.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source, F.injOn⟩

/-- Along a compact where a chart is injective we get a single germ inverse. -/
lemma cover {K : Set (V 4)} (hc : IsCompact K) (hi : InjOn f K) (hf : ∀ x ∈ K, Chart k f x) :
    ∃ g, ∀ x ∈ K, g ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨s, hs, hs'⟩ := eventually_injOn_of_locally (l := pure ()) (f := fun _ => f) hc hi
    (fun x hx => (hf x hx).cont.tendsto.comp tendsto_snd)
    (fun x hx => (hf x hx).local_inj.imp fun _ h => ⟨h.1, Eventually.of_forall fun _ => h.2⟩)
  have hi' : InjOn f s := hs'
  exact ⟨Function.invFunOn f s, fun x hx =>
    (eventually_mem_set.mpr (nhds_le_nhdsSet hx hs)).mono fun _ hy => hi'.leftInvOn_invFunOn hy⟩

end Chart

open SmoothBranching.Coord

lemma bil_pull {n m : ℕ} (f : V m → V n) (G : V n → Mat n n) (x u v : V m) :
    bil (pullback f G x) u v = bil (G (f x)) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  rw [bil_pullback, jacmat_mulVec, jacmat_mulVec]

lemma pull_eq {n m : ℕ} {G H : V n → Mat n n} {f : V m → V n} {x}
    (he : G (f x) = H (f x)) : pullback f G x = pullback f H x := by
  simp only [pullback, he]

lemma pull_scaled {n m : ℕ} {G H : V n → Mat n n} {f : V m → V n} {x} {c : ℝ}
    (he : G (f x) = c • H (f x)) : pullback f G x = c • pullback f H x := by
  simp [pullback, he, pull]

variable {G H : V 4 → Mat 4 4}

lemma det_pull :
    (pullback f G p).det ≠ 0 ↔ (jacmat f p).det ≠ 0 ∧ (G (f p)).det ≠ 0 := by
  simp only [pullback, pull, Matrix.det_mul, Matrix.det_transpose, mul_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h, h.left⟩⟩

lemma Chart.pull_left (h : Chart k f p) (he : g ∘ f =ᶠ[𝓝 p] id) :
    pullback f (pullback g G) p = G p := by
  rw [← pullback_comp (h.inverse he).diff h.diff,
    (pullback_congr he G).eq_of_nhds, pullback_id]

lemma Chart.pull_scaled_right (h : Chart k f p) (he : g ∘ f =ᶠ[𝓝 p] id) {c : ℝ}
    (hx : pullback f G p = c • H p) : G (f p) = c • pullback g H (f p) := by
  rw [← (h.inverse he).pull_left (G := G) (h.right he)]
  exact pull_scaled (by rwa [show g (f p) = p from he.eq_of_nhds])

/-- Regular metric with vanishing Ricci curvature at a point. -/
structure RicFlat (k : ℕ∞ω) (G : V 4 → Mat 4 4) (p : V 4) : Prop where
  metric : IsMetricAt k G p
  ricci : Coord.ricci G p = 0

lemma RicFlat.smul (h : RicFlat k G p) {c : ℝ} (hc : c ≠ 0) : RicFlat k (c • G) p :=
  ⟨h.metric.smul hc, by rw [ricci_smul hc, h.ricci]⟩

lemma RicFlat.pull [CurvatureAPI] (h : RicFlat k G (f p)) (hk : 2 ≤ k)
    (hf : Chart (k + 1) f p) : RicFlat k (pullback f G) p := by
  refine ⟨h.metric.pullback hf.cd hf.det, ?_⟩
  rw [(h.metric.of_le hk).ricci_pullback
    (hf.cd.of_le (show 2 + 1 ≤ k + 1 from add_le_add_left hk _)) hf.det]
  simp [pullback, h.ricci, SmoothBranching.pull]

section
variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

lemma eval_chain {f : E → F} {g : F → G'} {h : E → G'} {p}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p)
    (he : g ∘ f =ᶠ[𝓝 p] h) (v : E) :
    fderiv ℝ g (f p) (fderiv ℝ f p v) = fderiv ℝ h p v := by
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p hg hf, he.fderiv_eq]

lemma eval_time {f : E → V 4} {h : E → ℝ} {p} (hf : DifferentiableAt ℝ f p)
    (he : (fun q => f q 0) =ᶠ[𝓝 p] h) (v : E) :
    fderiv ℝ f p v 0 = fderiv ℝ h p v := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (by rw [t.fderiv]; rfl : _ = fderiv ℝ t (f p) (fderiv ℝ f p v)).trans
    (eval_chain t.differentiableAt hf he v)

lemma cd_apAt {v w : E → ℝ} {n : E → V 3} {x} (hv : ContDiffAt ℝ k v x)
    (hw : ContDiffAt ℝ k w x) (hn : ContDiffAt ℝ k n x) :
    ContDiffAt ℝ k (fun p => ap (v p) (w p) (n p)) x :=
  cd_ap.contDiffAt.comp x (hv.prodMk (hw.prodMk hn))

end

lemma diff_W (hp : W p < 2) : DifferentiableAt ℝ W p :=
  (cd_W hp).differentiableAt one_ne_zero

lemma diff_N (hp : W p < 2) : DifferentiableAt ℝ N p :=
  (cd_N hp).differentiableAt one_ne_zero

lemma ap_inward (hp : W p < 2) :
    fderiv ℝ W p (inward p) = 1 ∧ fderiv ℝ N p (inward p) = 0 := by
  have hd := ap_hasDerivAt (p 0) hp (rad_N hp)
  rw [ap_WN] at hd
  constructor
  · refine ((diff_W hp).hasFDerivAt.comp_hasDerivAt_of_eq _ hd (ap_WN p).symm).unique ?_
    apply (hasDerivAt_id _).congr_of_eventuallyEq
    exact (gt_mem_nhds hp).mono fun _ hx => W_ap _ hx (rad_N hp)
  · refine ((diff_N hp).hasFDerivAt.comp_hasDerivAt_of_eq _ hd (ap_WN p).symm).unique ?_
    apply (hasDerivAt_const _ (N p)).congr_of_eventuallyEq
    exact (gt_mem_nhds hp).mono fun _ hx => N_ap _ hx (rad_N hp)

lemma ap_ext {p q : V 4} (h : p 0 = q 0) (hw : W p = W q) (hn : N p = N q) : p = q :=
  (ap_WN p).symm.trans (by rw [h, hw, hn, ap_WN])

end

/-!
## Triangular charts and transverse inequalities
-/

section
variable {f : V 4 → ℝ} {p : V 4}

lemma triangular (hf : DifferentiableAt ℝ f p) (v) :
    fderiv ℝ (fun q => tx (f q) (sp q)) p v = tx (fderiv ℝ f p v) (sp v) :=
  DFunLike.congr_fun ((txCLE 3).hasFDerivAt.comp p
    (hf.hasFDerivAt.prodMk (spCLM 3).hasFDerivAt)).fderiv v

lemma Chart.tri {k : ℕ∞ω} (hk : 1 ≤ k) (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f q)
    (hp : pd 0 f p ≠ 0) : Chart k (fun q => tx (f q) (sp q)) p := by
  have hd := hf.self_of_nhds.differentiableAt (zero_lt_one.trans_le hk).ne'
  exact ⟨hk, hf.mono fun _ h => h.tx contDiff_sp.contDiffAt,
    (Reset.vertical_det hd).trans_ne hp⟩

structure SameSign (u v : ℝ) : Prop where
  nonpos : u ≤ 0 ↔ v ≤ 0
  nonneg : 0 ≤ u ↔ 0 ≤ v

namespace SameSign
variable {u v : ℝ}

lemma of_neg (hu : u < 0) (hv : v < 0) : SameSign u v :=
  ⟨iff_of_true hu.le hv.le, iff_of_false hu.not_ge hv.not_ge⟩

lemma of_pos (hu : 0 < u) (hv : 0 < v) : SameSign u v :=
  ⟨iff_of_false hu.not_ge hv.not_ge, iff_of_true hu.le hv.le⟩

lemma zero (h : SameSign u v) : u = 0 ↔ v = 0 := by
  rw [le_antisymm_iff, h.nonpos, h.nonneg, ← le_antisymm_iff]

end SameSign

lemma mono_deriv {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (h : ∀ t ∈ I, ∃ r, HasDerivAt g r t ∧ 0 < r) : StrictMonoOn g I :=
  strictMonoOn_of_deriv_pos hI
    (fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt)
    fun t ht => by
      obtain ⟨r, hr, hr'⟩ := h t (interior_subset ht)
      rwa [hr.deriv]

/-- A transverse zero graph is locally a signed boundary. -/
lemma transverse {x : V 3} {g : V 3 → ℝ} (hg : ContinuousAt g x)
    (hf : ContDiffAt ℝ 1 f (tx (g x) x))
    (hp : 0 < pd 0 f (tx (g x) x))
    (he : ∀ᶠ y in 𝓝 x, f (tx (g y) y) = 0) :
    ∀ᶠ q in 𝓝 (tx (g x) x), SameSign (f q) (q 0 - g (sp q)) := by
  have near := (hf.eventually (by decide)).and
    ((hf.pd (m := 0) 0 (by decide)).continuousAt.eventually (lt_mem_nhds hp))
  have c : ContinuousAt (fun z : ℝ × V 3 => tx z.1 z.2) (g x, x) :=
    continuousAt_id.fst.tx continuousAt_id.snd
  obtain ⟨I, hI, U, hU, h⟩ := mem_nhds_prod_iff.mp (c.eventually near)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hI
  have hb := Metric.ball_mem_nhds (g x) hε
  have cx : Tendsto sp (𝓝 (tx (g x) x)) (𝓝 x) := by
    simpa [ContinuousAt] using continuous_sp.continuousAt (x := tx (g x) x)
  have ct : Tendsto (fun q : V 4 => q 0) (𝓝 (tx (g x) x)) (𝓝 (g x)) :=
    (continuous_apply 0).continuousAt
  filter_upwards [cx hU, cx.eventually he, ct hb, cx (hg hb)] with q hx he hb hb'
  have hm : StrictMonoOn (fun t => f (tx t (sp q))) (Metric.ball (g x) ε) := by
    refine mono_deriv (convex_ball _ _) fun t ht => ?_
    have h := @h (t, sp q) ⟨hs ht, hx⟩
    exact ⟨_, hasDerivAt_tx_left (h.1.differentiableAt (by decide)), h.2⟩
  constructor
  · simpa only [tx_sp, he, sub_nonpos] using hm.le_iff_le hb hb'
  · simpa only [tx_sp, he, sub_nonneg] using hm.le_iff_le hb' hb

end

/-!
## AP metric and its static expression
-/

section
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

open SmoothBranching.Coord

def timeCov : V 4 := Pi.single 0 1

/-- AP metric tensor in the static region. -/
def model (ε : ℝ) (p : V 4) : Mat 4 4 :=
  (-(W p ^ 2 * (1 - 2 * ε * W p))) • Matrix.vecMulVec timeCov timeCov -
    (Matrix.vecMulVec timeCov (grad W p) + Matrix.vecMulVec (grad W p) timeCov) +
    pullback N (fun _ => 1) p

variable {p : V 4} {ε : ℝ}

lemma model_schwarz (ε : ℝ) (p) : SchwarzAt ε (model ε) p := by
  intro ξ η
  simp only [model, add_bil, sub_bil, smul_bil, bil_vecMulVec, ← d_dot, bil_pull,
    bil_one, timeCov, single_dotProduct, one_mul]
  ring

lemma model_symm (ε : ℝ) (p) : Matrix.IsSymm (model ε p) := by
  rw [Matrix.IsSymm]
  apply bil_ext
  intro ξ η
  rw [bil_transpose, model_schwarz, model_schwarz, dotProduct_comm]
  ring

lemma model_cross (ε : ℝ) (hp : W p < 2) (ξ) :
    bil (model ε p) (inward p) ξ = -ξ 0 := by
  rw [model_schwarz, (ap_inward hp).1, (ap_inward hp).2]
  simp [inward]

lemma model_cd (ε : ℝ) (hp : W p < 2) : ContDiffAt ℝ ∞ (model ε) p := by
  have hw := cd_W (k := ∞) hp
  refine (ContDiffAt.sub ?_ (ContDiffAt.add ?_ ?_)).add
    (contDiffAt_pullback contDiffAt_const (cd_N hp))
  · exact ((hw.pow 2).mul (contDiffAt_const.sub
      (contDiffAt_const.mul hw))).neg.smul contDiffAt_const
  · exact contDiffAt_matrix.mpr fun i j => contDiffAt_const.mul (hw.pd j (by simp))
  · exact contDiffAt_matrix.mpr fun i j => (hw.pd i (by simp)).mul contDiffAt_const

lemma model_metric (hp : W p < 2) (h : (model ε p).det ≠ 0) : IsMetricAt ∞ (model ε) p :=
  ⟨model_cd _ hp, Eventually.of_forall (model_symm _), h⟩

variable {a a' : V 4 → Mat 4 4} {k : ℕ∞ω}

lemma ValidAt.congr (h : ValidAt k a p) (he : a' =ᶠ[𝓝 p] a) : ValidAt k a' p := by
  refine ⟨h.lt, h.metric.congr he, ?_, ?_⟩
  · rw [he.eq_of_nhds]; exact h.cross
  · exact fun hp => (ricci_congr (he.mono fun _ hx => by rw [hx])).trans (h.ricci hp)

lemma valid_scaled (hp : W p ∈ Ioo 0 2) (hε : ε ≠ 0) (h : RicFlat k a p)
    (he : a' =ᶠ[𝓝 p] fun q => (ε * W q) ^ 2 • a q)
    (hcr : ∀ ξ, bil (a' p) (inward p) ξ = -ξ 0) :
    ValidAt k a' p := by
  refine ⟨hp.2, ?_, hcr, fun _ => ?_⟩
  · exact (NP.metric_scale h.metric ((contDiffAt_const.mul (cd_W hp.2)).pow 2)
      (pow_ne_zero _ (mul_ne_zero hε hp.1.ne'))).congr he
  · refine (ricci_congr ?_).trans (h.smul (pow_ne_zero 2 hε)).ricci
    filter_upwards [he, continuous_W.continuousAt.eventually_ne hp.1.ne'] with q he' hn
    rw [he', smul_smul, Pi.smul_apply, show (W q)⁻¹ ^ 2 * (ε * W q) ^ 2 = ε ^ 2 by field_simp]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
