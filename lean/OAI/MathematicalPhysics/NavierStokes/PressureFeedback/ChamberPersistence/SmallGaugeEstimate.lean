module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.Analysis.Calculus.JointSpatial.TimeDependence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small gauge estimate

Suppose `u (Z y)` is close to `M y`, where both the nudge `Z − id` and its
gradient are small. Suppose also `M`, hence `u`, is bounded and that `curl M`
is cheap. We want to compare `u` with `M` (at the **same** position) without
paying the potentially costly gradient of `M`.

Integrate `M` along the inverse nudge to get an explicit gauge; then `u − M` is a
small field modulo the gradient of that gauge in physical coordinates.
We preserve compact support with a margin.

We apply this to the difference between the filed compact momentum
and the momentum placed by the model. After periodization, this
represents the vorticity difference as the curl of a small field,
modulo a small sup error (`Seal`). We read moments by parts, and
the velocity in the chamber using truncated-kernel bounds (near at
a very short length, with crude control of the curl; far, using the
small field at the cost of a log).

This implements the unit comparison, around fixed physical points,
from comparison through the nudged positions.
-/

open OAI.Analysis.Calculus.InverseFunction OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber Function Metric
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector

@[expose] public section

/-- Accuracy through nudged positions. -/
def Relates (p : CostBounds) (s : Schedule) (f : Staff) (q : VX.Report) (m : Wind) :=
  ∀ t ∈ s.I, ∀ y, ‖q.u t (q.Z t y) - Cargo.place f m t y‖ ≤ ((W p) ^ 50)⁻¹

/-- Weak estimate for vorticity (test pays k derivatives). -/
def Muted (p : CostBounds) (s : Schedule) (k : ℕ) (w : Wind) :=
  ∀ t ∈ s.I, ∀ φ, SpatiallyPeriodic ∞ s.L φ →
    |samplePair s.L (w t) φ| ≤ (p.small 972)⁻¹ * bcNorm k φ

end

namespace Gauge

section Homotopy

/-!
Exact segment homotopy to `id + d` (later the inverse nudge).
Differentiate the pullback with gauge gradient subtracted
(`along_deriv`); only curl costs. Then undo the pullback matrix
by treating its deviation from identity as another error (`shifted`).
-/

variable (d M : R3 → R3)

/-- Linear homotopy `id + t d`. -/
def Y (t : ℝ) (x : R3) := x + t • d x

def tangent (t : ℝ) (x v : R3) := v + t • fderiv ℝ d x v

def density (t : ℝ) (x : R3) := dot (M (Y d t x)) (d x)

def gauge (t : ℝ) (x : R3) := ∫ r in (0 : ℝ)..t, density d M r x

/-- Pullback of `M` (on tangent vector `v`), less the gauge gradient. -/
def along (x v : R3) (t : ℝ) :=
  dot (M (Y d t x)) (tangent d t x v) - fderiv ℝ (gauge d M t) x v

variable {d M} (hd : ContDiff ℝ ∞ d) (hm : ContDiff ℝ ∞ M)
include hd hm

lemma cd_density : SpatialContDiffOn ∞ (density d M) (univ ×ˢ univ) :=
  cxOn_of_contDiff <| (contDiff_dot (hm.comp (contDiff_snd.add
    (contDiff_fst.smul (hd.comp contDiff_snd))))) (hd.comp contDiff_snd)

lemma cd_gauge : SpatialContDiffOn ∞ (gauge d M) (univ ×ˢ univ) :=
  ((cd_density hd hm).cxTime le_rfl ordConnected_univ isOpen_univ).primitive trivial

lemma gauge_deriv (x v : R3) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (gauge d M s) x v) (fderiv ℝ (density d M t) x v) t := by
  have hc y : ContinuousOn (fun s => density d M s y) univ := by
    have h := (cd_density hd hm).continuousOn.comp
      ((continuousOn_id (s := univ)).prodMk (continuousOn_const (c := y)))
      (fun _ _ => ⟨trivial, trivial⟩)
    exact h
  have h := time_deriv_fderiv (cd_gauge hd hm) (cd_density hd hm)
    (by simp) ordConnected_univ isOpen_univ (fun y _ _ hs =>
      hasDerivWithinAt_primitive ordConnected_univ (hc y) trivial hs) (mem_univ x) (mem_univ t)
  rw [hasDerivWithinAt_univ] at h
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h

lemma density_deriv (x v : R3) (t : ℝ) :
    fderiv ℝ (density d M t) x v =
      dot (fderiv ℝ M (Y d t x) (tangent d t x v)) (d x) +
        dot (M (Y d t x)) (fderiv ℝ d x v) := by
  have hd' := (hd.differentiable (by simp) x).hasFDerivAt
  have hm' := (hm.differentiable (by simp) (Y d t x)).hasFDerivAt
  have h := hm'.comp x ((hasFDerivAt_id x).add (hd'.const_smul t))
  unfold density
  simp only [dot_eq_inner]
  rw [add_comm]
  exact DFunLike.congr_fun ((h.inner ℝ hd').fderiv) v

omit hd hm in
lemma ray (x w : R3) (t : ℝ) :
    HasDerivAt (fun s => x + s • w) w t := by
  simpa using ((hasDerivAt_id' t).smul_const w).const_add x

lemma along_deriv (x v : R3) (t : ℝ) :
    HasDerivAt (along d M x v)
      (dot (curl M (Y d t x)) (cross (d x) (tangent d t x v))) t := by
  have h : HasDerivAt (fun s => M (Y d s x)) (fderiv ℝ M (Y d t x) (d x)) t :=
    (hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ray ..)
  have k : HasDerivAt (fun s => tangent d s x v) (fderiv ℝ d x v) t := ray ..
  rw [dot_curl_cross, jacobian_eq_fderiv]
  unfold along
  simp only [dot_eq_inner]
  refine ((h.inner ℝ k).sub (gauge_deriv hd hm ..)).congr_deriv ?_
  rw [density_deriv hd hm]
  simp only [dot_eq_inner]
  abel

lemma along_bound {δ K : ℝ} (x v : R3) (hc : ∀ y, ‖curl M y‖ ≤ K)
    (hδ : ‖d x‖ ≤ δ) (hD : ‖fderiv ℝ d x‖ ≤ 1) :
    ‖along d M x v 1 - dot (M x) v‖ ≤ K * (δ * (2 * ‖v‖)) := by
  have hz : along d M x v 0 = dot (M x) v := by
    have h : gauge d M 0 = 0 := by funext; simp [gauge]
    simp [along, h, tangent, Y]
  rw [← hz]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (along_deriv hd hm x v t).hasDerivWithinAt)
  intro t ht
  have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2.le
  have htangent : ‖tangent d t x v‖ ≤ 2 * ‖v‖ := by
    rw [two_mul]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) ht').trans
      (((fderiv ℝ d x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hD)))
  apply (norm_dot_le _ _).trans
  gcongr
  · exact (norm_nonneg _).trans (hc x)
  · exact hc _
  · apply (norm_cross_le _ _).trans
    exact mul_le_mul hδ htangent (norm_nonneg _) ((norm_nonneg _).trans hδ)

lemma shifted {δ K : ℝ} (hδ : δ ≤ 1 / 2) (x : R3)
    (h0 : ‖d x‖ ≤ δ) (h1 : ‖fderiv ℝ d x‖ ≤ 2 * δ)
    (hp : ∀ y, ‖M y‖ ≤ K) (hc : ∀ y, ‖curl M y‖ ≤ K) :
    ‖M (Y d 1 x) - (M x + grad (gauge d M 1) x)‖ ≤ 4 * K * δ := by
  have hK := (norm_nonneg _).trans (hp x)
  have := (norm_nonneg _).trans h0
  rw [← innerSL_apply_norm (𝕜 := ℝ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [innerSL_apply_apply, ← dot_eq_inner, dot_sub_left, dot_add_left, dot_grad_real,
    show dot _ v - (dot _ v + _) =
        along d M x v 1 - dot (M x) v - dot (M (Y d 1 x)) (fderiv ℝ d x v) by
      rw [along, tangent, one_smul, dot_add_right]
      abel]
  exact (norm_sub_le ..).trans ((add_le_add
    (along_bound hd hm x v hc h0 (h1.trans (by linarith)))
    ((norm_dot_le ..).trans (mul_le_mul (hp _) ((fderiv ℝ d x).le_of_opNorm_le h1 v)
      (norm_nonneg _) hK))).trans (by apply le_of_eq; ring))

omit hd hm in
lemma gauge_support {δ R B : ℝ} (h0 : ∀ x, ‖d x‖ ≤ δ)
    (hr : support M ⊆ closedBall 0 R) (hb : R + δ ≤ B) :
    support (gauge d M 1) ⊆ closedBall 0 B := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! he
  apply hx
  rw [gauge]
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hz : M (Y d t x) = 0 := by
    by_contra hz
    apply he.not_ge
    rw [show x = Y d t x - t • d x by simp [Y]]
    apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (add_le_add (mem_closedBall_zero_iff.mp (hr hz))
      ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h0 x))).trans hb
  change density d M t x = 0
  rw [density, hz, dot_zero_left]

end Homotopy

/-! ## Small nudges -/

structure Nudge (Z : R3 → R3) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Z
  bij : Bijective Z
  half : δ ≤ 1 / 2
  size (x) : ‖Z x - x‖ ≤ δ
  deriv (x) : ‖fderiv ℝ Z x - 1‖ ≤ δ

namespace Nudge

variable {Z : R3 → R3} {δ : ℝ} (h : Nudge Z δ)
include h

lemma nonneg : 0 ≤ δ := (norm_nonneg _).trans (h.size 0)

lemma inv : ContDiff ℝ ∞ (invFun Z) := by
  have hi x : (fderiv ℝ Z x).IsInvertible := by
    have hlt := ((h.deriv x).trans h.half).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨ContinuousLinearEquiv.ofUnit (Units.ofNearby 1 (fderiv ℝ Z x) (by simpa)), rfl⟩
  exact (contDiff_invFun (f := fun _ : ℝ => Z) (h.smooth.comp contDiff_snd) (by simp)
    (fun _ => hi) (fun _ => h.bij)).comp ((contDiff_const (c := 0)).prodMk contDiff_id)

lemma back (x) : ‖fderiv ℝ (invFun Z - id) x‖ ≤ 2 * δ := by
  let A := fderiv ℝ Z (invFun Z x)
  let B := fderiv ℝ (invFun Z) x
  have db := h.inv.differentiable (by simp) x
  have e : A * B = 1 := by
    change A.comp B = _
    unfold A B
    rw [← fderiv_comp x (h.smooth.differentiable (by simp) _) db,
      (rightInverse_invFun h.bij.surjective).id, fderiv_id]
    rfl
  have q : ‖B - 1‖ ≤ δ * (‖B - 1‖ + 1) := calc
    _ = ‖(1 - A) * B‖ := by rw [sub_mul, e, one_mul]
    _ ≤ _ := (norm_mul_le ..).trans (mul_le_mul (by rw [norm_sub_rev]; exact h.deriv _)
      (by simpa using norm_le_norm_sub_add B 1) (norm_nonneg _) h.nonneg)
  rw [fderiv_sub db differentiableAt_id, fderiv_id]
  change ‖B - 1‖ ≤ _
  linarith only [q, mul_le_mul_of_nonneg_right h.half (norm_nonneg (B - 1))]

end Nudge

/-- Compact potential for the curl difference. -/
lemma difference {u M Z : R3 → R3} {δ R B K ε : ℝ}
    (hu : ContDiff ℝ ∞ u) (hm : ContDiff ℝ ∞ M) (hz : Nudge Z δ)
    (hs : support u ⊆ closedBall 0 B) (hr : support M ⊆ closedBall 0 R)
    (hb : R + δ ≤ B)
    (hc : ∀ y, ‖curl M y‖ ≤ K)
    (hp : ∀ y, ‖M y‖ ≤ K) (he : ∀ x, ‖u (Z x) - M x‖ ≤ ε) :
    ∃ F : R3 → R3, ContDiff ℝ ∞ F ∧ support F ⊆ closedBall 0 B ∧
      curl F = curl u - curl M ∧ (∀ y, ‖F y‖ ≤ ε + 4 * K * δ) := by
  let d := invFun Z - id
  have hd : ContDiff ℝ ∞ d := hz.inv.sub contDiff_id
  have ey x : Z (Y d 1 x) = x := by
    simpa [Y, d] using rightInverse_invFun hz.bij.surjective x
  have h0 x : ‖d x‖ ≤ δ := by
    simpa [d, rightInverse_invFun hz.bij.surjective x, norm_sub_rev x] using hz.size (invFun Z x)
  have hg : ContDiff ℝ ∞ (gauge d M 1) := (cd_gauge hd hm).contDiff trivial
  have hg' := contDiff_grad hg (k := ∞) (by simp)
  refine ⟨_, hu.sub (hm.add hg'), ?_, ?_, ?_⟩
  · apply (support_sub _ _).trans
    refine union_subset hs ((support_add _ _).trans (union_subset ?_ ?_))
    · exact hr.trans (closedBall_subset_closedBall ((le_add_of_nonneg_right hz.nonneg).trans hb))
    · exact (subset_tsupport _).trans (grad_op.tsupport_subset.trans
        (closure_minimal (gauge_support h0 hr hb) isClosed_closedBall))
  · funext x
    have hd := hm.differentiable (by simp) x
    have hd' := hg'.differentiable (by simp) x
    rw [curl_op.sub (hu.differentiable (by simp) x) ((hm.add hg').differentiable (by simp) x),
      curl_op.add hd hd', curl_grad ((hg.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt), add_zero]
    rfl
  · intro x
    exact (norm_sub_le_norm_sub_add_norm_sub _ (M (Y d 1 x)) _).trans
      (add_le_add (by simpa only [ey] using he (Y d 1 x))
        (shifted hd hm hz.half x (h0 x) (hz.back x) hp hc))

/-! ## Curl and moment cost -/

lemma gauge_bill {f g φ : R3 → R3} {L B : ℝ} (hL : 0 < L) (hf : Continuous f)
    (hg : SpatiallyPeriodic ∞ L g) (hφ : SpatiallyPeriodic ∞ L φ)
    (hb : ∀ x, ‖g x‖ ≤ B) (he : ∀ x, ‖f x - curl g x‖ ≤ B) :
    |samplePair L f φ| ≤ (4 * L ^ 3 * B) * bcNorm 1 φ := by
  have hc : Continuous (curl g) := (contDiff_curl hg.smooth (k := ∞) (by simp)).continuous
  have hφ' := hφ.of_le (nat_le_infty 1)
  have hj := hφ'.bc hL
  apply (norm_le_norm_sub_add _ (samplePair L (curl g) φ)).trans
  rw [← samplePair.sub L hf hc hφ.continuous, moment_switch hL hg hφ]
  exact (add_le_add
    (samplePair.bound hL (fun x _ => he x) (fun x _ => hφ'.norm_le hL x))
    (samplePair.bound hL (fun x _ => hb x) (fun x _ => curl_bound hj le_rfl x))).trans
      (by apply le_of_eq; ring)

/-! ## Small potential certificate -/

variable {p : CostBounds} {L : ℝ} {w : R3 → R3}

/-- A small periodic curl potential, up to a small sup error. -/
structure Seal (p : CostBounds) (L : ℝ) (w : R3 → R3) : Prop where
  continuous : Continuous w
  peak (x) : ‖w x‖ ≤ p.big 930
  gauge : ∃ g : R3 → R3, SpatiallyPeriodic ∞ L g ∧
    (∀ x, ‖g x‖ ≤ (W p)⁻¹) ∧
    (∀ x, ‖w x - curl g x‖ ≤ (W p)⁻¹)

variable [p.Ready]

lemma Seal.weak (h : Seal p L w) (hL : L = p.low 218) {φ}
    (hφ : SpatiallyPeriodic ∞ L φ) : |samplePair L w φ| ≤ (p.small 972)⁻¹ * bcNorm 1 φ := by
  subst L
  obtain ⟨_, hg, hb, he⟩ := h.gauge
  have hL : 0 < p.low 218 := by spend []
  exact (gauge_bill hL h.continuous hg hφ hb he).trans
    (mul_le_mul_of_nonneg_right (by spend [])
      ((norm_nonneg _).trans ((hφ.of_le (nat_le_infty 1)).norm_le hL 0)))

lemma Seal.velocity [KernelTheory] (h : Seal p L w) (hL : L = p.low 218)
    (hC : TailBS.C ≤ p.S) (x) : ‖biotSavart L w x‖ ≤ (p.small 972)⁻¹ := by
  obtain ⟨g, hg, hb, he⟩ := h.gauge
  let r := L / p.x 1
  have h0 : 0 < L := by rw [hL]; spend []
  have hr : 0 < r := div_pos h0 (by spend [])
  have hrL : r ≤ L := div_le_self h0.le (by spend [])
  -- Far part sees the small momentum; curl cost is only inside r.
  have far := (TailBS.jetNorm (x := x) hr hrL (hg.smooth.of_le (by simp)) (fun y _ => hb y) 0).norm_le
  rw [Pi.sub_apply] at far
  have hc y := (norm_le_norm_sub_add (curl g y) (w y)).trans
    (add_le_add ((norm_sub_rev ..).le.trans (he y)) (h.peak y))
  have short := TailBS.near_le (x := x) hr (fun y _ => hc y)
  have err := TailBS.near_le (x := x) (f := w - curl g) h0 (fun y _ => he y)
  rw [biotSavart_sub h.continuous (contDiff_curl hg.smooth (k := ∞) (by simp)).continuous (.inl h0),
    Pi.sub_apply] at err
  refine (norm_le_norm_sub_add _ (biotSavart L (curl g) x)).trans ((add_le_add err
    ((norm_le_norm_sub_add _ _).trans (add_le_add far short))).trans ?_)
  have heq : L / r = p.x 1 := by
    unfold r; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0.ne']
  have hlog : Real.log (L / r) = p.S := by
    rw [heq, CostBounds.Ready.x_eq, Real.log_exp]; simp
  rw [hlog]
  unfold r
  rw [hL]
  spend [TailBS.one_le, hC]

/-! ## Making the certificate -/

variable {s : Schedule} {c : Camera p} {f : Staff}

lemma stamp (scene : RN.Model s c f) {w m : Wind} {π q}
    (hw : CxPer ∞ s.L w s.I) (hq : VX.Filed p s (W p) w q)
    (hm : Strip c m) (hu : Controlled c f π m) (hr : Relates p s f q m)
    {t} (ht : t ∈ s.I) :
    Seal p s.L (w t - wave s f m t) := by
  have he : VX.voucherError (W p) ≤ 1 / 2 := by unfold VX.voucherError; spend []
  have hz : Nudge (q.Z t) (VX.voucherError (W p)) :=
    ⟨hq.map t ht, hq.bij t ht, he, hq.nudge t ht, hq.deriv t ht⟩
  have hs : support (q.u t) ⊆ closedBall 0 (s.L / 50) := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hq.support t ht x h))
  have hc : HasCompactSupport (q.u t) :=
    .of_support_subset_isCompact (isCompact_closedBall ..) hs
  have cheap x : ‖curl (Cargo.place f m t) x‖ ≤ p.a 940 := (hu.zeta t).norm_le trivial
  have room : s.L / 1000 + VX.voucherError (W p) ≤ s.L / 50 := by
    have : 100 ≤ s.L := by rw [scene.period]; spend []
    linarith
  obtain ⟨F, hd, hs', eqn, size⟩ :=
    difference (hq.smooth t ht) ((hm.place_good scene).smooth t) hz hs (hm.place_room scene t)
      room cheap (fun _ => (hu.placed t).norm_le trivial) (hr t ht)
  have r : s.L / 50 < s.L / 2 := by linarith [scene.pos]
  refine ⟨(hw.slice t ht).continuous.sub (hm.wave_per scene t).continuous, ?_,
    periodize s.L F, ⟨contDiff_periodize scene.pos r hs' hd, isPer_periodize _ _⟩, ?_, ?_⟩
  · intro x
    exact (norm_sub_le ..).trans
      ((add_le_add (hq.peak t ht x) (hm.wave_norm scene cheap x)).trans (by spend []))
  · intro x
    obtain ⟨_, h⟩ := exists_shift_mem_perBox scene.pos x
    rw [(periodize_eventuallyEq_shift scene.pos r h hs').eq_of_nhds]
    exact (size _).trans (by unfold VX.voucherError; spend [])
  · intro x
    change curl F = curl (q.u t) - zeta f m t at eqn
    rw [curl_periodize scene.pos r hs', eqn,
      periodize_sub scene.pos (hasCompactSupport_diffOp (hf := hc) curl_op) (hm.zeta_compact scene t),
      Pi.sub_apply, Pi.sub_apply, wave, sub_sub_sub_cancel_right]
    exact (hq.error t ht x).trans (by unfold VX.voucherError; spend [])

/-- The same-point comparison via gauge change. -/
public theorem compare [KernelTheory] (scene : RN.Model s c f) (hC : TailBS.C ≤ p.S)
    {w m : Wind} {π q} (hw : CxPer ∞ s.L w s.I)
    (hq : VX.Filed p s (W p) w q) (hm : Strip c m)
    (hu : Controlled c f π m) (hr : Relates p s f q m) :
    Muted p s 1 (w - wave s f m) ∧ ∀ t ∈ s.I, ∀ x,
      ‖biotSavart s.L (w t) x - biotSavart s.L (wave s f m t) x‖ ≤ (p.small 972)⁻¹ := by
  constructor
  · intro t ht φ hφ
    exact (stamp scene hw hq hm hu hr ht).weak scene.period hφ
  · intro t ht x
    have hv := (stamp scene hw hq hm hu hr ht).velocity scene.period hC x
    rw [biotSavart_sub (hw.slice t ht).continuous
      (hm.wave_per scene t).continuous (.inl scene.pos)] at hv
    exact hv

end Gauge

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
