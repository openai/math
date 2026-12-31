module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalFlow.SmoothFlows
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.PotentialTheory.BiotSavart.Ball
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.VectorCalculus.CutStream

/-!
# Localization of a uniform stream

Paper II, replacing a uniform stream; main conclusion `Flow.localize`.

The manuscript dilates a short initial portion of a compact-vorticity
Euler flow. To avoid invoking Euler local well-posedness we use just
the constant and linear terms, with curl supported in a fixed shell,
and obtain a forcing residual divisible by time.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.LocalFlow

open Set Filter Metric
open scoped ContDiff Topology
open scoped FastNormed FastVector

/-! ## A first-order Euler flow starting with a cut-off stream -/

section

variable {u : Q → R3} {k : ℕ} {A : ℝ}

theorem time_jet : JetBoundOn k 2 1 Prod.fst slab 2 := by
  intro z hz
  apply (JetBoundAt.clm (ContinuousLinearMap.fst ℝ ℝ R3)).weaken
  have ht : ‖z.1‖ ≤ 1 := by rw [Real.norm_of_nonneg hz.1.1]; exact hz.1.2
  rw [max_eq_right zero_le_one, one_mul]
  exact (add_le_add ht (ContinuousLinearMap.norm_fst_le ..)).trans (by norm_num)

theorem Light.time (hu : Light k u A) :
    Light k (fun z ↦ z.1 • u z) (2 * A) := by
  intro z hz
  rw [mul_assoc]
  exact (time_jet z hz).smul (hu z hz)

theorem Tails.time (hu : Tails u) : Tails (fun z ↦ z.1 • u z) := by
  intro k
  obtain ⟨A, ha⟩ := hu k
  exact ⟨_, ha.time⟩

theorem Tails.neg (hu : Tails u) : Tails (fun z ↦ -u z) := by
  intro k
  obtain ⟨A, ha⟩ := hu k
  exact ⟨A, fun z hz ↦ (ha z hz).neg⟩

theorem bs_tails [KernelTheory] {f : R3 → R3}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tails (fun z ↦ biotSavart 0 f z.2) := by
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
  have hs : Function.support f ⊆ closedBall 0 (max 1 R) :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr
      ((hR x (subset_tsupport _ hx)).trans (le_max_right ..))
  intro k
  obtain ⟨A, hfA⟩ := contDiff_bc (hf.of_le (nat_le_infty k)) hc
  have h := bsKernel_bound.ball_decay hs (le_max_left ..) hfA
  exact ⟨_, fun z _ ↦
    ((((h z.2).weaken (weight_weak ..)).mono le_rfl (by norm_num)
      (by simp : (1 : ℝ) ≤ 1 + ‖z.2‖)).precomp (ContinuousLinearMap.snd ℝ ℝ R3)
        (by rw [mul_one]; exact ContinuousLinearMap.norm_snd_le ..))⟩

/-- The Leray projection together with its pressure. -/
theorem project [KernelTheory] {q : R3 → R3}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ w p, ContDiff ℝ ∞ w ∧ Tails (fun z ↦ w z.2) ∧ ContDiff ℝ ∞ p ∧
      coordDivergence w = 0 ∧ curl w = curl q ∧ w = q + grad p := by
  have h : ContDiff ℝ ∞ (curl q) := contDiff_diffOp (hf := hq) curl_op (by simp)
  have hc' := hasCompactSupport_diffOp (hf := hc) curl_op
  have hd : ContDiff ℝ ∞ (coordDivergence q) :=
    contDiff_diffOp (hf := hq) coordDivergence_op (by simp)
  refine ⟨biotSavart 0 (curl q), newtonianPotential 0 (coordDivergence q),
    contDiff_biotSavart h (.inr hc'), bs_tails h hc', ?_,
    coordDivergence_biotSavart (h.of_le (by decide)) (.inr hc'),
    curl_biotSavart_solenoidal (h.of_le (by decide)) hc'
      (funext fun _ ↦ coordDivergence_curl (hq.contDiffAt.of_le (by decide))),
    (biotSavart_curl (hq.of_le (by decide)) (.inr hc)).trans
      (curl_biotSavart_zero_radius (hq.of_le (by decide)) hc)⟩
  simpa using contDiff_newtonianPotential (L := 0) hd
    (.inr (hasCompactSupport_diffOp (hf := hc) coordDivergence_op))

/-- Cut off the stream, then add the linear Taylor term of Euler.
Force is now divisible by time, and still vanishes on a central ball. -/
theorem seed [KernelTheory] (v : R3) :
    ∃ (F : Flow) (h : Q → R3), F.u 0 = v ∧ Tails F.u ∧
      Vacuous F.u F.g (ball 0 2) ∧ Tails h ∧ F.g = fun z ↦ z.1 • h z := by
  obtain ⟨e, he, hc, hd, hv⟩ := cut_stream v zero_lt_two
  -- q is the initial Euler nonlinearity (with total-head convention).
  let q (x : R3) := cross (curl e x) (e x)
  have hce : ContDiff ℝ ∞ (curl e) := contDiff_diffOp (hf := he) curl_op (by simp)
  have hq : ContDiff ℝ ∞ q := contDiff_cross hce he
  have hcq : HasCompactSupport q := hc.mono fun x hx hh ↦ hx (by simp [q, hh])
  obtain ⟨w, p, hw, ht, hp, hdw, hcw, hwq⟩ := project hq hcq
  -- -w will be the initial velocity derivative.
  let b (z : Q) := e z.2 - z.1 • w z.2
  let h (z : Q) := -(cross (curl e z.2) (w z.2) + cross (curl w z.2) (b z))
  let f (z : Q) := z.1 • h z
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hh : ContDiff ℝ ∞ h := by
    have h : ContDiff ℝ ∞ (curl w) := contDiff_diffOp (hf := hw) curl_op (by simp)
    exact ((contDiff_cross (hce.comp contDiff_snd) (hw.comp contDiff_snd)).add
      (contDiff_cross (h.comp contDiff_snd) hb)).neg
  have hf : ContDiff ℝ ∞ f := contDiff_fst.smul hh
  have de := he.differentiable (by simp)
  have dw := hw.differentiable (by simp)
  have cb (z) : curlX b z = curl e z.2 - z.1 • curl w z.2 := by
    rw [curlX, ← curl_op.const_smul]
    exact curl_op.sub (de _) ((dw _).const_smul z.1)
  have db (z) : divX b z = 0 := by
    refine (coordDivergence_op.sub (de _) ((dw _).const_smul z.1)).trans ?_
    rw [coordDivergence_op.const_smul_pi, hd, hdw]
    simp
  have eqn (z) : dt b z + cross (curlX b z) (b z) + grad p z.2 = f z := by
    have ht' : dt b z = -w z.2 := by
      refine ((hasDerivAt_const _ (e z.2)).sub
        ((hasDerivAt_id' z.1).smul_const (w z.2))).deriv.trans ?_
      simp
    have hq' : w z.2 = cross (curl e z.2) (e z.2) + grad p z.2 := congrFun hwq z.2
    rw [ht', hq', cb, cross_sub_left, cross_smul_left]
    unfold f h b
    rw [cross_sub_right, cross_smul_right, smul_neg, smul_add]
    abel
  -- Where e is locally constant, not only curl e but also curl w vanishes.
  have localZero (z) {c} (hz : e =ᶠ[𝓝 z.2] fun _ ↦ c) :
      (curlX b z = 0 ∧ f z = 0) ∧ h z = 0 := by
    have he0 : curl e =ᶠ[𝓝 z.2] 0 := by
      filter_upwards [hz.eventuallyEq_nhds] with y hy
      exact (curl_op.congr hy).trans (curl_op.const ..)
    have hq0 : q =ᶠ[𝓝 z.2] 0 := by
      filter_upwards [he0] with y hy
      simp [q, hy]
    have hc0 : curl w z.2 = 0 := by rw [hcw, curl_op.congr hq0, curl_op.zero]; rfl
    simp [cb, hc0, he0.self_of_nhds, f, h]
  have hs : ∃ R, Vacuous b f {x | R < ‖x‖} := by
    obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
    exact ⟨R, fun z hz ↦ (localZero z (notMem_tsupport_iff_eventuallyEq.mp
      (fun hx ↦ (hR _ hx).not_gt hz.2))).1⟩
  refine ⟨⟨b, fun z ↦ p z.2, f, .of_contDiff hb, .of_contDiff (hp.comp contDiff_snd),
    .of_contDiff hf, fun z _ ↦ db z, fun z _ ↦ eqn z, hs⟩, h, ?_, ?_, ?_, ?_, rfl⟩
  · change b 0 = _
    simp [b, hv 0 (by simp)]
  · have te : Tails (fun z ↦ e z.2) :=
      .of_support hc.isCompact (.of_contDiff (he.comp contDiff_snd))
        fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz.2
    change Tails b
    unfold b
    simp only [sub_eq_add_neg]
    exact te.add ht.time.neg
  · intro z hz
    exact (localZero z (eventually_of_mem (isOpen_ball.mem_nhds hz.2) hv)).1
  · exact .of_support hc.isCompact (.of_contDiff hh) fun z hz ↦
      (localZero z (notMem_tsupport_iff_eventuallyEq.mp hz.2)).2

end

/-! ## Scale up to get small forcing -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : ℝ} {k : ℕ} {f : Q → E} {z : Q} {A : ℝ}

theorem Tails.curl {u} (hu : Tails u) : Tails (curlX u) := by
  intro k
  obtain ⟨A, hA⟩ := hu (k + 1)
  refine ⟨tax k * A, fun z hz ↦ ?_⟩
  rw [mul_assoc]
  exact first_curl.jet (hA z hz)

theorem Light.smul (c : ℝ) (hf : Light k f A) : Light k (fun z ↦ c • f z) (‖c‖ * A) := by
  intro z hz
  rw [mul_assoc]
  exact (hf z hz).const_smul _

section Scale

/- Isotropic scaling by s (small): zoom into f around the origin. -/

variable (hs : s ∈ Ioc 0 1)
include hs

theorem slab_smul (hz : z ∈ slab) : s • z ∈ slab :=
  ⟨⟨mul_nonneg hs.1.le hz.1.1, (mul_le_of_le_one_left hz.1.1 hs.2).trans hz.1.2⟩, trivial⟩

def scaleMap (s : ℝ) : Q →L[ℝ] Q := s • .id ℝ Q

theorem norm_scaleMap : ‖scaleMap s‖ = s := by
  rw [scaleMap, norm_smul, Real.norm_of_nonneg hs.1.le]
  simp

theorem Smooth.scale (hf : Smooth f) : Smooth (fun z ↦ f (s • z)) :=
  fun z hz ↦ (hf _ (slab_smul hs hz)).comp z (scaleMap s).contDiff.contDiffAt

theorem First.scale {D : (Q → E) → Q → F} (hD : First D) (hz : z ∈ slab)
    (hf : Smooth f) : D (fun z ↦ f (s • z)) z = s • D f (s • z) := by
  obtain ⟨L, -, hL⟩ := hD
  rw [hL (fun z ↦ f (s • z)) _ ((hf.scale hs).diff hz),
    hL _ _ (hf.diff (slab_smul hs hz)), fderiv_comp_smul, map_smul]

theorem jet_scale (hf : JetBoundAt k 2 1 f (s • z) A) :
    JetBoundAt k 2 1 (fun z ↦ f (s • z)) z A :=
  hf.precomp (scaleMap s) (by rw [norm_scaleMap hs, mul_one]; exact hs.2)

theorem scale_sub (hf : JetBoundAt k 2 1 f (s • z) A) (v : E) :
    JetBoundAt k 2 1 (fun z ↦ f (s • z) - v) z (‖f (s • z) - v‖ + s * A) := by
  have h := jet_scale hs hf
  refine ⟨h.smooth.sub contDiffAt_const, ?_⟩
  rw [jetNorm_eq, jetSeminorm_sub_const h.smooth]
  gcongr
  refine (jetSeminorm_precomp (scaleMap s) hf.smooth).trans ?_
  rw [norm_scaleMap hs]
  exact (jetSeminorm_shrink hs.1.le hs.2).trans (mul_le_mul_of_nonneg_left hf.hle hs.1.le)

theorem Light.scale (hf : Light k f A) :
    Light k (fun z ↦ f (s • z)) (A * mass s⁻¹) := by
  intro z hz
  apply (jet_scale hs (hf _ (slab_smul hs hz))).weaken
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  apply shift_weight (inv_nonneg.mpr hs.1.le)
  rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.1.le,
    le_inv_mul_iff₀ hs.1, mul_add, mul_one]
  gcongr
  exact hs.2

theorem Tails.scale (hf : Tails f) : Tails (fun z ↦ f (s • z)) := by
  intro k
  obtain ⟨A, hA⟩ := hf k
  exact ⟨_, hA.scale hs⟩

omit hs in
theorem curl_scale (s : ℝ) (u : Q → R3) :
    curlX (fun z ↦ u (s • z)) = fun z ↦ s • curlX u (s • z) :=
  funext fun z ↦ curl_op.comp_smul (fun x ↦ u (s • z.1, x)) s z.2

theorem Vacuous.scale {u g : Q → R3} {S T : Set R3} (h : Vacuous u g S)
    (hm : MapsTo (fun x ↦ s • x) T S) :
    Vacuous (fun z ↦ u (s • z)) (fun z ↦ s • g (s • z)) T := by
  intro z hz
  have hz' : z ∈ slab := ⟨hz.1, trivial⟩
  obtain ⟨hc, hg⟩ := h (s • z) ⟨(slab_smul hs hz').1, hm hz.2⟩
  simp [curl_scale, hc, hg]

def Flow.scale (hs : s ∈ Ioc 0 1) (B : Flow) : Flow where
  u z := B.u (s • z)
  P z := B.P (s • z)
  g z := s • B.g (s • z)
  smooth_u := B.smooth_u.scale hs
  smooth_P := B.smooth_P.scale hs
  smooth_g z hz := (B.smooth_g.scale hs z hz).const_smul s
  div z hz := by rw [first_div.scale hs hz B.smooth_u, B.div _ (slab_smul hs hz), smul_zero]
  momentum z hz := by
    rw [first_dt.scale hs hz B.smooth_u, curl_scale, first_grad.scale hs hz B.smooth_P,
      cross_smul_left, ← smul_add, ← smul_add, B.momentum _ (slab_smul hs hz)]
  supp := by
    obtain ⟨R, h⟩ := B.supp
    refine ⟨s⁻¹ * R, h.scale hs fun x hx ↦ ?_⟩
    change R < ‖s • x‖
    rw [norm_smul, Real.norm_of_nonneg hs.1.le, ← inv_mul_lt_iff₀ hs.1]
    exact hx

/-- Scaled forcing costs s from derivative scaling and s from time,
more than enough to pay for the spatial weight. -/
theorem scaled_forcing {u : Q → R3} (hu : Light k u A) :
    Light k (fun z ↦ s • ((s • z).1 • u (s • z))) (2 * A * s ^ (1 / 4 : ℝ)) := by
  have h := (hu.scale hs).time.smul (s ^ 2)
  have he (z : Q) : s • ((s • z).1 • u (s • z)) = s ^ 2 • (z.1 • u (s • z)) := by
    rw [Prod.smul_fst, smul_eq_mul, mul_smul, smul_smul s s, sq]
  simp_rw [he]
  refine h.weaken (le_of_eq ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mass, Real.inv_rpow hs.1.le]
  rw [show (1 / 4 : ℝ) = 2 - 7 / 4 by norm_num, Real.rpow_sub hs.1, Real.rpow_two]
  ring

end Scale

/-- Choose s small for a given approximation on the ball,
with globally small curl. -/
theorem thin_stream [KernelTheory] (v : R3) (k : ℕ) {R ε : ℝ} (hε : 0 < ε) :
    ∃ B : Flow, Tails B.u ∧ Light k B.g ε ∧ Vacuous B.u B.g (closedBall 0 R) ∧
      JetBoundOn k 2 1 (fun z ↦ B.u z - v) (times ×ˢ closedBall 0 R) ε ∧
      JetBoundOn k 2 1 (curlX B.u) slab ε := by
  obtain ⟨B, h, hv, ht, hnear, hh, hg⟩ := seed v
  obtain ⟨A, hA⟩ := ht k
  obtain ⟨C, hC⟩ := ht.curl k
  obtain ⟨D, hD⟩ := hh k
  have hc := (B.smooth_u 0 (by simp [slab, times])).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  have h0 : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small (a : ℝ) {b} (hb : 0 < b) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * a < b :=
    (h0.mul_const a).eventually (gt_mem_nhds (by rwa [zero_mul]))
  have weak : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * D * s ^ (1 / 4 : ℝ) < ε := by
    have h := (h0.rpow_const (Or.inr (by positivity : 0 ≤ (1 / 4 : ℝ)))).const_mul (2 * D)
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h.eventually (gt_mem_nhds hε)
  apply (eventually_const (f := 𝓝[>] (0 : ℝ))).mp
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, small A (half_pos hε), small C hε, weak,
    small R (by norm_num : (0 : ℝ) < 2), small (max 1 R) hδ] with s hs ha hc hd hr hδ
  refine ⟨B.scale hs, ht.scale hs, ?_, hnear.scale hs (fun x hx ↦ ?_), ?_, ?_⟩
  · change Light _ (fun z ↦ s • B.g (s • z)) _
    rw [hg]
    exact (scaled_forcing hs hD).weaken hd.le
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hs.1.le).trans_lt hr
  · intro z hz
    have hz' : z ∈ slab := ⟨hz.1, trivial⟩
    have hb : ‖z‖ ≤ max 1 R :=
      max_le_max (by rw [Real.norm_of_nonneg hz.1.1]; exact hz.1.2)
        (mem_closedBall_zero_iff.mp hz.2)
    have hv' : dist (B.u (s • z)) (B.u 0) < ε / 2 := by
      apply hδ'
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact (mul_le_mul_of_nonneg_left hb hs.1.le).trans_lt hδ
    rw [hv, dist_eq_norm] at hv'
    exact (scale_sub hs (hA.jetOn _ (slab_smul hs hz')) v).weaken
      ((add_le_add hv'.le ha.le).trans_eq (add_halves _))
  · intro z hz
    change JetBoundAt _ _ _ (curlX (fun z ↦ B.u (s • z))) _ _
    rw [curl_scale]
    exact ((jet_scale hs (hC.jetOn _ (slab_smul hs hz))).const_smul s).weaken
      (by rw [Real.norm_of_nonneg hs.1.le]; exact hc.le)

/-! ## Localization -/

namespace Flow

/-- Variant of Paper II lem:stream. Replace the uniform stream of a flow
by a decaying one, preserving vacuum regions in a given ball and with
arbitrarily small change of forcing. -/
public theorem localize [KernelTheory] (B : Flow) {v : R3}
    (ht : Tails (fun z ↦ B.u z - v))
    (R : ℝ) {ε} (hε : 0 < ε) :
    ∃ F : Flow, Tails F.u ∧ Light k (fun z ↦ F.g z - B.g z) ε ∧
      (∀ S ⊆ closedBall 0 R, Vacuous B.u B.g S → Vacuous F.u F.g S) ∧
      JetBoundOn k 2 1 (fun z ↦ B.u z - F.u z) (times ×ˢ closedBall 0 R) ε := by
  obtain ⟨S, hs⟩ := B.supp
  let T := max R S
  have hsub : closedBall (0 : R3) R ⊆ closedBall 0 T :=
    closedBall_subset_closedBall (le_max_left ..)
  have hcurl := first_curl.smooth B.smooth_u
  have hzero (z) (hz : z ∈ times ×ˢ (closedBall 0 T)ᶜ) : curlX B.u z = 0 :=
    (hs z ⟨hz.1, lt_of_le_of_lt (le_max_right ..) (show T < ‖z.2‖ by simpa using hz.2)⟩).1
  have htail := Tails.of_support (isCompact_closedBall 0 T) hcurl hzero
  obtain ⟨D, hd, hD⟩ := htail.bound k
  obtain ⟨M, hm, hM⟩ := ht.bound k
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (1 + D + M)
  obtain ⟨C, htc, hfc, hvc, hu, hc⟩ := thin_stream (R := T) v k hδ
  refine ⟨B.merge C v, ht.add htc, ?_,
    fun _ hS hv ↦ B.merged_vac C v hv (hvc.subset (hS.trans hsub)), ?_⟩
  · have h1 : Light k (fun z ↦ cross (curlX B.u z) (C.u z - v)) (D * δ) := by
      intro z hz
      by_cases hx : z.2 ∈ closedBall 0 T
      · rw [mul_right_comm]
        exact JetBoundAt.cross (hD z hz) (hu z ⟨hz.1, hx⟩)
      · exact (jet_zero (hcurl.cross (C.smooth_u.sub (.const v))) hz
          (isClosed_closedBall.isOpen_compl.mem_nhds hx)
          (fun y hy ↦ by simp [hzero y hy])).weaken
            (mul_nonneg (by positivity) (weight_pos _).le)
    have h2 : Light k (fun z ↦ cross (curlX C.u z) (B.u z - v)) (δ * M) := by
      intro z hz
      rw [mul_assoc]
      exact JetBoundAt.cross (hc z hz) (hM z hz)
    simp only [merge, increment, add_sub_cancel_left]
    exact ((hfc.add h1).add h2).weaken (by linarith)
  · intro z hz
    have he : (fun z ↦ B.u z - (B.merge C v).u z) = fun z ↦ -(C.u z - v) := by
      funext
      simp [merge, mergedU]
      abel
    rw [he]
    exact (hu z ⟨hz.1, hsub hz.2⟩).neg.weaken (by nlinarith)

end Flow
end HarmonicTransfer.LocalFlow

end

end OAI.MathematicalPhysics.NavierStokes
