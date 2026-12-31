module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Zoom
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.MaximumPrinciple.Scalar
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical


open OAI.Analysis.VectorCalculus

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.HeatKernel OAI.Analysis.MaximumPrinciple
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter _root_.MeasureTheory Set Metric Topology
open scoped ContDiff Real ENNReal

namespace AncientLimits.Extract

open scoped FastVector FastLp FastSob

local notation "ι" => (bcfToLp ℝ (E := R3) (d := 3))

variable {ν B s t : ℝ} {z : ℕ → Zoom ν B}

/-! ## Compactness in sup norm -/

section

/-! ### Arzelà–Ascoli at a fixed time -/

/-- A sequence which (along an ultrafilter) is uniformly bounded, uniformly Lipschitz
and small at infinity converges in sup (along that ultrafilter). -/
lemma ascoli (l : Ultrafilter ℕ) (g : ℕ → Profile)
    {C : ℝ} {L : NNReal} (hb : ∀ᶠ j in l, ‖g j‖ ≤ C)
    (hl : ∀ᶠ j in l, LipschitzWith L (g j))
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ j in l, ∀ x, R < ‖x‖ → ‖g j x‖ ≤ ε) :
    ∃ f, Tendsto g l (𝓝 f) := by
  apply cauchy_iff_exists_le_nhds.mp
  rw [cauchy_map_iff', uniformity_basis_dist_le.tendsto_right_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := htail (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) L
  obtain ⟨S, -, hS, hnet⟩ := finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : R3) R).totallyBounded δ hδ
  have core : ∀ᶠ p in (l : Filter _) ×ˢ (l : Filter _),
      ∀ y ∈ S, dist (g p.1 y) (g p.2 y) < ε / 3 := by
    refine hS.eventually_all.mpr fun y _ ↦ ?_
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : R3) C).ultrafilter_le_nhds
      (l.map (fun j ↦ g j y)) (le_principal_iff.mpr <| hb.mono fun j hj ↦
        mem_closedBall_zero_iff.mpr (((g j).norm_coe_le_norm y).trans hj))
    change Tendsto _ _ _ at hv
    exact ((hv.comp tendsto_fst).dist (hv.comp tendsto_snd)).eventually_lt_const
      (by rw [dist_self]; positivity)
  filter_upwards [core, tendsto_fst.eventually (hl.and hR), tendsto_snd.eventually (hl.and hR)]
    with ⟨i, j⟩ h ⟨li, ri⟩ ⟨lj, rj⟩
  change dist (g i) (g j) ≤ ε
  refine (BoundedContinuousFunction.dist_le hε.le).mpr fun x ↦ ?_
  rcases le_or_gt ‖x‖ R with hx | hx
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hnet (mem_closedBall_zero_iff.mpr hx))
    have big := mul_le_mul_of_nonneg_left (mem_ball.mp hxy).le L.coe_nonneg
    refine (dist_triangle4 _ (g i y) (g j y) _).trans ?_
    rw [dist_comm (g j y)]
    linarith [li.dist_le_mul x y, lj.dist_le_mul x y, h y hy]
  · exact (dist_le_norm_add_norm _ _).trans <| by linarith [ri x hx, rj x hx]

lemma valid (hz : Shrinks z) (hs : s < 0) : ∀ᶠ j in atTop, s ∈ Ico (z j).start 0 :=
  (hz.start.eventually (eventually_le_atBot s)).mono fun _ h ↦ ⟨h, hs⟩

lemma bounded (hν : 0 < ν) (B : ℝ) (ht : t < 0) :
    ∃ M, ∀ z : Zoom ν B, ∀ s ∈ Icc z.start t, ‖z.v s‖ ≤ M := by
  refine ⟨_, fun z s hs ↦ z.sup hν ⟨hs.1, hs.2.trans_lt ht⟩
    ⟨neg_pos.mpr ht, neg_le_neg hs.2⟩⟩

lemma lip (hν : 0 < ν) (ht : t < 0) (hz : Shrinks z) :
    ∃ L : NNReal, ∀ᶠ j in atTop, LipschitzWith L ((z j).v t) := by
  obtain ⟨M, H⟩ := bounded hν B ht
  obtain ⟨d, hd, C, smooth⟩ := BoundedMild.short_jetNorm hν zero_lt_one M 1
  obtain ⟨s, rfl⟩ : ∃ s, d = t - s := ⟨_, (sub_sub_cancel t d).symm⟩
  have st := (sub_pos.mp hd.1).le
  refine ⟨C.toNNReal, ?_⟩
  filter_upwards [valid hz (st.trans_lt ht)] with i hs
  have b : ‖ι ((z i).v s)‖ ≤ M := by simpa using H _ _ ⟨hs.1, st⟩
  have jet := smooth b (by rw [Zoom.mildLife _ hν hs, EReal.coe_lt_coe_iff]; linarith)
  rw [BoundedMild.velocity, ← Zoom.mildSol _ hν hs ⟨st, ht⟩, contRep_bcfToLp] at jet
  exact lipschitzWith_of_nnnorm_fderiv_le (jet.contDiff.differentiable (by simp))
    (fun x ↦ ((jet.everywhere x).fderiv_le zero_lt_one le_rfl).trans (by simp))

lemma fixed (hν : 0 < ν) (ht : t < 0) (hz : Shrinks z) :
    ∃ f, Tendsto (fun j ↦ (z j).v t) (Ultrafilter.of (atTop (α := ℕ))) (𝓝 f) := by
  obtain ⟨M, b⟩ := bounded hν B ht
  obtain ⟨L, l⟩ := lip hν ht hz
  refine ascoli _ _ (C := M) ?_ (l.filter_mono (Ultrafilter.of_le _)) ?_
  · exact ((valid hz ht).filter_mono (Ultrafilter.of_le _)).mono fun j hj ↦ b _ _ ⟨hj.1, le_rfl⟩
  intro ε hε
  have hB := (z 0).sample.env.pos
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt (show 0 < ε / 2 by positivity) B
  refine ⟨1 / δ, Eventually.filter_mono (Ultrafilter.of_le _) ?_⟩
  filter_upwards [valid hz ht, hz.eventually_lt_const hδ] with j hj hr x hx
  have far : 1 / (√(-t) + ‖x‖) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity)
      (hx.le.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))).trans (by simp)
  exact ((z j).speed hν hj x).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hr.le far) hB.le).trans (by linarith))

/-! ### Passing via mild stability -/

/-- Sup convergence at s propagates to every later t (even with varying times),
giving the mild solution between s and t. -/
lemma forward (hν : 0 < ν) (hz : Shrinks z)
    {f : Profile} (hf : Tendsto (fun j ↦ (z j).v s) atTop (𝓝 f))
    (st : s < t) (ht : t < 0) :
    ((t - s : ℝ) : EReal) < BoundedMild.lifespan ν (ι f) ∧
    ∀ (p : ℕ → ℕ) (u : ℕ → ℝ), Tendsto p atTop atTop → Tendsto u atTop (𝓝 t) →
      Tendsto (fun j ↦ ι ((z (p j)).v (u j))) atTop (𝓝 (BoundedMild.solution ν (ι f) (t - s))) := by
  obtain ⟨T, tT, hT⟩ := exists_between ht
  obtain ⟨M, b⟩ := bounded hν B hT
  obtain ⟨C, -, δ, hδ, H⟩ := BoundedMild.stable hν (T - s) M
  have err := ((ι).isometry.tendsto_nhds_iff.mp hf).sub_const (ι f) |>.norm
  rw [sub_self, norm_zero] at err
  -- Uniform stability from s to any w ≤ T, comparing to the forward flow from f.
  have close : ∀ᶠ j in atTop, ∀ w ∈ Icc s T,
      ((w - s : ℝ) : EReal) < BoundedMild.lifespan ν (ι f) ∧
      ‖ι ((z j).v w) - BoundedMild.solution ν (ι f) (w - s)‖ ≤ C * ‖ι ((z j).v s) - ι f‖ := by
    filter_upwards [valid hz (st.trans ht), err.eventually_lt_const hδ] with j hs hj w hw
    have hw0 := hw.2.trans_lt hT
    rw [Zoom.mildSol _ hν hs ⟨hw.1, hw0⟩]
    refine H _ ⟨sub_nonneg.mpr hw.1, by gcongr; exact hw.2⟩ _ _ ?_ ?_ hj.le
    · rw [Zoom.mildLife _ hν hs, EReal.coe_lt_coe_iff]; linarith
    rintro d ⟨hd, hle⟩
    have h1 : s ≤ d + s := le_add_of_nonneg_left hd
    have h2 := (le_sub_iff_add_le.mp hle).trans hw.2
    rw [← add_sub_cancel_right d s, ← Zoom.mildSol _ hν hs ⟨h1, h2.trans_lt hT⟩, (ι).norm_map]
    exact b _ _ ⟨hs.1.trans h1, h2⟩
  obtain ⟨_, hj⟩ := close.exists
  refine ⟨(hj t ⟨st.le, tT.le⟩).1, fun p u hp hu ↦ ?_⟩
  have ct := (BoundedMild.solves hν (hj T (right_mem_Icc.mpr (st.trans tT).le)).1).cont.continuousAt
    (Ioc_mem_nhds (sub_pos.mpr st) (by gcongr))
  refine (ct.tendsto.comp (hu.sub_const s)).congr_dist ?_
  have err' := err.const_mul C
  rw [mul_zero] at err'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ (err'.comp hp)
  filter_upwards [hp.eventually close, hu.eventually (Icc_mem_nhds st tT)] with j h hu
  rw [dist_comm, dist_eq_norm]
  exact (h _ hu).2

lemma diagonal (hν : 0 < ν) (hz : Shrinks z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Tracks (z ∘ φ) v := by
  -- A single subsequence for integer times.
  choose f hf using fun n : {n : ℤ // (n : ℝ) < 0} ↦ fixed hν n.2 hz
  have all : Tendsto (fun j n ↦ (z j).v n.val)
      (Ultrafilter.of (atTop (α := ℕ))) (𝓝 f) := tendsto_pi_nhds.mpr hf
  obtain ⟨φ, hφ, conv⟩ := (all.mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  have hz' : Shrinks (z ∘ φ) := hz.comp hφ.tendsto_atTop
  -- Convergence then follows at any negative time (even along varying times).
  have every (t : ℝ) (ht : t < 0) :
      ∃ g, ∀ (p : ℕ → ℕ) (u : ℕ → ℝ), Tendsto p atTop atTop → Tendsto u atTop (𝓝 t) →
        Tendsto (fun j ↦ (z (φ (p j))).v (u j)) atTop (𝓝 g) := by
    obtain ⟨n, hn⟩ := exists_int_lt t
    have fw := (forward hν hz' (tendsto_pi_nhds.mp conv ⟨n, hn.trans ht⟩) hn ht).2
    obtain ⟨g, hg⟩ := (ι).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (fw _ _ tendsto_id tendsto_const_nhds) (Eventually.of_forall fun j ↦ mem_range_self _)
    refine ⟨g, fun p u hp hu ↦ (ι).isometry.tendsto_nhds_iff.mpr ?_⟩
    rw [hg]
    exact fw p u hp hu
  choose! v hv using every
  exact ⟨φ, hφ, v, hv⟩

variable {v : ℝ → Profile}

lemma solution (hν : 0 < ν) (hz : Shrinks z)
    (hv : Tracks z v) : Solution ν v where
  div s hs := by
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (hv.point hs)
    exact solenoidal_of_tendstoLocallyUniformly (v s).continuous.locallyIntegrable
      ((valid hz hs).mono fun j hj ↦ (z j).solenoidal hν hj)
      h.tendstoLocallyUniformly
  step {s t} st ht := by
    obtain ⟨life, fw⟩ := forward hν hz (hv.point (st.trans ht)) st ht
    exact ⟨life, tendsto_nhds_unique
      ((ι).isometry.tendsto_nhds_iff.mp (hv.point ht))
      (fw _ _ tendsto_id tendsto_const_nhds)⟩

/-- Compactness in sup and passage to ancient mild solution. -/
public lemma extract (ν : ℝ) (hν : 0 < ν) :
    ∃ b > (0 : ℝ), ∀ (B : ℝ), ∀ z : ℕ → Zoom ν B, Shrinks z →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ v, Tracks (z ∘ φ) v ∧ Solution ν v ∧
        (∀ s < 0, ∀ y, ‖v s y‖ ≤ B / (√(-s) + ‖y‖)) ∧
        (∀ s < 0, b / √(-s) ≤ ‖v s‖) := by
  obtain ⟨b, hb, low⟩ := BoundedMild.lower hν
  refine ⟨b, hb, fun B z hz ↦ ?_⟩
  obtain ⟨φ, hφ, v, hv⟩ := diagonal hν hz
  have hz' : Shrinks (z ∘ φ) := hz.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, v, hv, solution hν hz' hv, fun s hs y ↦ ?_, fun s hs ↦ ?_⟩
  · have h := hz'.add_const (1 / (√(-s) + ‖y‖)) |>.const_mul B
    rw [zero_add, ← div_eq_mul_one_div] at h
    exact le_of_tendsto_of_tendsto ((hv.point hs).eval tendsto_const_nhds).norm h
      ((valid hz' hs).mono fun j hj ↦ Zoom.speed _ hν hj y)
  · refine ge_of_tendsto (hv.point hs).norm ?_
    filter_upwards [valid hz' hs] with j hj
    have hs' := neg_pos.mpr hs
    have h := low _ (Zoom.mildLife _ hν hj) 0 ⟨le_rfl, hs'⟩
    rw [BoundedMild.solution_zero hν, sub_zero, (ι).norm_map] at h
    exact (div_le_iff₀' (Real.sqrt_pos.mpr hs')).mpr h

end

/-! ## Separation via differentiation in log-scale -/

open Asymptotics in
/-- The secants tend to the derivative under strict differentiability.
Compare `HasFDerivWithinAt.lim` (similar proof with one point fixed). -/
lemma secants
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {D : E →L[ℝ] F} {a} (d : HasStrictFDerivAt g D a)
    {x y : ℕ → E} {c : ℕ → ℝ} {v}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (lim : Tendsto (fun j ↦ c j • (x j - y j)) atTop (𝓝 v)) :
    Tendsto (fun j ↦ c j • (g (x j) - g (y j))) atTop (𝓝 (D v)) := by
  have h := (d.isLittleOTVS.comp_tendsto (hx.prodMk_nhds hy)).smul_left c
  have k := isLittleOTVS_one.mp (h.trans_isBigOTVS (lim.isBigOTVS_one ℝ))
  simpa only [Function.comp_def, map_smul, ← smul_add, sub_add_cancel, zero_add] using
    k.add ((D.continuous.tendsto v).comp lim)

open Real (exp)

def τ (h : ℝ) := -(exp h ^ 2) / 2

lemma τ_zero : τ 0 = -1 / 2 := by simp [τ]

lemma τ_neg (h : ℝ) : τ h < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)

/-- Difference quotients in log-scale converge to the limiting profile's scale derivative. -/
lemma quotient (hν : 0 < ν) (hz : Shrinks z)
    {v : ℝ → Profile} (hv : Tracks z v) (sol : Solution ν v) (y : R3)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[≠] 0)) :
    ∃ d, HasDerivAt (fun h ↦ exp h • v (τ h) (exp h • y)) d 0 ∧
      Tendsto (fun j ↦ (h j)⁻¹ •
        (((z j).scale (exp (h j)) (Real.exp_pos _)).W y - (z j).W y)) atTop (𝓝 d) := by
  -- Read the solution at the perturbed time/position from data at a common earlier time.
  obtain ⟨s, st⟩ := exists_lt (τ 0)
  have hs := st.trans (τ_neg 0)
  have lim := hv.point hs
  let G (p : ℝ × Leb ⊤ R3) := exp p.1 • BoundedMild.velocity ν p.2 (τ p.1 - s) (exp p.1 • y)
  have eval {h : ℝ} {g : Leb ⊤ R3} (w : Profile)
      (hw : ι w = BoundedMild.solution ν g (τ h - s)) :
      G (h, g) = exp h • w (exp h • y) := by
    dsimp [G, BoundedMild.velocity]
    rw [← hw, contRep_bcfToLp]
  have sm : ContDiffAt ℝ ∞ G (0, ι (v s)) := by
    let k (p : ℝ × Leb ⊤ R3) := (τ p.1 - s, exp p.1 • y, p.2)
    have ck : ContDiffAt ℝ ∞ k (0, ι (v s)) := by unfold k τ; fun_prop
    have jp := BoundedMild.joint_velocity hν ⟨sub_pos.mpr st, (sol.step st (τ_neg 0)).1⟩ (exp 0 • y)
    exact contDiffAt_fst.exp.smul (jp.comp (f := k) (0, ι (v s)) ck)
  have d := sm.hasStrictFDerivAt (by simp)
  have near : ∀ᶠ k in 𝓝 0, s < τ k := by
    have ct : Continuous τ := by unfold τ; fun_prop
    exact (ct.tendsto 0).eventually (lt_mem_nhds st)
  refine ⟨fderiv ℝ G (0, ι (v s)) (1, 0), ?_, ?_⟩
  · -- Identify G on the limiting restart data.
    have q := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ (ι (v s)))
    refine (d.hasFDerivAt.comp_hasDerivAt 0 q).congr_of_eventuallyEq ?_
    exact near.mono fun k hk ↦ (eval _ (sol.step hk (τ_neg k)).2).symm
  · -- Compare two sequences with that common limit.
    obtain ⟨hh, ne⟩ := tendsto_nhdsWithin_iff.mp hh
    have lim := (ι).isometry.tendsto_nhds_iff.mp lim
    refine (secants d (hh.prodMk_nhds lim) (tendsto_const_nhds.prodMk_nhds lim)
      (c := fun j ↦ (h j)⁻¹) ?_).congr' ?_
    · exact tendsto_const_nhds.congr' (ne.mono fun j (hj : h j ≠ 0) ↦ by simp [hj])
    · filter_upwards [valid hz hs, hh.eventually near] with j hj hτ
      have e {k : ℝ} (hk : s < τ k) :=
        eval _ ((z j).mildSol hν hj ⟨hk.le, τ_neg k⟩)
      rw [Function.comp_apply, e hτ, e st, Real.exp_zero, one_smul, one_smul, τ_zero,
        Zoom.W, Zoom.rescale, show exp (h j) ^ 2 * (-1 / 2) = τ (h j) by unfold τ; ring]
      rfl

/-!
## Stationary slices

Paper IV, separation at nearby scales (`prop:anc-sep`): Liouville step.
As there we give the Tsai-type maximum principle argument directly.

* `profile`: if derivative in scale vanishes, the §ANCIENT solution
  yields a stationary profile at $s=-1 / 2$. Locally in time it's the
  velocity of a mild solution from $s=-1$. So smooth, with smooth
  pressure, and spatial derivatives all bounded on the slice.
  Then just differentiate along the scaling curve. We don't have
  to show a whole flow stationary.
* `Stationary.constant`: such a profile is constant.
  Following the paper take the head $B=p+|W|^2/2+y·W$; compute
  $LB=ν|ω|^2$ where $ω=\mathrm{curl}\,W$, $L=νΔ-(y+W)·∇$.
  We use the gradient identity
  $$∇ B = νΔ W + (y+W)×ω$$
  both for this computation and to avoid estimating the pressure
  separately. It shows that **radial** derivatives of $B$ are bounded,
  so $B$ grows at most linearly.
  Hence the quadratic barrier and strong maximum principle still apply
  to give constant $B$ (`Confine.elliptic`). Thus $ω=0$. Now $W$ is
  bounded harmonic so constant.
* The decay bound of our setting therefore forces zero.
-/

namespace Liouville

/-- Stationary profile equation. -/
structure Stationary (ν : ℝ) (W : R3 → R3) (p : R3 → ℝ) : Prop where
  velocity : ContDiff ℝ ∞ W
  pressure : ContDiff ℝ ∞ p
  bounded : BoundedContDiff 2 W
  div : coordDivergence W = 0
  eqn (y) : W y + fderiv ℝ W y y =
    ν • coordLaplacian W y - advect W W y - grad p y

def head (W : R3 → R3) (p : R3 → ℝ) :=
  fun y => p y + dot (W y) (W y) / 2 + dot y (W y)

def drift (W : R3 → R3) := fun y => y + W y

namespace Stationary

variable {W : R3 → R3} {p : R3 → ℝ}
  (h : Stationary ν W p)

include h

lemma smooth : ContDiff ℝ ∞ (head W p) :=
  (h.pressure.add ((contDiff_dot h.velocity h.velocity).div_const _)).add
    (contDiff_dot contDiff_id h.velocity)

omit h in
private lemma curl_id (y : R3) : curl (fun x => x) y = 0 := by
  simp [curl, partialDeriv_id]

lemma curl_drift (y) : curl (drift W) y = curl W y := by
  unfold drift
  rw [curl_op.add differentiableAt_fun_id
    (h.velocity.differentiable (by decide) y), curl_id, zero_add]

lemma gradient (y) : grad (head W p) y =
    ν • coordLaplacian W y + cross (drift W y) (curl W y) := by
  have dp := h.pressure.differentiable (by decide) y
  have d := h.velocity.differentiable (by decide) y
  have id : DifferentiableAt ℝ (fun y => y) y := differentiableAt_fun_id
  have dk := ((contDiff_dot h.velocity h.velocity).div_const 2).differentiable (by decide) y
  unfold head
  rw [grad_op.add (dp.fun_add dk) (differentiableAt_dot id d), grad_op.add dp dk]
  -- Express the gradient of the last term using the two advections.
  have ee := advect_symm id d
  rw [advect_eq_fderiv, advect_eq_fderiv, fderiv_fun_id, ContinuousLinearMap.id_apply,
    curl_id, cross_zero_left, add_zero, add_comm (fderiv ℝ W y y), h.eqn,
    advect_self d] at ee
  rw [eq_sub_of_add_eq' ee.symm, cross_skew (drift W y), drift, cross_add_right]
  abel

lemma curl_twice (y) : curl (curl W) y = -coordLaplacian W y := by
  rw [curl_curl ((h.velocity.of_le (by decide)).contDiffAt),
    h.div, grad_op.zero, Pi.zero_apply, zero_sub]

lemma lap_head (y) : coordLaplacian (head W p) y =
    ‖curl W y‖ ^ 2 + dot (drift W y) (coordLaplacian W y) := by
  have wind : ContDiff ℝ ∞ (drift W) := contDiff_id.add h.velocity
  have d := wind.differentiable (by decide) y
  have c := (contDiff_curl h.velocity (k := 1) (by decide)).differentiable (by decide) y
  have l : DifferentiableAt ℝ (fun x => ν • coordLaplacian W x) y :=
    ((contDiff_coordLaplacian h.velocity (m := 1)
      (by decide)).differentiable (by decide) y).const_smul ν
  rw [← coordDivergence_grad ((h.smooth.of_le (by decide)).contDiffAt), funext h.gradient,
    coordDivergence_op.add l (differentiableAt_cross d c),
      coordDivergence_op.const_smul, coordDivergence_cross d c,
    ← coordDivergence_op.coordLaplacian_comm
      ((h.velocity.of_le (by decide)).contDiffAt), h.div, coordLaplacian_zero,
    Pi.zero_apply, smul_zero, zero_add, h.curl_twice, h.curl_drift, dot_self,
    dot_neg_right, sub_neg_eq_add]

omit h in
private lemma cross_perp (v w : R3) : dot (cross v w) v = 0 := by
  rw [dot_comm, ← dot_cross, cross_self_eq_zero]
  simp

lemma identity (y) :
    Confine.L ν (drift W y) (head W p) y = ν * ‖curl W y‖ ^ 2 := by
  rw [Confine.L, h.lap_head, h.gradient, dot_add_left, dot_smul_left,
    cross_perp, add_zero, dot_comm, mul_add, add_sub_cancel_right]

/-- In radial derivatives the linearly growing term in the gradient cancels. -/
lemma growth (z : R3) : ∃ C, ∀ y, head W p (z + y) - head W p z ≤ C * ‖y‖ := by
  let F := fun x => ν • coordLaplacian W x + cross (z + W x) (curl W x)
  have c : BoundedContDiff 0 (curl W) := (h.bounded.order (by decide)).curl
  have b : BoundedContDiff 0 F := (h.bounded.coordLaplacian.const_smul ν).add
    (((BoundedContDiffOn.const z).add (h.bounded.order (by decide))).cross c)
  refine ⟨bcNorm 0 F, fun y => ?_⟩
  have der (r : ℝ) :
      HasDerivAt (fun t => head W p (z + t • y)) (dot (F (z + r • y)) y) r := by
    have d : HasDerivAt (fun t => z + t • y) y r := by
      simpa using ((hasDerivAt_id' r).smul_const y).const_add z
    have g := (h.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r d
    rw [← dot_grad_real, h.gradient, drift,
      show z + r • y + W (z + r • y) = r • y + (z + W (z + r • y)) by abel,
      cross_add_left, dot_add_left,
      dot_add_left, cross_smul_left, dot_smul_left r, cross_perp, mul_zero,
      zero_add, ← dot_add_left] at g
    exact g
  have bound (r : ℝ) :=
    (norm_dot_le (F (z + r • y)) y).trans (mul_le_mul_of_nonneg_right
      (b.norm_le trivial) (norm_nonneg _))
  have g := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (der r).hasDerivWithinAt) (fun r _ => bound r) (mem_univ 0) (mem_univ 1)
  rw [sub_zero, norm_one, mul_one, one_smul, zero_smul, add_zero] at g
  exact (le_abs_self _).trans g

lemma head_const (hν : 0 < ν) : ∀ y z, head W p y = head W p z := by
  refine Confine.elliptic (C := bcNorm 2 W) (b := drift W) hν
    (h.smooth.of_le (by decide)) (fun z => ?_) (fun z => ?_) h.growth
  · rw [h.identity]
    exact mul_nonneg hν.le (sq_nonneg _)
  · simpa [drift] using h.bounded.norm_le (x := z) trivial

lemma curl_zero (hν : 0 < ν) : curl W = 0 := by
  funext y
  have m := Confine.nonpos (b := drift W y) (x := y)
    hν (h.smooth.of_le (by decide))
    (Eventually.of_forall (fun z => (h.head_const hν z y).le))
  rw [h.identity] at m
  exact of_not_not fun ne => m.not_gt (mul_pos hν (sq_pos_of_pos (norm_pos_iff.mpr ne)))

/-- A smooth BC² stationary profile is constant. -/
theorem constant [HarmTheory] (hν : 0 < ν) : ∀ y z, W y = W z := by
  have pot : IsPotentialOn W univ := fun _ _ =>
    ⟨(h.velocity.of_le (by decide)).contDiffAt,
      Eventually.of_forall (congrFun h.div),
      Eventually.of_forall (congrFun (h.curl_zero hν))⟩
  exact pot.harm.liouville (fun y => h.bounded.norm_le trivial)

end Stationary

/-! ### From stationarity in scale -/

open BoundedMild

/-- If the derivative along the scaling curve vanishes. -/
private lemma curve {u : ℝ → R3 → R3} {σ : ℝ → ℝ} {y d : R3}
    (ht : HasDerivAt σ (-1) 0)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (σ 0, y))
    (hd : HasDerivAt (fun t => u t y) d (σ 0))
    (hz : HasDerivAt (fun h => Real.exp h • u (σ h) (Real.exp h • y)) 0 0) :
    u (σ 0) y + fderiv ℝ (u (σ 0)) y y = d := by
  have exp : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have c : HasDerivAt (fun h => Real.exp h • y) y 0 := by simpa using exp.smul_const y
  have e := exp.smul (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ht.prodMk c) (by simp))
  have a := e.unique hz
  simp only [Function.comp_apply, Real.exp_zero, one_smul, Function.uncurry_apply_pair] at a
  rw [show ((-1 : ℝ), y) = (0, y) - (1, 0) by simp, map_sub, ← fderiv_right_eq hu,
    ← fderiv_left_eq hu, show fderiv ℝ (fun t => u t y) (σ 0) 1 = d from hd.deriv] at a
  exact sub_eq_zero.mp (by rw [add_sub_assoc, add_comm]; exact a)

variable {v : ℝ → Profile}

theorem profile (hν : 0 < ν) (hv : Solution ν v)
    (hz : ∀ y, HasDerivAt (fun h => exp h • v (τ h) (exp h • y)) 0 0) :
    ∃ p, Stationary ν (v (-1 / 2)) p := by
  -- Read near time -1 / 2 as the evolution from -1.
  let f := bcfToLp ℝ (v (-1))
  have hf : Solenoidal f :=
    (hv.div _ (by norm_num : (-1 : ℝ) < 0)).congr (bcfToLp_ae ℝ _).symm
  have on {t} (h : t ∈ Ioo (-1) 0) :
      t - (-1) ∈ positiveTimes ν f ∧ velocity ν f (t - (-1)) = v t := by
    have s := hv.step h.1 h.2
    exact ⟨⟨sub_pos.mpr h.1, s.1⟩, by rw [velocity, ← s.2, contRep_bcfToLp]⟩

  have dt : HasDerivAt τ (-1) 0 :=
    (((Real.hasDerivAt_exp 0).pow 2).neg.div_const 2).congr_deriv (by norm_num)
  let σ (h) := τ h - (-1)
  have near : τ 0 ∈ Ioo (-1) 0 := by rw [τ_zero]; constructor <;> norm_num
  have ht : σ 0 ∈ positiveTimes ν f := (on near).1
  have flow := smoothFlowAt hν hf ht
  rw [← τ_zero, ← (on near).2]
  refine ⟨recoveredPressure ν (velocity ν f) (σ 0), slice hν ht, ?_, bc_slice hν ht 2,
    funext flow.free, ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      (flow.pressure y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  · intro y
    -- Insert velocity derivative from the PDE at elapsed time σ 0.
    refine curve (σ := σ) (dt.sub_const _) ((flow.smooth y).differentiableAt (by decide))
      (flow.pde y) ((hz y).congr_of_eventuallyEq ?_)
    filter_upwards [dt.continuousAt (isOpen_Ioo.mem_nhds near)] with h hh
    unfold σ
    rw [(on hh).2]

theorem zero [HarmTheory] (hν : 0 < ν) (hv : Solution ν v)
    (speed : ∀ s < 0, ∀ y, ‖v s y‖ ≤ B / (√(-s) + ‖y‖))
    (hz : ∀ y, HasDerivAt (fun h => exp h • v (τ h) (exp h • y)) 0 0) :
    v (-1 / 2) = 0 := by
  obtain ⟨_, h⟩ := profile hν hv hz
  ext y : 1
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ((tendsto_atTop_add_const_left (cocompact R3)
    (Real.sqrt (-(-1 / 2))) tendsto_norm_cocompact_atTop).const_div_atTop B)
  refine Eventually.of_forall (fun z => ?_)
  rw [h.constant hν y z]
  exact speed _ (by norm_num) z

end Liouville

/-! ## Conclusion of separation -/

/-- Nearby-scale lower bound. -/
public lemma separation [HarmTheory] (ν B : ℝ) (hν : 0 < ν) : Separation ν B := by
  unfold Separation
  by_contra! bad
  -- Find violations on growing balls. The W profiles are eventually in valid times.
  let R (j : ℕ) : ℝ := j + 1
  have hp j : 0 < R j := by unfold R; positivity
  have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose z small violation using fun j ↦ bad _ (inv_pos.mpr (hp j)) _ (hp j)
    _ (inv_pos.mpr (hp j)) _ (inv_pos.mpr (hp j))
  have hz : Shrinks z :=
    squeeze_zero (fun j ↦ (z j).pos.le) (fun j ↦ (small j).le) hR.inv_tendsto_atTop
  have start := hz.start.eventually (eventually_lt_atBot (-1 / 2))
  choose! h bound flat using violation
  have hh : Tendsto h atTop (𝓝[≠] 0) := by
    have b := start.mono bound
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, b.mono fun _ hj ↦ hj.2.ne⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto _ _ (𝓝 0) by simpa using hR.inv_tendsto_atTop.neg)
      tendsto_const_nhds (b.mono fun _ hj ↦ hj.1.le) (b.mono fun _ hj ↦ hj.2.le)
  obtain ⟨b, hb, e⟩ := extract ν hν
  obtain ⟨φ, hφ, v, hv, sol, speed, low⟩ := e B z hz
  suffices v (-1 / 2) = 0 by
    specialize low (-1 / 2) (by norm_num)
    rw [this, norm_zero] at low
    exact not_lt.mpr low (by norm_num; positivity)
  -- Need zero scale derivative. Compare at the violating scales.
  have m := hφ.tendsto_atTop
  refine Liouville.zero hν sol speed fun y ↦ ?_
  obtain ⟨d, hd, lim⟩ := quotient hν (z := z ∘ φ) (hz.comp m) hv sol y (hh.comp m)
  suffices d = 0 from this ▸ hd
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto lim.norm (hR.inv_tendsto_atTop.comp m) ?_)
  filter_upwards [m.eventually start, (hR.comp m).eventually (eventually_gt_atTop ‖y‖)] with j hj hy
  rw [norm_smul, norm_inv, Real.norm_eq_abs, Function.comp_apply,
    inv_mul_le_iff₀ (abs_pos.mpr (bound _ hj).2.ne), mul_comm]
  exact flat _ hj y (mem_ball_zero_iff.mpr hy)

end AncientLimits.Extract

end

end OAI.MathematicalPhysics.NavierStokes
