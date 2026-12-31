module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalFlow.PolynomialApproximation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalFlow.Stream
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seeley.SmoothExtensionOffIntervalInTime
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Set Filter Metric
open scoped ContDiff Topology
open scoped FastNormed FastVector

namespace LocalFlow

/-! ## Geometry -/

theorem enlarge {a : R3} {r} (hr : 0 ≤ r) {U} (hU : IsOpen U)
    (h : closedBall a r ⊆ U) : ∃ R, r < R ∧ closedBall a R ⊆ U := by
  obtain ⟨δ, hδ, h'⟩ := (isCompact_closedBall ..).exists_cthickening_subset_open hU h
  rw [cthickening_closedBall hδ.le hr] at h'
  exact ⟨_, by linarith, h'⟩

-- Removing a closed ball from inside a connected open set preserves
-- connectedness: fill in any locally constant Bool by a constant
-- inside a slightly larger ball.
theorem remove_ball {a : R3} {r} (hr : 0 ≤ r) {U}
    (hU : IsOpen U) (hu : IsPreconnected U) (h : closedBall a r ⊆ U) :
    IsPreconnected (U \ closedBall a r) := by
  obtain ⟨R, hR, hRU⟩ := enlarge hr hU h
  apply isPreconnected_of_forall_constant
  rintro f hf x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  rw [mem_closedBall, not_le] at hx' hy'
  obtain ⟨ρ, hρ, hlt⟩ := exists_between (lt_min hR (lt_min hx' hy'))
  obtain ⟨hρR, hlt⟩ := lt_min_iff.mp hlt
  have hs : sphere a ρ ⊆ U \ closedBall a r := by
    intro z hz
    rw [mem_sphere] at hz
    exact ⟨hRU (mem_closedBall.mpr (hz.trans_lt hρR).le),
      fun hz' ↦ hρ.not_ge (hz.symm.trans_le hz')⟩

  have rank : 1 < Module.rank ℝ R3 := by rw [← Module.finrank_eq_rank]; norm_num [R3, V]
  have hc := isConnected_sphere rank a (hr.trans hρ.le)
  obtain ⟨z, hz⟩ := hc.nonempty
  classical
  have hg : ContinuousOn ((ball a ρ).piecewise (fun _ ↦ f z) f) U := by
    refine ContinuousOn.piecewise ?_ continuousOn_const (hf.mono ?_)
    · intro w hw
      exact hc.isPreconnected.constant (hf.mono hs) hz (frontier_ball_subset_sphere hw.2)
    · rw [isOpen_ball.isClosed_compl.closure_eq]
      exact inter_subset_inter_right _ (compl_subset_compl.mpr (closedBall_subset_ball hρ))
  obtain ⟨hxρ, hyρ⟩ := lt_min_iff.mp hlt
  simpa [piecewise, hxρ.not_gt, hyρ.not_gt] using hu.constant hg hx hy

variable {ι : Type} {c : ι → R3} {r : ι → ℝ}

abbrev Apart (c : ι → R3) (r : ι → ℝ) : Prop :=
  Pairwise (Function.onFun Disjoint (fun i ↦ closedBall (c i) (r i)))

theorem Apart.shrink (ha : Apart c r) {R} (h : ∀ i, R i ≤ r i) : Apart c R :=
  fun _ _ hne ↦ (ha hne).mono (closedBall_subset_closedBall (h _))
    (closedBall_subset_closedBall (h _))

theorem exterior [Fintype ι] (hr : ∀ i, 0 ≤ r i) (ha : Apart c r) :
    IsPreconnected (⋃ i, closedBall (c i) (r i))ᶜ := by
  classical
  suffices ∀ s : Finset ι, IsPreconnected (⋃ i ∈ s, closedBall (c i) (r i))ᶜ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [isPreconnected_univ]
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, union_comm, compl_union, ← sdiff_eq]
    apply remove_ball (hr i) (s.finite_toSet.isClosed_biUnion
      (fun _ _ ↦ isClosed_closedBall)).isOpen_compl ih
    intro x hx h
    obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (ha (show i ≠ j from fun he ↦ hi (he ▸ hj))) hx hx'

theorem collars [Fintype ι] (hr : ∀ i, 0 ≤ r i) (ha : Apart c r)
    {U : ι → Set R3} (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, closedBall (c i) (r i) ⊆ U i) :
    ∃ δ : ℝ, 0 < δ ∧ Apart c (fun i ↦ r i + 5 * δ) ∧
      ∀ i, closedBall (c i) (r i + 5 * δ) ⊆ U i := by
  have hu' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (c i) (r i + 5 * δ) ⊆ U i := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨R, hR, h⟩ := enlarge (hr i) (ho i) (hu i)
    filter_upwards [Ioc_mem_nhdsGT (by linarith : 0 < (R - r i) / 5)] with δ hδ
    exact (closedBall_subset_closedBall (by linarith [hδ.2])).trans h
  have ha' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Apart c (fun i ↦ r i + 5 * δ) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦ ?_
    have h := (disjoint_closedBall_closedBall_iff (hr i) (hr j)).mp (ha hij)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (dist (c i) (c j) - r i - r j) / 10)] with δ hδ
    exact closedBall_disjoint_closedBall (by linarith [hδ.2])
  exact ((eventually_mem_nhdsWithin.and (ha'.and hu')).exists)

/-! ## Gluing on disjoint balls -/

/-- A family of cutoffs with disjoint outer balls. We use two such
patches in this proof (outer: glue potentials; inner: interpolate). -/
structure Patch (c : ι → R3) where
  b (i) : ContDiffBump (c i)
  apart : Apart c fun i ↦ (b i).rOut

namespace Patch

variable (p : Patch c)

abbrev K (i) := closedBall (c i) (p.b i).rOut
abbrev core (i) := ball (c i) (p.b i).rIn
def X := ⋃ i, p.K i
def U := ⋃ i, p.core i

theorem compact [Fintype ι] : IsCompact p.X := isCompact_iUnion fun _ ↦ isCompact_closedBall ..

theorem inner (i) : p.core i ⊆ p.K i :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (p.b i).rIn_lt_rOut.le)

theorem sub : p.U ⊆ p.X := iUnion_mono p.inner

theorem open_U : IsOpen p.U := isOpen_iUnion fun _ ↦ isOpen_ball

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : Q} {i : ι}

def cut (i : ι) (z : Q) : ℝ := p.b i z.2

theorem cd (i) : ContDiff ℝ ∞ (p.cut i) := (p.b i).contDiff.comp contDiff_snd

theorem cut_zero (hx : z.2 ∉ p.K i) : p.cut i z = 0 :=
  (p.b i).zero_of_le_dist (not_le.mp hx).le

variable [Fintype ι] (f : ι → Q → E)

def paste (z : Q) : E := ∑ i, p.cut i z • f i z

theorem zero (hx : z.2 ∉ p.X) : p.paste f z = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [p.cut_zero (fun h ↦ hx (mem_iUnion.mpr ⟨i, h⟩)), zero_smul]

theorem single (hx : z.2 ∈ p.K i) :
    p.paste f =ᶠ[𝓝 z] fun z ↦ p.cut i z • f i z := by
  have h : ∀ᶠ y : Q in 𝓝 z, ∀ j, j ≠ i → y.2 ∉ p.K j := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun hji ↦ ?_
    exact continuous_snd.continuousAt (isClosed_closedBall.isOpen_compl.mem_nhds
      (disjoint_left.mp (p.apart hji.symm) hx))
  filter_upwards [h] with y hy
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji ↦ by
    rw [p.cut_zero (hy j hji), zero_smul]

theorem on_core (hx : z.2 ∈ p.core i) : p.paste f z = f i z := by
  have hc : p.cut i z = 1 := (p.b i).one_of_mem_closedBall (ball_subset_closedBall hx)
  simpa [hc] using (p.single f (p.inner i hx)).self_of_nhds

/-- Glue the given potentials, extending to a globally smooth function. -/
theorem glue {S : ι → Set R3} (ho : ∀ i, IsOpen (S i)) (hs : ∀ i, p.K i ⊆ S i)
    {f : ι → Q → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (times ×ˢ S i)) :
    ∃ H : Q → ℝ, ContDiff ℝ ∞ H ∧
      (∀ t ∈ times, tsupport (fun x ↦ H (t, x)) ⊆ p.X) ∧
      ∀ i, EqOn H (f i) (times ×ˢ p.core i) := by
  have h : ContDiffOn ℝ ∞ (p.paste f) slab := by
    intro z hz
    by_cases hx : z.2 ∈ p.X
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hc := (hf i z ⟨hz.1, hs i hi⟩).mono_of_mem_nhdsWithin
        (near_slab ((ho i).mem_nhds (hs i hi)) fun _ h ↦ h)
      exact ((p.cd i).contDiffWithinAt.smul hc).congr_of_eventuallyEq_of_mem
        ((p.single f hi).filter_mono nhdsWithin_le_nhds) hz
    · exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem
        (near_slab (p.compact.isClosed.isOpen_compl.mem_nhds hx) fun _ h ↦ p.zero f h.2) hz
  obtain ⟨H, hc, he⟩ := Seeley.spacetime h p.compact fun t _ x hx ↦ p.zero f (z := (t, x)) hx
  refine ⟨H, hc, ?_, fun i z hz ↦ (he ⟨hz.1, trivial⟩).trans (p.on_core f hz.2)⟩
  intro t ht
  refine closure_minimal (fun x hx ↦ by_contra (fun h ↦ hx
    ((he (show (t, x) ∈ slab from ⟨ht, trivial⟩)).trans (p.zero f h)))) p.compact.isClosed

end Patch

/-! ## Approximation -/

/-- Can approximate with decaying flows, arbitrarily small force,
and curl and force zero on the approximation region. -/
def Approx (v : Q → R3) (X : Set R3) : Prop :=
  ∀ k ε, 0 < ε → ∃ B : Flow, Tails B.u ∧ Light k B.g ε ∧ Vacuous B.u B.g X ∧
    JetBoundOn k 2 1 (fun z ↦ v z - B.u z) (times ×ˢ X) ε

/-- Approximate by a polynomial field, then by a dilated emitter
(after adding a uniform stream), then localize the stream. -/
theorem approximate [KernelTheory] [HarmTheory] (he : SingleLayerEmission)
    {X} (hX : IsCompact X) {v} (hp : PolyApprox v X) :
    Approx v X := by
  intro k ε hε
  obtain ⟨R, hr, hx⟩ := hX.isBounded.subset_closedBall_lt 0 0
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨d, p, hp, h1⟩ := hp k _ hδ
  obtain ⟨F, w, ht, hf, hv, h2⟩ := dilate he hp k hr hδ
  obtain ⟨B, htB, hfB, hvB, h3⟩ := F.localize (k := k) ht R hδ
  refine ⟨B, htB, ?_, hvB X hx (hv.subset hx), ?_⟩
  · simpa using (hfB.add hf).weaken (B := ε) (by linarith)
  · have h := h1.add ((h2.add h3).subset (prod_mono_right hx))
    simpa using h.weaken (B := ε) (by linarith)

/-! ## Exact interpolation: the two cut-off potentials -/

namespace Patch

variable [Fintype ι] (p : Patch c)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The homotopy operators (starCurl and starGrad), glued.
def lift (L : R3 → (R3 → R3) → R3 → E) (v : Q → R3) :=
  p.paste fun i ↦ Bog.param (L (c i)) v

-- Smallness of the glued potential's derivative (D is curl or grad):
-- for sufficiently small joint jet of the input, get any desired small
-- joint jet bound, on the same closed balls. Also records smoothness.
theorem estimate {L : R3 → (R3 → R3) → R3 → E}
    (hL : ∀ c {r : ℝ}, 0 < r →
      Bog.On ℝ (L c) (closedBall c r) (closedBall c r) (Bog.totalCost * r) r)
    {D : (Q → E) → Q → R3} (hD : First D) (k : ℕ) {η} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ v : Q → R3, Smooth v →
      JetBoundOn (k + 1) 2 1 v (times ×ˢ p.X) δ →
      Smooth (p.lift L v) ∧ JetBoundOn k 2 1 (D (p.lift L v)) (times ×ˢ p.X) η := by
  choose M hM₀ hM using fun i ↦ jet_compact (isCompact_Icc.prod p.compact)
    (S := times ×ˢ p.X) (fun _ _ ↦ (p.cd i).contDiffAt) (k + 1)
  let R i := (p.b i).rOut
  -- If the ball is small the available estimate has a small width.
  -- Work at that width, then return to width 1 (we're in finite order).
  let s i := min (R i) 1
  let cost i δ := tax k * (M i * ((s i)⁻¹ ^ (k + 1) * ((Bog.totalCost * R i) * δ)))
  have hc : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, cost i δ < η := by
    refine eventually_all.mpr fun i ↦ ?_
    have h : ContinuousAt (cost i) 0 := by unfold cost; fun_prop
    exact h (gt_mem_nhds (by simpa [cost]))
  filter_upwards [hc] with δ hδ
  intro v hv hj
  constructor
  · intro z hz
    refine ContDiffAt.sum fun i _ ↦ (p.cd i).contDiffAt.smul ?_
    have h := hL (c i) (r := dist z.2 (c i) + 1) (by positivity)
    exact h.smooth_param (d := times) le_rfl
      (fun y hy ↦ hv y ⟨hy.1, trivial⟩) z ⟨hz.1, by simp⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz.2
    have hR : 0 < R i := (p.b i).rOut_pos
    have hs : 0 < s i := lt_min hR one_pos
    have h0 := hj.subset (prod_mono_right (subset_iUnion p.K i))
    have h1 := (hL (c i) hR).jetOn_param le_rfl hs.le (min_le_left ..)
        (h0.shrink (min_le_right ..)) z ⟨hz.1, hi⟩
    have h2 := h1.scale ((one_le_inv₀ hs).mpr (min_le_right ..))
    rw [inv_mul_cancel₀ hs.ne'] at h2
    have h3 := (hM i z hz).smul h2
    exact (hD.jet (h3.congr (p.single _ hi))).weaken (hδ i).le

theorem local_slice (L : R3 → (R3 → R3) → R3 → E) (v : Q → R3) (t : ℝ)
    {i x} (hx : x ∈ p.core i) :
    (fun y ↦ p.lift L v (t, y)) =ᶠ[𝓝 x] L (c i) (fun y ↦ v (t, y)) :=
  eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ p.on_core _ (z := (t, y)) hy

-- On each inner ball we just have the radial homotopy.
theorem reproduce {v : Q → R3} (hv : Smooth v)
    (hd : ∀ z ∈ times ×ˢ p.X, divX v z = 0 ∧ curlX v z = 0) :
    ∀ z ∈ times ×ˢ p.U, curlX (p.lift starCurl v) z = v z ∧
      gradX (p.lift starGrad v) z = v z := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  let w y := v (t, y)
  have hw : Bog.C 1 w (segment ℝ (c i) x) :=
    fun y _ ↦ ((hv.space ht).of_le (by decide)).contDiffAt
  have hx' := p.inner i hi
  have hr := (p.b i).rOut_pos
  have h y (hy : y ∈ p.K i) : coordDivergence w y = 0 ∧ curl w y = 0 :=
    hd (t, y) ⟨ht, mem_iUnion.mpr ⟨i, hy⟩⟩
  constructor
  · refine (curl_op.congr (p.local_slice _ v t hi)).trans ?_
    rw [Bog.curl_starCurl hw, (Bog.starDiv_est ℝ _ hr).eq_zero
      (fun y hy ↦ (h y hy).1) hx', Pi.zero_apply, sub_zero]
  · refine (grad_op.congr (p.local_slice _ v t hi)).trans ?_
    rw [Bog.grad_starGrad hw, (Bog.starCurl_est ℝ _ hr).eq_zero
      (fun y hy ↦ (h y hy).2) hx', Pi.zero_apply, sub_zero]

end Patch

/-! ## A flow from two potentials -/

section

def ZeroOn {E : Type} [Zero E] (v : Q → E) (S : Set R3) : Prop :=
  ∀ z ∈ times ×ˢ S, v z = 0

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ZeroOn.op {S} {v : Q → E} (h : ZeroOn v S) (hS : IsOpen S) (hv : Smooth v)
    {D : (Q → E) → Q → F} (hD : First D) : ZeroOn (D v) S := by
  intro z hz
  have hj := jet_zero (k := 1) hv (z := z) ⟨hz.1, trivial⟩ (hS.mem_nhds hz.2) h
  simpa using (hD.jet hj).norm_le

theorem cd2 {v : Q → E} (hv : Smooth v) {t} (ht : t ∈ times) x :
    ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x :=
  ((hv.space ht).of_le (by decide)).contDiffAt

-- For velocity a = curl A and total head -dt ψ, this will
-- be the force (with b = grad ψ).
def residual (a b : Q → R3) (z : Q) :=
  dt (fun z ↦ a z - b z) z + cross (curlX a z) (a z)

/-- Prepare to correct by superposition: build just the increment
as a flow first. It has zero curl and force on open sets where a = b
(for all times). -/
theorem correction_flow {X} (hX : IsCompact X)
    {A ψ} (hA : Smooth A) (hψ : Smooth ψ) (hAo : ZeroOn A Xᶜ) (hψo : ZeroOn ψ Xᶜ)
    {U} (hU : IsOpen U) (he : EqOn (curlX A) (gradX ψ) (times ×ˢ U)) :
    ∃ C : Flow, C.u = curlX A ∧ C.g = residual (curlX A) (gradX ψ) ∧ Tails C.u ∧
      Vacuous C.u C.g U ∧ Vacuous C.u C.g Xᶜ ∧ ZeroOn C.u Xᶜ := by
  let a := curlX A
  let b := gradX ψ
  have ha : Smooth a := first_curl.smooth hA
  have hb : Smooth b := first_grad.smooth hψ
  have hp := first_dt.smooth hψ
  have hg : Smooth (residual a b) :=
    (first_dt.smooth (ha.sub hb)).add ((first_curl.smooth ha).cross ha)
  have vac {S} (hS : IsOpen S) (hab : EqOn a b (times ×ˢ S)) :
      Vacuous a (residual a b) S := by
    have hoff : ZeroOn (fun z ↦ a z - b z) S := fun _ hz ↦ sub_eq_zero.mpr (hab hz)
    intro z hz
    have hc : curlX a z = 0 := by
      have hz' : z ∈ slab := ⟨hz.1, trivial⟩
      have h := hoff.op hS (ha.sub hb) first_curl z hz
      rw [first_curl.sub (ha.diff hz') (hb.diff hz'), sub_eq_zero] at h
      exact h.trans (curl_grad (cd2 hψ hz.1 z.2))
    simp [hc, residual, hoff.op hS (ha.sub hb) first_dt z hz]
  have ho := hX.isClosed.isOpen_compl
  have hao : ZeroOn a Xᶜ := hAo.op ho hA first_curl
  have hbo : ZeroOn b Xᶜ := hψo.op ho hψ first_grad
  have hv := vac ho (fun z hz ↦ (hao z hz).trans (hbo z hz).symm)
  refine ⟨⟨a, fun z ↦ 0 - dt ψ z, residual a b, ha, (Smooth.const 0).sub hp, hg,
    ?_, ?_, ?_⟩, rfl, rfl, Tails.of_support hX ha hao, vac hU he, hv, hao⟩
  · exact fun z hz ↦ coordDivergence_curl (u := fun x ↦ A (z.1, x))
      (x := z.2) (𝕜 := ℝ) (cd2 hA hz.1 z.2)
  · intro z hz
    rw [residual, first_grad.sub (differentiableAt_const 0) (hp.diff hz), first_grad.const,
      grad_dt hψ hz, first_dt.sub (ha.diff hz) (hb.diff hz)]
    change _ + (0 - dt b z) = _
    abel
  · obtain ⟨R, hR⟩ := hX.exists_bound_of_continuousOn continuousOn_id
    exact ⟨R, hv.subset (fun x hx hx' ↦ (hR x hx').not_gt hx)⟩

end

/-! ## Exact interpolation: superpose and estimate -/

/-- From approximation of a potential flow on disjoint closed balls,
get exact interpolation on slightly smaller balls. -/
theorem correct [Fintype ι] (p : Patch c)
    {v : Q → R3} (hv : Smooth v)
    (hd : ∀ z ∈ times ×ˢ p.X, divX v z = 0 ∧ curlX v z = 0)
    (hap : Approx v p.X) (k : ℕ) {ε} (hε : 0 < ε) :
    ∃ F : Flow, Tails F.u ∧ Vacuous F.u F.g p.U ∧ EqOn F.u v (times ×ˢ p.U) ∧
      Light k F.g ε := by
  -- Set η, tolerance for the corrections in joint jets.
  obtain ⟨R, hr, hR⟩ := p.compact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨M, hm, hM⟩ := jet_compact (isCompact_Icc.prod p.compact)
    (fun z hz ↦ hv z ⟨hz.1, trivial⟩) (k + 1)
  let rate η := tax k * (η + η) + tax k * η * η +
    tax k * (M + η) * η + tax k * η * (M + η)
  have hc : ContinuousAt (fun η ↦ η + rate η * mass (1 + R)) 0 := by unfold rate; fun_prop
  obtain ⟨η, hη, hcost⟩ := ((frequently_gt_nhds 0).and_eventually
    (hc.eventually (gt_mem_nhds (a := ε) (by simpa [rate])))).exists
  -- Set δ ≤ η, tolerance for discrepancy to achieve that correction tolerance.
  have ha := p.estimate (Bog.starCurl_est ℝ) first_curl (k + 1) hη
  have hb := p.estimate (Bog.starGrad_est ℝ) first_grad (k + 1) hη
  have hle : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≤ η := ge_mem_nhds hη
  obtain ⟨δ, hδ, hδη, ha, hb⟩ :=
    ((frequently_gt_nhds 0).and_eventually (hle.and (ha.and hb))).exists
  obtain ⟨B, ht, hf, hvac, hj⟩ := hap (k + 2) δ hδ
  -- Both radial potentials solve exactly.
  have hw := hv.sub B.smooth_u
  obtain ⟨hA, hja⟩ := ha _ hw hj
  obtain ⟨hψ, hjb⟩ := hb _ hw hj
  have he := p.reproduce hw (fun z hz ↦ by
    have hz' : z ∈ slab := ⟨hz.1, trivial⟩
    rw [first_div.sub (hv.diff hz') (B.smooth_u.diff hz'),
      first_curl.sub (hv.diff hz') (B.smooth_u.diff hz')]
    simp [(hd z hz).1, (hd z hz).2, B.div z hz', (hvac z hz).1])
  obtain ⟨C, hu, hg, ht', hvac', ho, huO⟩ :=
    correction_flow p.compact hA hψ
      (fun _ hz ↦ p.zero _ hz.2) (fun _ hz ↦ p.zero _ hz.2)
      p.open_U (fun z hz ↦ (he z hz).1.trans (he z hz).2.symm)
  refine ⟨B.merge C 0, ?_, B.merged_vac C 0 (hvac.subset p.sub) hvac', ?_, ?_⟩
  · change Tails (fun z ↦ B.u z - 0 + C.u z)
    simpa using ht.add ht'
  · intro z hz
    change B.u z - 0 + C.u z = _
    rw [sub_zero, hu, (he z hz).1]
    exact add_sub_cancel ..
  -- The increment lives in X. No need to control the old flow outside.
  suffices h : Light k (B.increment C 0) (rate η * mass (1 + R)) from
    ((((hf.order (by omega)).weaken hδη).add h).weaken hcost.le)
  refine Light.of_support p.compact.isClosed hr.le
    (fun _ hx ↦ mem_closedBall_zero_iff.mp (hR hx))
    (B.smooth_increment C 0) ?_ ?_ ?_
  · intro z hz
    simp [Flow.increment, huO z hz, (ho z hz).1, (ho z hz).2]
  · have := tax_pos k; unfold rate; positivity
  -- Pay the residual from the correction flow plus both interactions.
  -- (One actually vanishes by the vacuum hypothesis.)
  have hjB : JetBoundOn (k + 1) 2 1 B.u (times ×ˢ p.X) (M + η) := by
    simpa using hM.sub ((hj.weaken hδη).order (Nat.le_succ _))
  intro z hz
  have ha := hja z hz
  have hb := hjb z hz
  have hB := hjB z hz
  have hc := first_curl.jet ha
  have ha' := ha.order (Nat.le_succ _)
  unfold Flow.increment
  simp only [hu, hg, sub_zero]
  have hr := (first_dt.jet (ha.sub hb)).add (hc.cross ha')
  exact (hr.add ((first_curl.jet hB).cross ha')).add (hc.cross (hB.order (Nat.le_succ _)))

end LocalFlow

open LocalFlow

/-! ## Putting it together -/

/-- Paper II Theorem 1.1 follows from the formal Theorem 1.2
(including the decay estimates recorded there). -/
public theorem prescribed_of_emission [KernelTheory] [HarmTheory] [EmissionTheorem] :
    PrescribedLocalFlows := by
  intro m a r h
  dsimp only
  intro hr ha hdata k ε hε
  choose U ho hu hh hl using hdata
  obtain ⟨δ, hδ, hsep, hU⟩ := collars hr ha ho hu
  -- Collars, from inside out:
  -- inner patch p (to correct), Runge set Y, outer patch q (to glue).
  let p : Patch a := {
    b i := ⟨r i + δ, r i + 2 * δ, by linarith [hr i], by linarith⟩
    apart := hsep.shrink fun _ ↦ by dsimp; linarith }
  let Y := ⋃ i, closedBall (a i) (r i + 3 * δ)
  let q : Patch a := {
    b i := ⟨r i + 4 * δ, r i + 5 * δ, by linarith [hr i], by linarith⟩
    apart := hsep }
  have hb (x) (hx : x ∈ p.X) : ball x δ ⊆ Y := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine ball_subset_closedBall.trans ((closedBall_subset_closedBall' ?_).trans
      (subset_iUnion (fun j ↦ closedBall (a j) (r j + 3 * δ)) i))
    have : dist x (a i) ≤ r i + 2 * δ := hi
    linarith
  have hY : IsCompact Y := isCompact_iUnion fun _ ↦ isCompact_closedBall ..
  have hYq : Y ⊆ q.U :=
    iUnion_mono fun _ ↦ closedBall_subset_ball (by dsimp [q]; linarith)
  have conn : IsPreconnected Yᶜ :=
    exterior (fun i ↦ by linarith [hr i]) (hsep.shrink (fun _ ↦ by linarith))

  -- Single potential for all balls.
  obtain ⟨H, hc, hs, hloc⟩ := q.glue ho hU hh
  have localEq (i) {t} (ht : t ∈ times) {x} (hx : x ∈ q.core i) :
      (fun y ↦ H (t, y)) =ᶠ[𝓝 x] h i t :=
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
      hloc i (show (t, y) ∈ times ×ˢ q.core i from ⟨ht, hy⟩)
  have harm t (ht : t ∈ times) x (hx : x ∈ q.U) : coordLaplacian (fun y ↦ H (t, y)) x = 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (eventuallyEq_coordLaplacian_eq (localEq i ht hi)).trans (hl i t ht x (hU i (q.inner i hi)))

  -- Approximate on the inner patch; then interpolate exactly on its core.
  have poly := polynomial hc q.compact hs q.open_U harm hY hYq conn hδ hb
  have hap := approximate EmissionTheorem.statement p.compact poly
  have sm := Smooth.of_contDiff hc
  have hd z (hz : z ∈ times ×ˢ p.X) :
      divX (gradX H) z = 0 ∧ curlX (gradX H) z = 0 := by
    have hx : z.2 ∈ q.U := hYq (hb z.2 hz.2 (mem_ball_self hδ))
    have h2 := cd2 sm hz.1 z.2
    exact ⟨(coordDivergence_grad h2).trans (harm z.1 hz.1 z.2 hx), curl_grad h2⟩
  obtain ⟨η, hη, hsmall⟩ := small_forceNorm k hε
  obtain ⟨B, ht, hv, hi, hf⟩ := correct p (first_grad.smooth sm) hd hap (2 * k) hη

  -- Read off the requirements.
  have hz (i) : closedBall (a i) (r i) ⊆ p.U :=
    (closedBall_subset_ball (by dsimp [p]; linarith)).trans (subset_iUnion p.core i)
  refine ⟨_, _, _, B.solution, ht.energy, ?_, ?_, hsmall _ hf⟩
  · intro i t ht x hx
    have hx' : x ∈ q.core i := closedBall_subset_ball (by dsimp [q]; linarith) hx
    exact (hi (show (t, x) ∈ times ×ˢ p.U from ⟨ht, hz i hx⟩)).trans
      (grad_op.congr (localEq i ht hx'))
  · obtain ⟨R, hR⟩ := B.supp
    refine ⟨closedBall 0 R \ p.U, (isCompact_closedBall ..).diff p.open_U,
      fun i ↦ disjoint_left.mpr fun _ hx h ↦ hx.2 (hz i h), ?_⟩
    intro t ht x hx
    by_cases h : x ∈ p.U
    · exact (hv (t, x) ⟨ht, h⟩).symm
    · have hx' : x ∉ closedBall 0 R := fun hx' ↦ hx ⟨hx', h⟩
      exact (hR (t, x) ⟨ht, by simpa using hx'⟩).symm

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
