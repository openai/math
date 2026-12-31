module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Compactness of causal segments

Affine future-causal segments (zero allowed) in a fixed compact set `K`
with a temporal function. In a C¹ metric these form a compact set
(`beam_compact`); the topology controls the velocities through both endpoints.

To see this, bound the speed on every such segment by a fixed constant.
Writing τ for a suitable multiple of the temporal function, we have
`‖v‖ ≤ τ'` and `‖v'‖ ≤ τ'‖v‖`. Now τ is bounded; Grönwall comparing
`v` at any two times gives a uniform bound by the integral of τ'.

The rest is standard Ascoli; we include a short proof of compactness
of sets of solutions of a continuous ODE.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open SmoothBranching
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise unitInterval

@[expose] public section

abbrev Phase := V 4 × V 4
abbrev Arc := C(I, Phase)

/-- Position at parameter in [0,1] (extended constantly). -/
def Arc.x (a : Arc) (t : ℝ) := (a (pathProj t)).1

/-- (Formal) velocity at parameter in [0,1] (extended constantly). -/
def Arc.v (a : Arc) (t : ℝ) := (a (pathProj t)).2

/-- Geodesic vector field. -/
def spray (g : Lor (flat 4)) (p : Phase) : Phase :=
  (p.2, -Coord.christApply g.mat p.1 p.2 p.2)

/-- Causal geodesic segment. -/
structure Beam (g : Lor (flat 4)) (K : Set (V 4)) (a : Arc) : Prop where
  mem : ∀ t, a.x t ∈ K
  causal : ∀ t, g.causal (a.x t) (a.v t)
  deriv : PathDeriv a (spray g ∘ a)

lemma Arc.cx : Continuous (Function.uncurry Arc.x) :=
  (continuous_fst.eval (continuous_projIcc.comp continuous_snd)).fst

lemma Arc.cv : Continuous (Function.uncurry Arc.v) :=
  (continuous_fst.eval (continuous_projIcc.comp continuous_snd)).snd

variable {g : Lor (flat 4)} {K : Set (V 4)} {a : Arc} {t : ℝ}

lemma Beam.dx (h : Beam g K a) (ht : t ∈ I) :
    HasDerivWithinAt a.x (a.v t) I t :=
  (h.deriv.hasDerivWithinAt t ht).fst

lemma Beam.dv (h : Beam g K a) (ht : t ∈ I) :
    HasDerivWithinAt a.v (-Coord.christApply g.mat (a.x t) (a.v t) (a.v t)) I t :=
  (h.deriv.hasDerivWithinAt t ht).snd

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : Set E} {f : E → E}

lemma closed_sol (hk : IsClosed K) (hf : ContinuousOn f K) :
    IsClosed {a : C(I, E) | (∀ t, a t ∈ K) ∧ PathDeriv a (f ∘ a)} := by
  let D := {a : C(I, E) | ∀ t, a t ∈ K}
  have hc : IsClosed D := by
    rw [show D = _ from ofPred_forall ..]
    exact isClosed_iInter (fun t => hk.preimage (continuous_eval_const t))
  let v (a : D) : C(I, E) := ⟨_, hf.comp_continuous a.val.continuous a.property⟩
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry _
    (hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)
      (fun z => z.1.property z.2))
  have h0 : Continuous (fun a : D => ContinuousMap.const I (a.val 0)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_subtype_val.comp continuous_fst).eval continuous_const)
  convert hc.isClosedMap_subtype_val _ (isClosed_eq continuous_subtype_val
    (h0.add (pathPrimitive.continuous.comp hv))) using 1
  symm
  ext a
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ ⟨b.2, (eq_pathPrimitive_iff.mp hb).1⟩,
    fun h => ⟨⟨a, h.1⟩, eq_pathPrimitive_iff.mpr ⟨h.2, rfl⟩, rfl⟩⟩

lemma compact_sol (hk : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact {a : C(I, E) | (∀ t, a t ∈ K) ∧ PathDeriv a (f ∘ a)} := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hf
  let e := (ContinuousMap.isometryEquivBoundedOfCompact I E).toHomeomorph
  refine e.isCompact_image.mp (BoundedContinuousFunction.arzela_ascoli₂ K hk _
    (e.isClosedMap _ (closed_sol hk.isClosed hf)) ?_ ?_)
  · rintro _ t ⟨a, ha, rfl⟩
    exact ha.1 t
  refine (LipschitzWith.uniformEquicontinuous _ M.toNNReal ?_).equicontinuous
  rintro ⟨_, a, ha, rfl⟩
  have h := (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    ha.2.hasDerivWithinAt (C := M.toNNReal) fun _ _ =>
      NNReal.coe_le_coe.mp ((hM _ (ha.1 _)).trans (Real.le_coe_toNNReal M))
  intro x y
  simpa only [Function.comp_apply, pathProj_coe] using! h x.2 y.2

/-! ## Speed comparison -/

open SmoothBranching.Billing

lemma ftc {f f' : ℝ → E} {S : Set ℝ} {a b : ℝ}
    (hd : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hc : ContinuousOn f' S)
    (hs : uIcc a b ⊆ S) : ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun _ hx => ((hd _ (hs hx)).mono hs).continuousWithinAt)
    (fun _ hx => ((hd _ (hs (Ioo_subset_Icc_self hx))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs)).hasDerivWithinAt)
    (hc.mono hs).intervalIntegrable

lemma compare {f f' : ℝ → E} (hd : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hc : ContinuousOn f' I) {w : ℝ → ℝ}
    (hw : Rate 0 1 w) (hh : ∀ x ∈ I, ‖f' x‖ ≤ w x * ‖f x‖)
    {B : ℝ} (hb : charge 0 1 w ≤ B) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖f t‖ ≤ Real.exp B * ‖f s‖ := by
  have sub : uIcc s t ⊆ I := ordConnected_Icc.uIcc_subset hs ht
  rw [show I = uIcc 0 1 from (uIcc_of_le zero_le_one).symm] at hs ht
  have hv : ∀ x ∈ uIcc s t, ‖f x‖ ≤ ‖f s‖ + charge s x (fun z => ‖f' z‖) := by
    intro x hx
    apply (norm_le_insert' (f x) (f s)).trans
    rw [← ftc hd hc ((uIcc_subset_uIcc_left hx).trans sub)]
    exact add_le_add_right (norm_integral_le_charge ..) _
  have h := gronwall ((hc.mono sub).norm) hv (hw.part hs ht)
    (.const s t (le_refl 0)) (fun x hx => by simpa only [add_zero] using hh x (sub hx))
  rw [charge_const, mul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((hw.part_le hs ht).trans hb)) (norm_nonneg _))

lemma estimates {f f' : ℝ → E} (hd : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hc : ContinuousOn f' I)
    {d w : ℝ → ℝ} (dd : ∀ x ∈ I, HasDerivWithinAt d (w x) I x)
    (cw : ContinuousOn w I)
    (h : ∀ x ∈ I, ‖f x‖ ≤ w x ∧ ‖f' x‖ ≤ w x * ‖f x‖)
    {B : ℝ} (hb : d 1 - d 0 ≤ B) {t : ℝ} (ht : t ∈ I) :
    ‖f t‖ ≤ Real.exp B * B ∧ ∀ s ∈ I, ‖f t‖ ≤ Real.exp B * ‖f s‖ := by
  have sub : uIcc 0 1 ⊆ I := (uIcc_of_le zero_le_one).subset
  have hw : Rate 0 1 w := ⟨cw.mono sub, fun _ hx => (norm_nonneg _).trans (h _ (sub hx)).1⟩
  rw [← ftc dd cw sub, ← charge_of_le zero_le_one] at hb
  have cmp s (hs : s ∈ I) := compare hd hc hw (fun _ hx => (h _ hx).2) hb hs ht
  refine ⟨?_, cmp⟩
  calc
    _ = charge 0 1 (fun _ => ‖f t‖) := by simp [charge_const]
    _ ≤ charge 0 1 (fun x => Real.exp B * w x) :=
      charge_mono continuousOn_const (continuousOn_const.mul hw.cont) fun x hx =>
        (cmp _ (sub hx)).trans (mul_le_mul_of_nonneg_left (h _ (sub hx)).1 (Real.exp_pos B).le)
    _ ≤ _ := by
      rw [charge_mul]
      exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end

variable {g : Lor (flat 4)} {U K : Set (V 4)} {τ : V 4 → ℝ}

lemma compact_causal (hg : g.Regular 1 U) (hk : IsCompact K) (hU : K ⊆ U)
    {S : Set (V 4)} (hs : IsCompact S) :
    IsCompact {p : Phase | p ∈ K ×ˢ S ∧ g.causal p.1 p.2} := by
  have hc : ContinuousOn (fun p => (g.cone p.1, p.2)) (K ×ˢ S) :=
    (hg.continuousOn.comp continuousOn_fst (fun _ hp => hU hp.1)).prodMk continuousOn_snd
  exact (hk.prod hs).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (hk.prod hs).isClosed Cone.isClosed_causal)
    inter_subset_left

lemma spray_cts (hg : g.Regular 1 U) {p : Phase} (hp : p.1 ∈ U) :
    ContinuousAt (spray g) p :=
  continuousAt_snd.prodMk (((hg.isMetricAt_flat hp).christApply_contDiffAt
    (s := 0) le_rfl contDiffAt_fst contDiffAt_snd contDiffAt_snd).continuousAt.neg)

lemma cd (ht : g.TemporalOn τ K) {x : V 4} (hx : x ∈ K) :
    ContDiffAt ℝ 1 τ x :=
  (cdAt_iff_contDiffAt (flat 4) line).mp (ht _ hx).cdAt

lemma rate_cts (ht : g.TemporalOn τ K) {p : Phase} (hp : p.1 ∈ K) :
    ContinuousAt (fun p => fderiv ℝ τ p.1 p.2) p :=
  (((cd ht hp).continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply continuousAt_snd

lemma bound (hg : g.Regular 1 U) (hk : IsCompact K) (hU : K ⊆ U) (ht : g.TemporalOn τ K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ v, g.causal x v →
      ‖v‖ ≤ C * fderiv ℝ τ x v ∧
      ‖-Coord.christApply g.mat x v v‖ ≤ C * fderiv ℝ τ x v * ‖v‖ := by
  let S := {p : Phase | p ∈ K ×ˢ Metric.sphere 0 1 ∧ g.causal p.1 p.2}
  have pos (p) (hp : p ∈ S) : 0 < fderiv ℝ τ p.1 p.2 := by
    have ne : p.2 ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hp.1.2) ▸ zero_lt_one)
    have hp := (ht _ hp.1.1).pos _ hp.2 ne
    rw [jac_mulVec] at hp
    exact hp
  have hc : ContinuousOn (fun p => ‖spray g p‖ / fderiv ℝ τ p.1 p.2) S :=
    fun p hp => ((spray_cts hg (hU hp.1.1)).norm.div
      (rate_cts ht hp.1.1) (pos p hp).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := (compact_causal hg hk hU (isCompact_sphere ..)).bddAbove_image hc
  refine ⟨C, fun x hx v hv => ?_⟩
  by_cases h0 : v = 0
  · simp [h0, Coord.christApply_zero_left]
  obtain ⟨r, z, hr, hz, hm, rfl⟩ :
      ∃ (r : ℝ) (z : V 4), 0 ≤ r ∧ ‖z‖ = 1 ∧ g.causal x z ∧ v = r • z :=
    ⟨_, ‖v‖⁻¹ • v, norm_nonneg v, norm_smul_inv_norm (𝕜 := ℝ) h0,
      Cone.causal.smul hv (inv_nonneg.mpr (norm_nonneg _)),
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) v).symm⟩
  have h : ‖z‖ ≤ C * fderiv ℝ τ x z ∧ ‖-Coord.christApply g.mat x z z‖ ≤ C * fderiv ℝ τ x z := by
    have hS : (x, z) ∈ S := ⟨⟨hx, mem_sphere_zero_iff_norm.mpr hz⟩, hm⟩
    have hC := hC (mem_image_of_mem _ hS)
    rw [Prod.norm_def] at hC
    exact max_le_iff.mp ((div_le_iff₀ (pos _ hS)).mp hC)
  rw [Coord.christApply_smul_left, Coord.christApply_smul_right, ← smul_neg, ← smul_neg,
    norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr, map_smul, smul_eq_mul, mul_left_comm C r]
  refine ⟨mul_le_mul_of_nonneg_left h.1 hr, ?_⟩
  rw [hz, mul_one, mul_comm _ r]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 hr) hr

lemma speeds (hg : g.Regular 1 U) (hk : IsCompact K) (hU : K ⊆ U) (ht : g.TemporalOn τ K) :
    ∃ B : ℝ, ∀ a : Arc, Beam g K a → ∀ t ∈ I,
      ‖a.v t‖ ≤ Real.exp B * B ∧ ∀ s ∈ I, ‖a.v t‖ ≤ Real.exp B * ‖a.v s‖ := by
  obtain ⟨C, hC⟩ := bound hg hk hU ht
  have hc : ContinuousOn (fun x => C * τ x) K := continuousOn_const.mul
    (fun _ hx => (cd ht hx).continuousAt.continuousWithinAt)
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨L + L, fun a ha t hm => ?_⟩
  have pa : Continuous (fun s => (a.x s, a.v s)) := a.continuous.comp continuous_projIcc
  refine estimates (d := fun s => C * τ (a.x s)) (w := fun s => C * fderiv ℝ τ (a.x s) (a.v s))
    (fun _ hs => ha.dv hs) (fun s _ => ?_) (fun s hs => ?_) (continuousOn_const.mul ?_)
    (fun s _ => hC _ (ha.mem s) _ (ha.causal s)) ?_ hm
  · exact ((spray_cts hg (hU (ha.mem s))).comp_of_eq pa.continuousAt rfl).snd.continuousWithinAt
  · exact (((cd ht (ha.mem s)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt
      s (ha.dx hs)).const_mul C
  · exact fun s _ => ((rate_cts ht (ha.mem s)).comp_of_eq pa.continuousAt rfl).continuousWithinAt
  · exact (le_abs_self _).trans ((norm_sub_le ..).trans (add_le_add
      (hL _ (ha.mem _)) (hL _ (ha.mem _))))

public theorem Beam.ne {a : Arc} (ha : Beam g K a)
    (hg : g.Regular 1 U) (hk : IsCompact K) (hU : K ⊆ U) (ht : g.TemporalOn τ K)
    (hne : a.x 0 ≠ a.x 1) {s : ℝ} (hs : s ∈ I) : a.v s ≠ 0 := by
  intro h0
  obtain ⟨B, hB⟩ := speeds hg hk hU ht
  have h t (hm : t ∈ I) := (hB a ha t hm).2 s hs
  simp only [h0, norm_zero, mul_zero] at h
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h => ha.dx h) h unitInterval.one_mem unitInterval.zero_mem
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact hne h

public theorem beam_compact (hg : g.Regular 1 U) (hk : IsCompact K) (hU : K ⊆ U)
    (ht : g.TemporalOn τ K) :
    IsCompact {a | Beam g K a} := by
  obtain ⟨B, hB⟩ := speeds hg hk hU ht
  let S := {p : Phase | p ∈ K ×ˢ Metric.closedBall 0 (Real.exp B * B) ∧ g.causal p.1 p.2}
  have hs : IsCompact S := compact_causal hg hk hU (isCompact_closedBall ..)
  convert compact_sol hs (f := spray g)
    (fun _ h => (spray_cts hg (hU h.1.1)).continuousWithinAt) using 1
  ext a
  constructor
  · intro h
    change Beam g K a at h
    refine ⟨fun t => ?_, h.deriv⟩
    rw [← pathProj_coe t]
    exact ⟨⟨h.mem _, mem_closedBall_zero_iff.mpr (hB a h _ t.2).1⟩,
      h.causal _⟩
  · rintro ⟨h, hd⟩
    exact ⟨fun _ => (h _).1.1, fun _ => (h _).2, hd⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light
