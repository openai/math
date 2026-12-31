module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WaveSolved
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWave
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysProof

open scoped Names

open_stabilization_methods

/-!
# Wave equations: physical realization and locality

We transform classical solutions. For a Class 2 periodic field, its Fourier
phase path has level two, and its time derivative level one. So to put the
solution in the level one solution space, including the source path, we need
only verify the transformed equation at each time. For the para terms the
physical expressions agree exactly with synthesis; we only use para equations
for fields with high spatial regularity, to ensure convergence.

Conversely we already have the high path synthesis theorem. For trajectories,
we can now identify the physical source by Fourier. Thus we have existence
for the true equation with high data.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Micro

open Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground _root_.Set _root_.Filter Branching.Ultra SmoothBranching.Ultra SmoothBranching.He
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set ℝ} {u : Ground E} {k : ℕ} {a b t : ℝ}

/-! ## Periodic fields on slabs -/

private theorem shift (x : V 3) : ∃ p, ‖x + grid p‖ ≤ 1 := by
  refine ⟨fun i => -⌊x i⌋, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  simpa [grid, ← sub_eq_add_neg, abs_of_nonneg (Int.fract_nonneg (x i))]
    using (Int.fract_lt_one (x i)).le

private def φ : ContDiffBump (0 : V 3) := ⟨1, 2, one_pos, by norm_num⟩

private def avg (u : Ground E) (t : ℝ) (x : V 3) :=
  ∑' p, φ (x + grid p) • u t (x + grid p)

private theorem finite_avg (r : ℝ) :
    ∃ s : Finset (Λ 3), ∀ x : V 3, ‖x‖ ≤ r → ∀ p ∉ s, φ (x + grid p) = 0 := by
  have h := (isCompact_closedBall (0 : Λ 3) (2+r)).finite (by exact ⟨inferInstance⟩)
  refine ⟨h.toFinset, fun x hx p hp => by_contra fun hn => hp ?_⟩
  have hφ : x + grid p ∈ Function.support φ := hn
  rw [φ.support_eq, Metric.mem_ball, dist_zero_right] at hφ
  rw [Finite.mem_toFinset, Metric.mem_closedBall, dist_zero_right, ← norm_grid]
  nth_rw 1 [← add_sub_cancel_left x (grid p)]
  exact (norm_sub_le ..).trans (add_le_add hφ.le hx)

private theorem sp_shift (z : V 4) (x) : sp (z + tx 0 x) = sp z + x := by
  ext i; simp [sp]

private theorem cd_sp : ContDiff ℝ k (sp : V 4 → V 3) :=
  contDiff_pi.mpr fun _ => contDiff_apply ℝ ℝ _

private theorem avg_class (h : u.Class k T) : Class (avg u) k T := by
  intro t ht x
  obtain ⟨s, hs⟩ := finite_avg (‖x‖ + 1)
  let F (p : Λ 3) (z : V 4) := φ (sp z + grid p) • u.uncurry (z + tx 0 (grid p))
  refine (ContDiffAt.sum (s := s) (f := F) ?_).congr_of_eventuallyEq ?_
  · intro p _
    exact ((φ.contDiff (n := k)).comp (cd_sp.add contDiff_const)).contDiffAt.smul
      ((h.at (by simpa using ht)).comp _ (contDiff_id.add contDiff_const).contDiffAt)
  · filter_upwards [(cd_sp (k := 0)).continuous.norm.continuousAt
      (ge_mem_nhds (show _ < ‖x‖ + 1 by simp))] with z hz
    unfold Ground.uncurry avg
    rw [tsum_eq_sum (s := s)]
    · apply Finset.sum_congr rfl; intro p _
      simp [F, Ground.uncurry, sp_shift]
    · intro p hp
      rw [hs _ hz p hp, zero_smul]

private theorem avg_per (u : Ground E) : Per (avg u) univ := by
  intro t _ x q
  simpa [avg, grid_add, add_assoc] using
    (Equiv.addLeft q).tsum_eq (fun p => φ (x + grid p) • u t (x + grid p))

private abbrev one : Ground ℝ := fun _ _ => 1

private theorem avg_one (t x) : 0 < avg one t x := by
  obtain ⟨s, hs⟩ := finite_avg ‖x‖
  obtain ⟨p, hp⟩ := shift x
  have hp : φ (x + grid p) = 1 := φ.one_of_mem_closedBall (by simpa [φ] using hp)
  have ps : p ∈ s := by_contra fun h => one_ne_zero (hp.symm.trans (hs x le_rfl p h))
  simp only [avg, one, smul_eq_mul, mul_one]
  rw [tsum_eq_sum (hs x le_rfl)]
  exact Finset.sum_pos' (fun _ _ => φ.nonneg) ⟨p, ps, hp.symm ▸ one_pos⟩

private theorem avg_eq (hp : TPer (u t)) (x) :
    avg u t x = avg one t x • u t x := by
  obtain ⟨s, hs⟩ := finite_avg ‖x‖
  simp_rw [avg, hp x, one, smul_eq_mul, mul_one]
  rw [tsum_eq_sum (hs x le_rfl), Finset.sum_smul]
  exact tsum_eq_sum fun p h => by rw [hs x le_rfl p h, zero_smul]

public theorem periodic_rep (hu : u.Class k T) (hp : u.Per T) :
    ∃ v : Ground E, EqOn u v T ∧ v.Per univ ∧ v.Class k T := by
  refine ⟨fun t x => (avg one t x)⁻¹ • avg u t x, ?_, ?_, ?_⟩
  · intro t ht; funext x
    beta_reduce
    rw [avg_eq (hp t ht), inv_smul_smul₀ (avg_one t x).ne']
  · intro t ht x p
    beta_reduce
    rw [avg_per _ t ht x p, avg_per _ t ht x p]
  · intro t ht x
    have hc : one.Class k T := fun _ _ _ => contDiffAt_const
    exact ((avg_class hc t ht x).inv (avg_one ..).ne').smul (avg_class hu t ht x)

private theorem tper_bound {f : Ground ℝ} (ht : IsCompact T)
    (hf : ContinuousOn (Function.uncurry f) (Prod.fst ⁻¹' T)) (hp : f.Per T) :
    ∃ M, ∀ t ∈ T, ∀ x, f t x ≤ M := by
  obtain ⟨M, hm⟩ := (ht.prod (isCompact_closedBall (0 : V 3) 1)).bddAbove_image
    (hf.mono (fun _ h => h.1))
  refine ⟨M, fun t ht x => ?_⟩
  obtain ⟨p, h⟩ := shift x
  exact hm ⟨(t, x + grid p), ⟨ht, by simpa using h⟩, hp _ ht x p⟩

public theorem iso_mem (hu : u.Class k T) (hp : u.Per T) (hc : IsCompact T) (hs : Span T) :
    (Iso k T).mem u := by
  obtain ⟨v, he, hp, hv⟩ := periodic_rep hu hp
  let f t x := jnorm k v.uncurry (tx t x)
  have hfp : Per f T := by
    intro t ht x p
    have eq : (fun z => v.uncurry (z + tx 0 (grid p))) = v.uncurry := by
      funext z
      simp [Ground.uncurry, sp_shift]
      exact hp _ trivial _ _
    unfold f
    rw [show tx t (x + grid p) = tx t x + tx 0 (grid p) by
      ext i; cases i using Fin.cases <;> simp, ← jnorm_comp_add_right, eq]
  obtain ⟨M, h⟩ := tper_bound (f := f) hc (fun z hz => ((hv _ hz _).continuousAt_jnorm.comp (f := ⇑(txCLE 3))
    (txCLE 3).continuous.continuousAt).continuousWithinAt) hfp
  refine ⟨max 0 M, Iso_congr ((Iso_jnorm_iff hs hv).mpr ⟨le_max_left .., ?_⟩) he.symm⟩
  intro z hz
  simpa [f] using (h _ hz (sp z)).trans (le_max_right ..)

private theorem tor_mem (hu : u.Class k T) (hp : u.Per T) (hc : IsCompact T) (hs : Span T) :
    ∃ M, ∀ t ∈ T, TorBall (sob k) (u t) M := by
  obtain ⟨r, hr⟩ := iso_mem hu hp hc hs
  refine ⟨_, fun t ht => torBall_of_jnorm (hp _ ht) (hu.space ht) (r := r) (fun x => ?_)⟩
  exact ((cube_jnorm_open_iff (convex_univ) isOpen_univ (hu.space ht).contDiffOn).mp
    (RgOn_apply (Iso_rg (j := 0) hr le_rfl) ht)).2 _ trivial

/-! ## Time differentiation of Fourier coefficients -/

variable {I K : Type} [Fintype I] [RCLike K]
open MeasureTheory

variable {v : Ground (I → ℂ)} {r : ℝ}

private theorem class_bound (hu : u.Class k T) (hp : u.Per T) (hc : IsCompact T) :
    ∃ M, ∀ t ∈ T, ∀ x, ‖u t x‖ ≤ M := by
  have h : ContinuousOn (Function.uncurry u) (Prod.fst ⁻¹' T) :=
    (hu.contDiffOn.continuousOn.comp (txCLE 3).continuous.continuousOn
      (fun _ ht => ht)).congr (fun _ _ => (uncurry_tx ..).symm)
  exact tper_bound (f := fun t x => ‖u t x‖) hc h.norm fun _ ht => (hp _ ht).map _

private theorem vanalyze_lim {l : Filter ℝ} [l.IsCountablyGenerated] {f : V 3 → I → ℂ}
    (h : ∀ x, Tendsto (fun t => v t x) l (𝓝 (f x))) (hc : Continuous f)
    (hv : ∀ᶠ t in l, Continuous (v t) ∧ ∀ x, ‖v t x‖ ≤ r)
    (p) : Tendsto (fun t => vanalyze (v t) p) l (𝓝 (vanalyze f p)) := by
  simp_rw [vanalyze_apply]
  conv_rhs => rw [analyze_eq (integrable_tvol (continuous_pi_iff.mp hc p.2))]
  refine (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_const r) (.of_forall fun x => tendsto_const_nhds.mul
    (tendsto_pi_nhds.mp (h x) p.2))).congr' ?_
  · exact hv.mono fun _ ht => ((continuous_osc _).mul
      (continuous_pi_iff.mp ht.1 p.2)).aestronglyMeasurable
  · exact hv.mono fun _ ht => .of_forall fun x => by simpa using (norm_le_pi_norm _ p.2).trans (ht.2 x)
  · exact hv.mono fun _ ht => (analyze_eq (integrable_tvol (continuous_pi_iff.mp ht.1 p.2)) _).symm

private theorem vanalyze_dt (hv : v.Class 1 T) (hp : v.Per T) (hc : IsCompact T) (hs : Span T) :
    PathDerivOn T (fun t => vanalyze (v t)) (fun t => vanalyze (v.dt t)) := by
  have hd : v.dt.Class 0 T := hv.dt
  obtain ⟨M, hm⟩ := class_bound hd (hp.dt hv hs) hc
  intro p t ht
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (vanalyze_lim (v := slope v t) (r := M) ?_ (hd.space ht).continuous ?_ p).congr' ?_
  · intro x
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hv.hasDerivAt ht x).hasDerivWithinAt
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    rw [slope_def_module]
    refine ⟨((hv.space hs'.1).continuous.sub (hv.space ht).continuous).const_smul _, fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_eq_div,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs'.2))]
    exact hs.convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ ht => (hv.hasDerivAt ht x).differentiableAt) (fun t ht => hm t ht x) ht hs'.1
  · exact .of_forall fun s => by
      beta_reduce
      rw [slope_def_module, slope_def_module, LinearMap.map_smul_of_tower, map_sub]
      rfl

omit [Fintype I] in
@[simp] private theorem phase_false (p i) :
    phasePath v t (p,false,i) = vanalyze (v t) (p,i) :=
  congrFun (bpr_false_joinWave ..) (p,i)

omit [Fintype I] in
@[simp] private theorem phase_true (p i) :
    phasePath v t (p,true,i) = vanalyze (v.dt t) (p,i) :=
  congrFun (bpr_true_joinWave ..) (p,i)

private theorem phase_mem [PhaseAPI] (hv : v.Class (k+1) T) (hp : v.Per T)
    (hc : IsCompact T) (hs : Span T) :
    (wpg T (waveWt (k+1))).mem (phasePath v) := by
  have h1 := hv.of_le (show 1 ≤ _ by omega)
  have hdp := hp.dt h1 hs
  have cont {v : Ground (I → ℂ)} {k} (hv : v.Class k T) (hp : v.Per T) p :
      ContinuousOn (fun t => vanalyze (v t) p) T := by
    obtain ⟨r, hr⟩ := class_bound hv hp hc
    exact fun t ht => vanalyze_lim (fun x => (hv.time ht x).continuousAt.continuousWithinAt)
      (hv.space ht).continuous (eventually_nhdsWithin_of_forall fun _ ht =>
        ⟨(hv.space ht).continuous, hr _ ht⟩) p
  obtain ⟨A, ha⟩ := tor_mem hv hp hc hs
  obtain ⟨B, hb⟩ := tor_mem hv.dt hdp hc hs
  obtain ⟨C, prop⟩ := PhaseAPI.props I ℂ
  push_cast at ha
  refine ⟨C * max 0 (max A B), mul_nonneg prop.pos.le (le_max_left ..), continuousOn_pi.mpr ?_, ?_⟩
  · rintro ⟨p, _|_, i⟩
    · simpa using cont hv hp (p,i)
    · simpa using cont hv.dt hdp (p,i)
  · intro t ht
    refine prop.analyze ⟨(ha _ ht).mono (le_max_of_le_right (le_max_left ..)), ?_⟩
    rw [add_sub_cancel_right]
    exact (hb _ ht).mono (le_max_of_le_right (le_max_right ..))

private theorem phase_dt (hv : v.Class 2 T) (hp : v.Per T) (hc : IsCompact T) (hs : Span T) :
    PathDerivOn T (phasePath v) (phasePath v.dt) := by
  have h1 := hv.of_le (show 1 ≤ _ by decide)
  rintro ⟨p, _|_, i⟩ t ht
  · simpa using vanalyze_dt h1 hp hc hs (p,i) t ht
  · simpa using vanalyze_dt hv.dt (hp.dt h1 hs) hc hs (p,i) t ht

/-! ## Transforming the equation -/

section
variable {f g : V 3 → I → ℂ} {y z : FSeq 3 I} {c : WaveChoice 3}

private def Anal (f : V 3 → I → ℂ) (y : FSeq 3 I) : Prop :=
  FieldCP f ∧ vanalyze f = y

omit [Fintype I] in
private theorem Anal.add (hf : Anal f y) (hg : Anal g z) : Anal (f + g) (y + z) :=
  ⟨⟨hf.1.1.add hg.1.1, hf.1.2.add hg.1.2⟩, by rw [map_add, hf.2, hg.2]⟩

omit [Fintype I] in
private theorem Anal.sub (hf : Anal f y) (hg : Anal g z) : Anal (f - g) (y - z) :=
  ⟨⟨hf.1.1.sub hg.1.1, hf.1.2.sub hg.1.2⟩, by rw [map_sub, hf.2, hg.2]⟩

private theorem Anal.pd (h : Anal f y) (hc : ContDiff ℝ 1 f) (i) :
    Anal (SmoothBranching.pd i f) (vdiffOp i y) :=
  ⟨⟨(hc.pd i (show 0 + 1 ≤ _ by simp)).continuous, h.1.2.pd _⟩, by rw [vanalyze_pd h.1.2 hc, h.2]⟩

private def Transform : WaveChoice 3 → (V 3 → I → ℂ) → FSeq 3 I → Prop
  | .actual => Anal
  | .para _ _ => fun f y => f = vsynth y

omit [Fintype I] in
private theorem Transform.add (hf : Transform c f y) (hg : Transform c g z) :
    Transform c (f + g) (y + z) := by
  cases c with
  | actual => exact Anal.add hf hg
  | para => simpa [Transform] using congrArg₂ (· + ·) hf hg

omit [Fintype I] in
private theorem Transform.sum {J : Type} [Fintype J]
    {f : J → V 3 → I → ℂ} {y : J → FSeq 3 I}
    (h : ∀ j, Transform c (f j) (y j)) :
    Transform c (∑ j, f j) (∑ j, y j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    cases c with
    | actual => exact ⟨⟨continuous_const, fun _ _ => rfl⟩, map_zero _⟩
    | para => exact (map_zero _).symm
  | insert _ _ hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    exact (h _).add ih

omit [Fintype I] in
private theorem Transform.twice (h : Transform c f y) :
    Transform c ((2:ℝ) • f) ((2:ℝ) • y) := by
  rw [two_smul, two_smul]
  exact h.add h

open Branching.Micro.WaveChoice SmoothBranching.Micro.WaveChoice
variable [ParaPhysAPI] {l : V 3 → LC I ℂ} {M : ℝ}

private theorem term (hl : TorBall (sob r) l M)
    {A : LC I ℂ →L[ℝ] (I → ℂ) →L[ℝ] I → ℂ} {Q : WC.Probe 3 I}
    (he : ∀ z v, A z v = Q z *ᵥ v)
    {o} (ho : o = c.mainT ∨ o = c.potT)
    (hf : Anal f y) :
    Transform c (physMul o (A ∘ l) f) (WaveChoice.mulOp o (Q ∘ l) y) := by
  rw [← hf.2]
  cases c with
  | actual =>
    obtain rfl : o = none := ho.elim id id
    rw [show physMul none (A ∘ l) f = fun x => Q (l x) *ᵥ f x from funext fun x => he ..]
    have hc := Q.continuous_of_finiteDimensional.comp hl.continuous
    exact ⟨⟨hc.matrix_mulVec hf.1.1, fun x z => by simp only [hl.per x z, hf.1.2 x z]⟩,
      (vmulOp_vanalyze (fun _ _ => memLp_tvol (hc.matrix_elem ..) _) (memLp_tvol hf.1.1 _)).symm⟩
  | para =>
    obtain ⟨cfg, rfl⟩ : ∃ cfg, o = some cfg := ho.elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
    exact ParaPhysAPI.phys_intertwine cfg (A ∘ l) (Q ∘ l)
      (.id _ _) (.id _ _) (fun _ _ => he ..) f

private theorem transform_accel (hl : TorBall (sob r) l M) (ha : ∀ x, (l x).a.IsSymm)
    (hv : v.Class 2 T) (hp : v.Per T) (hs : Span T) (ht : t ∈ T) :
    Transform c (c.physAccel l (v.j2x t)) (c.accel l (phasePath v t)) := by
  rw [c.physAccel_j2x_sum l ha hv ht, WaveChoice.accel, WC.accel_apply,
    WC.disp_term, WC.velo_term]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, WC.term_apply,
    LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply]
  have A (i j z v) : coeffA I ℂ i j z v = WC.probeA i j z *ᵥ v := by
    classical
    change _ = WC.eye (z.a i j) *ᵥ v
    rw [WC.eye_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have h1 := hv.of_le (show 1 ≤ _ by decide)
  have hf : Anal (v t) (bpr false (phasePath v t)) :=
    ⟨⟨(hv.space ht).continuous, hp _ ht⟩, (bpr_false_joinWave ..).symm⟩
  have hg : Anal (v.dt t) (bpr true (phasePath v t)) :=
    ⟨⟨(hv.dt.space ht).continuous, hp.dt h1 hs _ ht⟩, (bpr_true_joinWave ..).symm⟩
  refine .add (.add (.add (.sum fun i => .sum fun j =>
    term hl (A _ _) (.inl rfl) ?_) (.sum fun i => ?_)) ?_) (.add (.twice (.sum fun i =>
    term hl (A _ _) (.inl rfl) ?_)) ?_)
  · exact (hf.pd (h1.space ht) j).pd ((hv.space ht).pd j le_rfl) i
  · exact term hl (fun _ _ => rfl) (.inl rfl) (hf.pd (h1.space ht) i)
  · exact term hl (fun _ _ => rfl) (.inr rfl) hf
  · exact hg.pd (hv.dt.space ht) i
  · exact term hl (fun _ _ => rfl) (.inl rfl) hg

end

omit [Fintype I] in
private theorem anal_synth {y : FSeq 3 I} {f} (hf : f = vsynth y) (hy : Summable y) :
    Anal f y :=
  hf.symm ▸ ⟨⟨continuous_vsynth hy, tper_vsynth _⟩, vanalyze_vsynth' hy⟩

variable {l : Ground (LC I ℂ)} {c : WaveChoice 3} {d : Damp} {freq M : ℝ}

section
variable [ParaPhysAPI] [WaveGenAPI]

private theorem snapshot (hl : WC.WaveReg T r M l)
    (hd : DampOK d) (hk : 0 ≤ freq)
    (hv : v.Class 2 T) (hp : v.Per T) (hs : Span T) (ht : t ∈ T)
    (hx : Fits (waveWt 20) (phasePath v t) ∨ c = .actual ∧ freq = 0)
    {f} (he : c.op l v t + d.opC freq v t = f) :
    FieldCP f ∧ analyzeForce f =
      phasePath v.dt t - generator c d freq l t (phasePath v t) := by
  have ha : Anal (c.physAccel (l t) (v.j2x t)) (c.accel (l t) (phasePath v t)) := by
    have h := transform_accel (c := c) (hl.tor _ ht) (hl.hyp _ ht).symm hv hp hs ht
    have hf (hx : Fits (waveWt 20) (phasePath v t)) :=
      (fits_wave_iff.mp (((hl.gen_maps (by decide) (allows20 (c := c) hl)).maps ht).ap hx)).2
    simp only [WaveChoice.bpr_true_gen] at hf
    cases c
    · exact h
    · apply anal_synth h
      rcases hx with hx | ⟨he, _⟩
      · exact (hf hx).summable_vsob (by norm_num)
      · cases he
  have hb : Anal (-d.opC freq v t) (d.rhs freq t (phasePath v t)) := by
    apply anal_synth
    · have e := d.vsynth_rhs freq t (v t) (v.dt t)
      rw [neg_smul] at e
      exact e.symm
    rcases hx with hx | ⟨_, rfl⟩
    · have hf := (fits_wave_iff.mp (((hd.maps hk _).maps ht).ap hx)).2
      simp [Damp.gen_apply] at hf
      exact hf.summable_vsob (by norm_num)
    · simp; exact summable_zero
  have ht' : Anal (v.dt.dt t) (vanalyze (v.dt.dt t)) :=
    ⟨⟨(hv.dt.dt.space ht).continuous,
      (hp.dt (hv.of_le (by decide)) hs).dt hv.dt hs _ ht⟩, rfl⟩
  have h := (ht'.sub ha).sub hb
  rw [sub_neg_eq_add, ← c.op_eq_accel l hv ht (hl.hyp _ ht).time, he] at h
  refine ⟨h.1, ?_⟩
  rw [analyzeForce_apply, analyzeField_C, h.2]
  apply wave_ext
  · simp [generator_disp, phasePath, analyzePhase_apply]
  · simp [generator, WaveChoice.bpr_true_gen, Damp.gen_apply, ← sub_sub,
      phasePath, analyzePhase_apply, analyzeField_C]

variable [PhaseAPI]

private theorem forward (hl : WC.WaveReg (Icc a b) r M l)
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq)
    (hv : v.Class 2 (Icc a b)) (hp : v.Per (Icc a b))
    (hx : ∀ t ∈ Icc a b, Fits (waveWt 20) (phasePath v t) ∨ c = .actual ∧ freq = 0)
    {f} (he : EqOn (c.op l v + d.opC freq v) f (Icc a b)) :
    WaveFacts a b l c d freq f v := by
  have hs := Span.Icc hab
  have h t ht := snapshot hl hd hk hv hp hs ht (hx t ht) (he ht)
  have eq : EqOn (forcePath f) (phasePath v.dt - wave c d freq l (phasePath v)) (Icc a b) :=
    fun t ht => (h t ht).2
  have hm := phase_mem hv hp isCompact_Icc hs
  have hn := phase_mem hv.dt (hp.dt (hv.of_le (by decide)) hs) isCompact_Icc hs
  norm_num at hm hn
  refine ⟨fun t ht => (h t ht).1, ?_, wpg_mem_mono hm (waveWt_mono (by norm_num)), rfl, ?_⟩
  · have ha : c.Allows r 2 := fun _ => ⟨by linarith [hl.threshold], by linarith [hl.threshold]⟩
    have hw := hl.wave_mem hd hk ha hm
    norm_num at hw
    obtain ⟨_, h⟩ := (wpg_valid ..).sub_mem hn hw
    exact ⟨_, PathBall.congr h eq.symm⟩
  · exact (phase_dt hv hp isCompact_Icc hs).congr (fun _ _ => rfl)
      (fun _ ht => (eq_sub_iff_add_eq'.mp (eq ht)).symm)

public theorem bridge_C (hl : WC.WaveReg (Icc a b) r M l)
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq)
    (hw : (Wave 20 (Icc a b)).mem v) (hv : v.Class 2 (Icc a b))
    {f} (he : EqOn (c.op l v + d.opC freq v) f (Icc a b)) :
    WaveFacts a b l c d freq f v := by
  obtain ⟨_, hw⟩ := hw
  exact forward hl hab hd hk hv
    (fun t ht => (WaveBall.pair hw t ht).1.per)
    (fun t ht => .inl (fits_analyzePhase ⟨_, WaveBall.pair hw t ht⟩)) he

public theorem realize_C (hl : WC.WaveReg (Icc a b) r M l)
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq)
    {f : Ground (I → ℂ)} (hc : ∀ t ∈ Icc a b, FieldCP (f t))
    (hf : (wpg (Icc a b) (waveWt 20)).mem (forcePath f))
    {x y} (hy : TrajSol (waveQ 20) a b (wave c d freq l) x (forcePath f) y) :
    ∃ v : Ground (I → ℂ), v.Class 2 (Icc a b) ∧
      (Wave 20 (Icc a b)).mem v ∧
      (∀ t ∈ Icc a b, v.pair t = synthPhase ℂ (y t)) ∧
      EqOn (c.op l v + d.opC freq v) f (Icc a b) := by
  have hp := HighPath.of_sol hl hd hk hy hf
    (fun t _ => by simp [forcePath, analyzeForce_apply])
  obtain ⟨v, hv, hw, he⟩ := hp.synth ℂ hab.le
  have eq : EqOn (phasePath v) y (Icc a b) := by
    obtain ⟨_, hb⟩ := wpg_fitsOn hp.mem
    intro t ht
    rw [phasePath, he _ ht]
    exact PhaseAPI.analyze_synth ⟨_, hb _ ht⟩
  refine ⟨v, hv, hw, he, ?_⟩
  let g := c.op l v + d.opC freq v
  have h := bridge_C hl hab hd hk hw hv (c := c) (f := g) (fun _ _ => rfl)
  have h' : PathDerivOn (Icc a b) y (wave c d freq l y + forcePath g) :=
    h.traj.deriv.congr eq fun _ ht => congrArg (fun z => generator c d freq l _ z + _) (eq ht)
  intro t ht
  have e : analyzeForce (g t) = analyzeForce (f t) := by
    apply add_left_cancel (a := wave c d freq l y t)
    exact funext fun p => (uniqueDiffOn_Icc hab t ht).eq_deriv _ (h' p t ht) (hy.deriv p t ht)
  rw [analyzeForce_eq, analyzeForce_eq] at e
  have h0 : FieldCP (0 : V 3 → I → ℂ) := ⟨continuous_const, fun _ _ => rfl⟩
  exact congrArg Prod.snd (PhaseAPI.inject ⟨h0, h.cp t ht⟩ ⟨h0, hc t ht⟩ e)

end

/-! ## Other scalars -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (L : E →L[ℝ] F)

private def lift (u : Ground E) : Ground F := fun t => L ∘ u t

private theorem lift_class (hu : u.Class k T) : Class (lift L u) k T :=
  hu.comp fun _ _ _ => L.contDiff.contDiffAt

private theorem lift_pair (hu : u.Class 1 T) (ht : t ∈ T) :
    (lift L u).pair t = (L ∘ u t, L ∘ u.dt t) :=
  Prod.ext rfl (funext fun x => (L.hasFDerivAt.comp_hasDerivAt t (hu.hasDerivAt ht x)).deriv)

private theorem lift_wave {s} (hu : (Wave s T).mem u) : (Wave s T).mem (lift L u) := by
  obtain ⟨N, h0, hc, hp⟩ := hu
  refine ⟨_, mul_nonneg (norm_nonneg L) h0, lift_class L hc, fun t ht => ?_⟩
  rw [lift_pair L hc ht]
  exact ⟨(hp t ht).1.clm L, (hp t ht).2.clm L⟩

private def withDamp (d : Damp) (freq : ℝ) (S : Damp.SpOp E)
    (u g : Ground E) : Ground E :=
  fun t => g t + d.pulse t • S freq (u.pair t)

private theorem withDamp_zero (S : Damp.SpOp E) (u g) :
    withDamp 0 0 S u g = g := by
  funext; simp [withDamp]

private theorem withDamp_lift [FiniteDimensional ℝ E] (hu : u.Class 2 T) (ht : t ∈ T)
    {S : Damp.SpOp E} {S' : Damp.SpOp F}
    (hs : d = 0 ∨ d.Sound S) (hs' : d = 0 ∨ d.Sound S')
    {g : Ground E} {g' : Ground F} (he : L ∘ g t = g' t) :
    L ∘ withDamp d freq S u g t = withDamp d freq S' (lift L u) g' t := by
  rw [withDamp, withDamp, lift_pair L (hu.of_le (by decide)) ht, ← he]
  by_cases hd : d = 0
  · simp [hd]
  funext x
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  exact congrArg (fun y => _ + _ • y)
    ((hs.resolve_left hd).map (hs'.resolve_left hd) L.toLinearMap freq (u t) (u.dt t) x)

end

private theorem embed_mul (z w : K) : phaseEmbed (z*w) = phaseEmbed z * phaseEmbed w := by
  apply Complex.ext
  · rw [Complex.mul_re]; exact RCLike.mul_re z w
  · rw [Complex.mul_im]; exact RCLike.mul_im z w

private theorem retr_mul (z : K) (w : ℂ) :
    RCLike.map ℂ K (phaseEmbed z * w) = z * RCLike.map ℂ K w := by
  conv_rhs => lhs; rw [← RCLike.re_add_im z]
  simp only [RCLike.map_apply]
  rw [RCLike.mul_re, RCLike.mul_im,
    show RCLike.re (phaseEmbed z) = RCLike.re z from rfl,
    show RCLike.im (phaseEmbed z) = RCLike.im z from rfl]
  push_cast
  rcases RCLike.I_mul_I (K := K) with h | h
  · simp only [RCLike.im_eq_zero h, h]
    push_cast
    ring
  · linear_combination -(RCLike.im z : K) * RCLike.im w * h

variable {w : Ground (LC I K)} {U f : Ground (I → K)} {S : Damp.SpOp (I → K)}

private theorem embed_lc (t x) : (w t x).Intertwines (lcWave w t x) embed :=
  LC.intertwines_pi (L := phaseEmbed) rfl (fun _ _ _ _ => embed_mul ..) fun _ _ _ => embed_mul ..

private theorem retr_lc (t x) : LC.Intertwines (lcWave w t x) (w t x) retr :=
  LC.intertwines_pi (L := RCLike.map ℂ K) rfl (fun _ _ _ _ => retr_mul ..) fun _ _ _ => retr_mul ..

private theorem lift_force : forcePath (lift embed f) = forcePath f := by
  funext t
  rw [forcePath, forcePath, analyzeForce_apply, analyzeForce_apply, analyzeField_C,
    analyzeField_eq]
  rfl

private def step (I : Type) (d : Damp) : Damp.SpOp (I → ℂ) :=
  fun k => (d.stepC k).restrictScalars ℝ

private theorem damp_eq (g) :
    g + d.opC freq v = withDamp d freq (step I d) v g := rfl

section
variable [ParaPhysAPI] [PhaseAPI] [WaveGenAPI]

private theorem forward_K (hl : WC.WaveReg (Icc a b) r M (lcWave w))
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq) (hs : d = 0 ∨ d.Sound S)
    (hv : U.Class 2 (Icc a b)) (hp : U.Per (Icc a b))
    (hx : ∀ t ∈ Icc a b, Fits (waveWt 20) (phasePath U t) ∨ c = .actual ∧ freq = 0)
    (he : EqOn (withDamp d freq S U (c.op w U)) f (Icc a b)) :
    WaveFacts a b w c d freq f U := by
  have eq : EqOn (phasePath (lift embed U)) (phasePath U) (Icc a b) := by
    intro t ht
    rw [phasePath, phasePath, lift_pair embed (hv.of_le (by decide)) ht, analyzePhase_apply,
      analyzePhase_apply, analyzeField_C, analyzeField_C, analyzeField_eq, analyzeField_eq]
    rfl
  have he' : EqOn (c.op (lcWave w) (lift embed U) + d.opC freq (lift embed U))
      (lift embed f) (Icc a b) := by
    rw [damp_eq]
    intro t ht
    have hh := withDamp_lift embed hv ht hs (S' := step I d) (.inr d.cplx) (freq := freq)
      (c.op_intertwine hv ht (embed_lc (w := w) t))
    rw [he ht] at hh
    exact hh.symm
  have hc : (lift embed U).Class 2 (Icc a b) := by
    have hv' := lift_class (embed (I := I) (K := K)) hv
    exact hv'
  have h := forward hl hab hd hk hc
    (fun t ht => (hp t ht).map _)
    (c := c) (fun t ht => by rw [eq ht]; exact hx t ht)
    he'
  have hy := h.traj
  rw [lcWave_complex, lift_force] at hy
  refine ⟨fun t ht => ?_, (lift_force (f := f)) ▸ h.force, ?_, rfl, hy.deriv.congr eq ?_⟩
  · have hr : retr ∘ lift embed f t = f t := funext fun _ => retr_embed _
    rw [← hr]
    exact ⟨retr.continuous.comp (h.cp t ht).1, (h.cp t ht).2.map _⟩
  · obtain ⟨_, hm⟩ := h.traj.mem
    exact ⟨_, PathBall.congr hm eq⟩
  · exact fun t ht => congrArg (fun z => generator c d freq (lcWave w) t z + forcePath f t)
      (eq ht)

public theorem bridge {w : Ground (LC I ℝ)}
    (hl : WC.WaveReg (Icc a b) r M (lcWave w))
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq)
    {u} (hw : (Wave 20 (Icc a b)).mem u) (hv : Class u 2 (Icc a b))
    {f} (he : EqOn (c.op w u + d.op freq u) f (Icc a b)) :
    WaveFacts a b w c d freq f u := by
  obtain ⟨_, hw⟩ := hw
  exact forward_K hl hab hd hk (.inr d.real) hv
    (fun t ht => (WaveBall.pair hw t ht).1.per)
    (fun t ht => .inl (fits_analyzePhase ⟨_, WaveBall.pair hw t ht⟩)) he

omit [ParaPhysAPI] [PhaseAPI] [WaveGenAPI] in
private theorem wave_zero :
    wave .actual 0 0 (lcWave w) = trueL (lcWave w) := by
  simp [wave, trueL, WaveChoice.actual_gen]

private theorem tor_facts (hl : WC.WaveReg (Icc a b) r M (lcWave w))
    (hab : a < b) (hv : TorSol (Icc a b) w f U) : TorFacts a b w f U := by
  have he : EqOn (WaveChoice.actual.op w U) f (Icc a b) :=
    fun t ht => funext fun x => (WaveChoice.op_actual ..).trans (hv.eqn t ht x)
  rw [← withDamp_zero 0 U (WaveChoice.actual.op w U)] at he
  have h := forward_K hl hab DampOK.zero le_rfl (.inl rfl) hv.smooth hv.per
    (fun _ _ => .inr ⟨rfl,rfl⟩) he
  refine ⟨?_, h.force, wave_zero (w := w) ▸ h.traj⟩
  intro t ht
  exact ⟨⟨(hv.smooth.space ht).continuous, hv.per _ ht⟩,
    ⟨(hv.smooth.dt.space ht).continuous, hv.per.dt hv.class1 (Span.Icc hab) _ ht⟩⟩

private theorem realize_K (hl : WC.WaveReg (Icc a b) r M (lcWave w))
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq) (hs : d = 0 ∨ d.Sound S)
    (hc : ∀ t ∈ Icc a b, FieldCP (f t))
    (hf : (wpg (Icc a b) (waveWt 20)).mem (forcePath f))
    {x y} (hy : TrajSol (waveQ 20) a b (wave c d freq (lcWave w)) x (forcePath f) y) :
    ∃ u : Ground (I → K), u.Class 2 (Icc a b) ∧
      (Wave 20 (Icc a b)).mem u ∧
      (∀ t ∈ Icc a b, u.pair t = synthPhase K (y t)) ∧
      EqOn (withDamp d freq S u (c.op w u)) f (Icc a b) := by
  rw [← lift_force] at hf hy
  have hc' : ∀ t ∈ Icc a b, FieldCP (lift embed f t) := fun t ht => cp (hc t ht)
  obtain ⟨v, hv, hw, he, hg⟩ := realize_C hl hab hd hk hc' hf hy
  rw [damp_eq] at hg
  refine ⟨lift retr v, ?_, ?_, ?_, ?_⟩
  · have hr := lift_class (retr (I := I) (K := K)) hv
    exact hr
  · have hr := lift_wave (retr (I := I) (K := K)) hw
    exact hr
  · intro t ht
    rw [lift_pair (F := I → K) retr (hv.of_le (by decide)) ht]
    have h := he t ht
    rw [synthPhase_apply, synthField_C, synthField_C] at h
    rw [synthPhase_apply, synthField_eq, synthField_eq]
    exact congrArg (fun p : Phase (I → ℂ) => (retr (K := K) ∘ p.1, retr (K := K) ∘ p.2)) h
  · intro t ht
    have hh := withDamp_lift retr hv ht (S := step I d) (.inr d.cplx) hs (freq := freq)
      (c.op_intertwine hv ht (retr_lc (w := w) t))
    rw [hg ht] at hh
    exact hh.symm.trans (funext fun _ => retr_embed _)

public theorem realize_R {w : Ground (LC I ℝ)}
    (hl : WC.WaveReg (Icc a b) r M (lcWave w))
    (hab : a < b) (hd : DampOK d) (hk : 0 ≤ freq)
    {f : Ground (I → ℝ)} (hc : ∀ t ∈ Icc a b, FieldCP (f t))
    (hf : (wpg (Icc a b) (waveWt 20)).mem (forcePath f))
    {x y} (hy : TrajSol (waveQ 20) a b (wave c d freq (lcWave w)) x (forcePath f) y) :
    ∃ u : Ground (I → ℝ), u.Class 2 (Icc a b) ∧
      (Wave 20 (Icc a b)).mem u ∧
      (∀ t ∈ Icc a b, u.pair t = synthPhase ℝ (y t)) ∧
      EqOn (c.op w u + d.op freq u) f (Icc a b) :=
  realize_K hl hab hd hk (.inr d.real) hc hf hy

end

/-! ## BasicTorAPI -/

private theorem vanalyze_cont (hc : ContinuousOn v T)
    (hf : ∀ t ∈ T, TorBall (sob 19) (v t) M) :
    ContinuousOn (fun t => vanalyze (v t)) T :=
  fun t ht => tendsto_pi_nhds.mpr fun p =>
    vanalyze_lim (tendsto_pi_nhds.mp (hc t ht)) (hf t ht).continuous
      (eventually_nhdsWithin_of_forall fun s hs =>
        ⟨(hf s hs).continuous, (hf s hs).norm_le_sob (by norm_num)⟩) p

public theorem source [PhaseAPI] (hc : ContinuousOn f T)
    (hf : (WS 19 0 T).mem f) :
    (∀ t ∈ T, FieldCP (f t)) ∧ (wpg T (waveWt 20)).mem (forcePath f) := by
  obtain ⟨_, hp⟩ := PhaseAPI.props I K
  obtain ⟨M, hw⟩ := hf
  have hb := (WS_zero_iff.mp hw).2
  refine ⟨fun t ht => ⟨(hb t ht).continuous, (hb t ht).per⟩, _, hp.path_force (M := M) ?_
    (by norm_num; exact hw)⟩
  have ha : ContinuousOn (fun t => analyzeField (f t)) T := by
    simp_rw [analyzeField_eq]
    exact vanalyze_cont
      (continuousOn_pi.mpr fun x => embed.continuous.comp_continuousOn
        (continuousOn_pi.mp hc x))
      (fun t ht => (hb t ht).clm embed)
  refine continuousOn_pi.mpr ?_
  rintro ⟨p, b, i⟩
  simp [forcePath, analyzeForce_apply, binj_apply]
  exact continuousOn_const.mul (continuousOn_pi.mp ha (p,i))

public theorem makeBasicTorAPI [ParaPhysAPI] [PhaseAPI] [WaveGenAPI] [WaveWPAPI] :
    BasicTorAPI where
  facts hab _ hl _ _ hv := tor_facts hl hab hv
  solve := by
    intro I K _ _ a b r M hab l hl t ht x hx f hc hf
    obtain ⟨hc, hf⟩ := source hc hf
    have h1 : -(r/2) ≤ 20 := by linarith [hl.threshold]
    have h2 : 20 ≤ r + 1 := by linarith [hl.threshold]
    obtain ⟨_, _, hp⟩ := true_biWP_uniform I h1 h2 M (b-a)
    obtain ⟨y, hy, he⟩ := (hp le_rfl hl).ex ht (fits_analyzePhase hx) hf
    change TrajSol (waveQ 20) a b (trueL (lcWave l)) _ _ _ at hy
    rw [← wave_zero] at hy
    obtain ⟨u, hu, ⟨_, hw⟩, hpair, heq⟩ := realize_K hl hab DampOK.zero le_rfl
      (S := 0) (.inl rfl) hc hf hy
    refine ⟨u, ⟨hu, fun t ht => (WaveBall.pair hw t ht).1.per, ?_⟩, ?_⟩
    · rw [withDamp_zero] at heq
      intro t ht x
      rw [← WaveChoice.op_actual, heq ht]
    · rw [hpair t ht, he, PhaseAPI.synth_analyze hx]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.PhysProof.makeBasicTorAPI

/-! ## Higher regularity

An isotropic bound on periodic coefficients gives `WaveReg` with a few
derivatives to spare. `tor_bound` thus gives high spatial regularity
for the displacement and velocity; apply `boot_actual` to get a triangular
bound, then an isotropic bound. This has two benefits: calibration of constants
for isotropic use cases, and existence of jointly smooth solutions.
-/

variable [RegAPI]

private theorem iso_to_tri [FiniteDimensional ℝ E] (hk : 51000 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T M} {u : Ground E}, Iso k T u M → u.Per T →
      Tri (k-10+1) (k-1) T u (C*M) := by
  obtain ⟨C, _, h⟩ := Iso_tri (E := E) (k-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  refine ⟨max C 1, le_max_right .., fun hu hp =>
    Tri_valid.mono (Tri_of_le (h hu hp) ?_ le_rfl)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hu.1)⟩
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith

variable (I K) in
private theorem reg_uniform (hk : 51000 ≤ k) (M : ℝ) :
    ∃ N, ∀ {T}, Span T → ∀ {w : Ground (LC I K)},
      w.Class 2 T → w.Per T → Iso k T w M →
      (∀ t ∈ T, (lcWave w t).Hyp M) →
      WC.WaveReg T (k-10) N (lcWave w) := by
  let L := (lcEmbed (I := I) (K := K)).toContinuousLinearMap
  obtain ⟨C, _, h⟩ := iso_to_tri (E := LC I K) hk
  refine ⟨max M (‖L‖*(C*M)), fun {T} hs w hc hp hi hg => ?_⟩
  have h1 := hc.of_le (show 1 ≤ _ by decide)
  have hd := Tri_dt (Tri_of_le (h hi hp) le_rfl (show 0+1 ≤ _ by omega)) h1 hs
  rw [add_sub_cancel_right] at hd
  have ht := (WS_zero_iff.mp (Tri_ws (s' := k-10) (h hi hp)
    (by push_cast; linarith) (Nat.zero_le _))).2
  have ht' := (WS_zero_iff.mp (Tri_ws (s' := k-10) hd
    (by push_cast; linarith) (Nat.zero_le _))).2
  exact WC.PathC1.waveReg (w' := lift L w.dt)
    { hyp := fun t ht => (hg t ht).mono (le_max_left ..)
      tor := fun t hm => ((ht t hm).clm L).mono (le_max_right ..)
      cont := fun x _ hm => (L.continuous.continuousAt.comp
        (hc.time hm x).continuousAt).continuousWithinAt
      tor' := fun t hm => ((ht' t hm).clm L).mono (le_max_right ..)
      cont' := fun x _ hm => (L.continuous.continuousAt.comp
        (hc.dt.time hm x).continuousAt).continuousWithinAt
      deriv := fun x t hm => (L.hasFDerivAt.comp_hasDerivAt t
        (h1.hasDerivAt hm x)).hasDerivWithinAt }
    (by linarith [show (51000:ℝ) ≤ k by exact_mod_cast hk])

omit [RegAPI] in
private theorem nice_params (hab : a < b) (h : NiceLC k (Icc a b) w) :
    ∃ M, b-a ≤ M ∧ Iso k (Icc a b) w M ∧ ∀ t ∈ Icc a b, (lcWave w t).Hyp M := by
  obtain ⟨r, hr⟩ := iso_mem h.smooth h.per isCompact_Icc (Span.Icc hab)
  obtain ⟨M, _, hg⟩ := WC.exists_hyp isCompact_Icc
    h.complex.smooth.contDiffOn.continuousOn h.complex.per h.good
  exact ⟨max (b-a) (max r M), le_max_left ..,
    Iso_valid.mono hr (le_max_of_le_right (le_max_left ..)),
    fun t ht => (hg t ht).mono (le_max_of_le_right (le_max_right ..))⟩

private theorem nice_reg (hab : a < b) (hk : 51000 ≤ k) (h : NiceLC k (Icc a b) w) :
    ∃ N, WC.WaveReg (Icc a b) (k-10) N (lcWave w) := by
  obtain ⟨M, _, hr, hg⟩ := nice_params hab h
  obtain ⟨_, hreg⟩ := reg_uniform I K hk M
  exact ⟨_, hreg (Span.Icc hab) (h.smooth.of_le (by omega)) h.per hr hg⟩

omit [RegAPI] in
private theorem force_per (hs : Span T) (hp : w.Per T) (h : TorSol T w f U) : f.Per T := by
  intro t ht x p
  rw [← h.eqn t ht, ← h.eqn t ht, hp t ht x p, h.per.j2 h.smooth hs t ht x p]

variable [TorBoxAPI] [BasicTorAPI] [WaveWPAPI] [PhaseAPI]

variable (I K) in
private theorem iso_bound (hk : 51000 ≤ k) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b}, a < b → b-a ≤ M →
      ∀ {l : Ground (LC I K)}, l.Class 2 (Icc a b) → l.Per (Icc a b) →
        Iso k (Icc a b) l M → (∀ t ∈ Icc a b, (lcWave l t).Hyp M) →
      ∀ {f u}, TorSol (Icc a b) l f u →
      ∀ {t₀}, t₀ ∈ Icc a b → ∀ {N},
        Phase.gauge (k:ℝ) (u.pair t₀) N →
        Iso k (Icc a b) f N → Iso (k-200+1) (Icc a b) u (C*N) := by
  let s : ℝ := k-10
  let j := k-200+1
  have hs : 50000 ≤ s := by dsimp [s]; linarith [show (51000:ℝ) ≤ k by exact_mod_cast hk]
  have hj : (j:ℝ) + 8 ≤ s := by
    unfold j s
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast; linarith
  obtain ⟨A, _, coeff⟩ := iso_to_tri (E := LC I K) hk
  obtain ⟨B, hb, force⟩ := iso_to_tri (E := I → K) hk
  obtain ⟨N', reg⟩ := reg_uniform I K hk M
  obtain ⟨D, hd, solve⟩ := tor_bound I K (s := s) hs (by linarith) (by linarith) N' M
  obtain ⟨F, hf, boot⟩ := WaveChoice.boot_actual (I := I) (K := K) (A*M) hj
  obtain ⟨G, hg, back⟩ := Tri_iso (E := I → K) j
  let C := max B (D * (1 + M*B))
  have b0 : 0 < B := zero_lt_one.trans_le hb
  have c0 : 0 < C := b0.trans_le (le_max_left ..)
  refine ⟨G*F*C, by positivity, ?_⟩
  intro a b hab hlen l hc hp hi hh f u hu t ht N hx hN
  have sp := Span.Icc hab
  have hF : Tri (s+1) (k-1) (Icc a b) f (B*N) := force hN (force_per sp hp hu)
  have hw : WaveBall s (Icc a b) u (C*N) := by
    have hle : s ≤ k := by unfold s; linarith
    refine Wave_valid.mono (solve hab hlen (reg sp hc hp hi hh) hu ht
      (Phase.gauge_of_le hx hle) (Tri_ws hF (by push_cast; linarith) (Nat.zero_le _))) ?_
    calc
      _ ≤ D*(N + M*(B*N)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hlen (mul_nonneg b0.le hN.1))) hd.le
      _ = D*(1+M*B)*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hN.1
  have weak : s-2 ≤ s+1 := by linarith
  have weak' : j ≤ k-1 := by unfold j; omega
  have hb : Tri s (j+2) (Icc a b) u (F*(C*N)) :=
    boot sp hu.smooth
      (WS_zero_iff.mpr ⟨hw.nonneg, fun t ht => (hw.pair t ht).1⟩)
      (WS_zero_iff.mpr ⟨hw.nonneg, fun t ht => (hw.pair t ht).2⟩)
      (Tri_valid.mono (Tri_of_le hF weak weak')
        (mul_le_mul_of_nonneg_right (le_max_left ..) hN.1))
      (Tri_of_le (coeff hi hp) weak weak')
      (fun t ht => (hh t ht).time)
      (fun t ht => funext fun x => (WaveChoice.op_actual ..).trans (hu.eqn t ht x))
  rw [mul_assoc, mul_assoc]
  exact back (Tri_of_le hb (by linarith only [hj]) (Nat.le_add_right ..))

private theorem solve_nice (h : NiceLC k (Icc a b) w) (hab : a < b) (hk : 51000 ≤ k)
    (ht : t ∈ Icc a b) {x} (hx : (Phase.gauge (k:ℝ)).mem x)
    (hc : f.Class k (Icc a b)) (hp : f.Per (Icc a b)) :
    ∃ u, TorSol (Icc a b) w f u ∧ u.pair t = x ∧ u.Per univ ∧ u.Class (k-200) (Icc a b) := by
  have hs := Span.Icc hab
  obtain ⟨_, hr⟩ := nice_reg hab hk h
  obtain ⟨M, hM, hi, hg⟩ := nice_params hab h
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := iso_mem hc hp isCompact_Icc hs
  obtain ⟨_, _, tri⟩ := iso_to_tri (E := I → K) hk
  have hk' : (51000:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨u, hu, rfl⟩ := BasicTorAPI.solve hab hr ht
    ⟨_, Phase.gauge_of_le hA (by linarith)⟩
    (continuousOn_pi.mpr fun x _ ht => (hc.time ht x).continuousAt.continuousWithinAt)
    ⟨_, Tri_ws (tri hB hp) (by push_cast; linarith) (Nat.zero_le _)⟩
  obtain ⟨_, _, bound⟩ := iso_bound I K hk M
  have bu := bound hab hM (h.smooth.of_le (by omega)) h.per hi hg hu ht
    (Phase.gauge_valid.mono hA (le_max_left A B))
    (Iso_valid.mono hB (le_max_right ..))
  obtain ⟨z, he, hz⟩ := Iso_class_rep bu hs
  obtain ⟨v, eq, hp, hv⟩ := periodic_rep hz
    (hu.congr (hz.of_le (by omega)) hs he.symm).per
  have hsol := hu.congr (hv.of_le (by omega)) hs (he.symm.trans eq)
  exact ⟨v, hsol, hsol.class1.pair_congr hu.class1 hs (eq.symm.trans he) ht, hp, hv⟩

omit [RegAPI] [TorBoxAPI] [BasicTorAPI] [WaveWPAPI] [PhaseAPI] in
private theorem cutoff {α β} (hab : a < b) (ha : α < a) (hb : b < β) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ Icc a b, χ t = 1) ∧
      (∀ t ∉ Icc α β, χ t = 0) := by
  let c := (a+b)/2
  let χ : ContDiffBump c :=
    ⟨(b-a)/2, min (c-α) (β-c), by linarith, lt_min (by dsimp [c]; linarith) (by dsimp [c]; linarith)⟩
  refine ⟨χ, χ.contDiff, ?_, ?_⟩
  · rintro t ⟨h₁,h₂⟩
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp [χ,c]
    constructor <;> linarith
  · intro t ht
    by_contra hn
    have hn : t ∈ Function.support χ := hn
    rw [χ.support_eq, Metric.mem_ball, Real.dist_eq] at hn
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hn
    rw [abs_lt] at h₁ h₂
    exact ht ⟨by linarith, by linarith⟩

public theorem makeTorAPI : TorAPI where
  reg h hab hk := nice_reg hab hk h
  unique := by
    intros I K _ _ k a b w h hab hk t ht f u v hu hv he
    obtain ⟨_, hr⟩ := nice_reg hab hk h
    exact hu.unique hv hab hr ht he
  solve := by
    intros I K _ _ k a b w h hab hk t ht x hx f hf hp
    exact solve_nice h hab hk ht hx hf hp
  periodic_rep := periodic_rep
  iso_bound := by
    intro I K _ _ k hk M
    obtain ⟨C, hc, h⟩ := iso_bound I K hk M
    refine ⟨C, hc, ?_⟩
    intro a b hab hl w hw hp hi hg f u hu t ht N hx hf
    exact Iso_of_le (h hab hl hw hp hi hg hu ht hx hf) (Nat.le_succ _)
  solve_top := by
    intro I K _ _ a b α β w h hab ha hb t ht x hx f hf hp
    obtain ⟨χ, hχ, h1, h0⟩ := cutoff hab ha hb
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 51000 ≤ k := ⟨_, le_rfl⟩
    have hsub := Icc_subset_Icc ha.le hb.le
    have hs := ha.trans (hab.trans hb)
    obtain ⟨u, hu, he, hpu, -⟩ := solve_nice (h k) hs hk (hsub ht) (hx _) (hf _) hp
    obtain ⟨_, hr⟩ := nice_reg hs hk (h k)
    let v : Ground (I → K) := fun t x => χ t • u t x
    have heq : EqOn u v (Icc a b) := fun t ht => funext fun _ => by simp [v, h1 _ ht]
    have hc : ContDiff ℝ ∞ v.uncurry := by
      refine contDiff_infty.mpr fun n => ?_
      obtain ⟨z, hz, hze, -, hzc⟩ := solve_nice (h (k+n)) hs (by omega)
        (hsub ht) (hx _) (hf _) hp
      have hz' : z.Class n (Icc α β) := hzc.of_le (by omega)
      have eq := hu.unique hz hs hr (hsub ht) (he.trans hze.symm)
      have e : v.uncurry = fun p => χ (p 0) • z.uncurry p := by
        funext p
        by_cases hm : p 0 ∈ Icc α β
        · simp [Ground.uncurry, v, eq hm]
        · simp [Ground.uncurry, v, h0 _ hm]
      rw [e]
      refine contDiff_iff_contDiffAt.mpr fun p => ?_
      by_cases hm : p 0 ∈ Icc α β
      · exact ((contDiff_infty.mp hχ n).comp (contDiff_apply ℝ ℝ _)).contDiffAt.smul (hz'.at hm)
      · refine (contDiffAt_const (c := (0 : I → K))).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_apply 0).continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hm)]
          with q hq
        simp [h0 _ hq]
    have hs' := Span.Icc hab
    have hu' := hu.mono hsub
    have hv := hu'.congr (fun _ _ _ => (contDiff_infty.mp hc 2).contDiffAt) hs' heq
    exact ⟨v, hv, (hv.class1.pair_congr hu'.class1 hs' heq.symm ht).trans he,
      fun t ht => (hpu t ht).map _, hc⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.PhysProof.makeTorAPI

end

/-!
## Finite propagation for wave evolutions

At high regularity we start with domain of dependence for classical
solutions of the genuine wave equation, and then perturb to add damping and
paralinearization. `LocalFlow.lower` lets us pass to lower levels, including
negative ones, without distributional statements in the classical domain
of dependence result.
-/

section
open SmoothBranching SmoothBranching.Micro

open _root_.Set Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground SmoothBranching.He SmoothBranching.PDE _root_.Filter Branching.Ha SmoothBranching.Ha
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {r M a b t s : ℝ}
  {w : Ground (LC I ℂ)} {u : Ground (I → ℂ)}
  {Ω : ℝ → Set (V 3)} {c : WaveChoice 3} {d : Damp} {k : ℝ}

/-! ## Classical propagation -/

private theorem past_deps {g : V 4 → Mat 4 4} {K Q : Set (V 4)}
    (h : Depends g K {x | x 0 = a}) (ht : ∀ x ∈ K, a ≤ x 0)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hq : IsClosed Q) (hp : ∀ x ∈ K ∩ Q, PastStep g Q x) :
    Depends g (K ∩ Q) {x | x 0 = a} := by
  rintro x ⟨hx, hxq⟩
  obtain ⟨L, hc, hx, hk, b, step⟩ := h x hx
  refine ⟨L ∩ Q, hc.inter_right hq, ⟨hx,hxq⟩, inter_subset_inter_left Q hk,
    b, ?_⟩
  rintro y ⟨hy, hyq⟩
  rcases (ht y (hk hy)).eq_or_lt with he | hlt
  · exact .inr he.symm
  rcases step y hy with (⟨hb, hstep⟩|⟨hb,-⟩)|he
  · exact .inl (.inl ⟨hb, hstep.inter (hp y ⟨hk hy,hyq⟩)⟩)
  · -- A chain of future steps would have to reach b, impossible.
    exfalso
    obtain ⟨z, ⟨hz,hzb⟩, hmax⟩ :=
      (hc.inter_right (isClosed_le (continuous_apply 0)
        (continuous_const (y := b)))).exists_isMaxOn ⟨y,hy,hb.le⟩ (continuous_apply 0).continuousOn
    have haz : a < z 0 := hlt.trans_le (hmax ⟨hy,hb.le⟩)
    obtain (⟨hlt,-⟩|⟨hlt,hstep⟩) := (step z hz).resolve_right haz.ne'
    · exact hlt.not_ge hzb
    let v := sliceFlow (g z)
    have hs := hs z (hk hz)
    have hv : v 0 = 1 := hs.sliceFlow_zero
    obtain ⟨r, hr, hr0, hrb⟩ := ((hstep v (by rw [hv]; norm_num)
      hs.sliceFlow_time.1).and (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).exists
    have eq : (z + r • v) 0 = z 0 + r := by simp [hv]
    have ge : (z + r • v) 0 ≤ b := by rw [eq]; linarith
    exact (show z 0 < (z + r • v) 0 by rw [eq]; linarith).not_ge (hmax ⟨hr, ge⟩)
  · exact .inr he

private theorem principal_le (l : LC I ℂ) (v : Jet2 (I → ℂ)) (h : l.resid v = 0)
    {N : ℝ} (hn : ‖l‖ ≤ N) :
    ‖boxJet l.a v.2‖ ≤ (‖LC.residL I ℂ‖ * N) * ‖v.1‖ := by
  have he : boxJet l.a v.2 = LC.residL I ℂ l (v.1,0) := by
    rw [LC.residL_apply, LC.resid]
    have hz : boxJet (E := I → ℂ) l.a 0 = 0 := by simp [boxJet]
    simpa [hz] using (eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h))
  rw [he]
  have hl := (LC.residL I ℂ).le_opNorm l
  apply ((LC.residL I ℂ l).le_opNorm _).trans
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v.1)]
  exact mul_le_mul_of_nonneg_right
    (hl.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (norm_nonneg _)

private theorem jet_boundary {O : Set (V 3)} (ho : IsOpen O)
    (hu : u.Class 2 (Icc a b)) (ht : t ∈ Icc a b)
    (h : ∀ x ∈ O, u t x = 0 ∧ u.dt t x = 0) :
    ∀ x ∈ closure O, u.j1 t x = 0 := by
  refine fun x hx => EqOn.closure (g := (0 : V 3 → Jet1 _)) ?_
    (hu.j1.space ht).continuous continuous_const hx
  intro y hy
  have eq : u t =ᶠ[𝓝 y] 0 := (ho.eventually_mem hy).mono fun _ hm => (h _ hm).1
  refine Prod.ext (h y hy).1 (funext fun i => ?_)
  rw [(hu.of_le (by decide)).grad ht y i]
  cases i using Fin.cases
  · exact (h y hy).2
  · simp [dx, pd, eq.fderiv_eq]

private theorem class_prop [FinitePropagation]
    (hw : WC.WaveReg (Icc a b) r M w) (hab : a < b)
    (hp : Shop.Past (waveMetric w) (Icc a b) Ω) (ho : IsOpen (Ω a))
    (hu : TorSol (Icc a b) w 0 u)
    (h0 : ∀ x ∈ Ω a, u a x = 0 ∧ u.dt a x = 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ Ω t, u t x = 0 ∧ u.dt t x = 0 := by
  let K := PDE.slab (Icc a b)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨A, hc, eq⟩ := Slab.principal_curve hab.le hw
  let g z := (A.uncurry z)⁻¹
  have hA z (hz : z ∈ K) : A.uncurry z = (w.uncurry z).a := congrFun (eq hz) _
  have hg z (hz : z ∈ K) : GoodA (A.uncurry z) :=
    (hA z hz).symm ▸ (hw.hyp _ hz).goodA _
  have hcd z (hz : z ∈ K) : ContDiffAt ℝ 1 g z := hc.contDiffAt.matrix_inv (hg z hz).1.det_ne
  have hs z (hz : z ∈ K) : Sliced (g z) :=
    ⟨(hg z hz).1.inv, by unfold g; rw [ (hg z hz).1.inv_inv, (hg z hz).2]; norm_num⟩
  have per t (ht : t ∈ Icc a b) : PDE.IsPeriodic (slice g t) := by
    intro x p
    simp only [slice, g, uncurry_tx, eq ht]
    exact congrArg (fun z : LC I ℂ => z.a⁻¹) ((hw.tor t ht).per x p)
  have dep := past_deps (FinitePropagation.slab ordConnected_Icc ha
    (fun _ hz => (hcd _ hz).continuousAt.continuousWithinAt) hs per)
    (fun _ hz => hz.1) hs hp.isClosed (fun z hz =>
      (hp.step z hz.2 hz.1).congr (congrArg Inv.inv (hA z hz.1).symm))
  let C := ‖LC.residL I ℂ‖ * (embedC 3 r * M)
  have hr z (hz : z ∈ K) :
      ‖wavePrincipal (g z)⁻¹ u.uncurry z‖ ≤ C * ‖(u.uncurry z, grad u.uncurry z)‖ := by
    rw [show (g z)⁻¹ = _ from (hg z hz).1.inv_inv, hA z hz]
    have h := principal_le _ _ (hu.eqn _ hz (sp z))
      ((hw.tor _ hz).norm_le_sob (by push_cast; linarith [hw.threshold]) (sp z))
    simp only [Ground.j2, Ground.j1, tx_sp] at h
    exact h
  have hb z (hz : z ∈ Shop.region Ω) (ht : z 0 = a) :
      u.uncurry z = 0 ∧ grad u.uncurry z = 0 := by
    have e : u.j1 (z 0) (sp z) = 0 := by
      change sp z ∈ closure (Ω (z 0)) at hz
      rw [ht] at hz ⊢
      exact jet_boundary ho hu.smooth ha h0 _ hz
    simp only [Ground.j1, tx_sp] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  intro t ht x hx
  obtain ⟨h, dh⟩ := FinitePropagation.zero dep (fun _ h => hcd _ h.1) (fun _ h => hs _ h.1)
    (fun _ h => hu.smooth.at h.1) (continuousOn_const (c := C)) (fun _ h => hr _ h.1)
    (fun _ h => hb _ h.1.2 h.2) (tx t x)
    ⟨ht, by simpa [Shop.region] using subset_closure hx⟩
  exact ⟨by simpa using h, (hu.class1.grad ht x 0).symm.trans (congrFun dh 0)⟩

/-! ## Passing to para and other levels -/

variable {C : ℝ} {O : Set (V 3)}

private theorem torOpen (h : WaveInward O c d k) : TorOpen O :=
  let ⟨_, hs⟩ := h.inward
  hs.torOpen

omit [Fintype I] in
private theorem distr {x : Arr (WaveIdx 3 I)} (hx : Fits (waveWt s) x) :
    VDistr x :=
  ⟨_, hx.wmono (vsob_le_waveWt _)⟩

section
variable [ParaAPI]

omit [Fintype I] in
private theorem kernel_st {st : Stencil 3} (h : st.Inward O) :
    IsKernel (waveWt (I := I) s) (Vanish O) (st.extend O) :=
  ⟨maps_extend _ _ h.torOpen.isOpen, fun hx => (h.extend_eq_zero_iff (distr hx)).symm⟩

omit [Fintype I] in
private theorem kernel (h : WaveInward O c d k) :
    ∃ P, IsKernel (waveWt (I := I) s) (Vanish O) P :=
  let ⟨_, hs⟩ := h.inward
  ⟨_, kernel_st hs⟩

end

private abbrev trueGen (w : Ground (LC I ℂ)) := generator .actual 0 0 w

variable [ParaPhysAPI] [PhaseAPI] [WaveGenAPI] [FinitePropagation]

private theorem base_flow (hw : WC.WaveReg (Icc a b) r M w)
    (hp : WavePast (Icc a b) Ω c d k w)
    (h : WP (waveQ 20) a b (instant (trueGen w)) C) :
    LocalFlow (waveWt 20) a b (instant (trueGen w)) (fun t => Vanish (Ω t)) := by
  intro x hx hz
  rw [wpFlow_apply]
  have hy := h.solve hx h.pgValid.zero_mem
  generalize wpSolve _ _ _ _ _ = y at *
  rcases h.left.2.eq_or_lt with rfl | hab
  · exact hy.init.symm ▸ hz
  rw [← forcePath_zero (K := ℂ)] at hy
  obtain ⟨u, hu, ⟨_, hwu⟩, he, heq⟩ := realize_C hw hab DampOK.zero le_rfl
    (f := 0) (fun _ _ => ⟨continuous_const, fun _ _ => rfl⟩)
    (by rw [forcePath_zero]; exact h.pgValid.zero_mem) hy
  rw [Damp.opC_off, add_zero] at heq
  have hp' t ht := WaveBall.pair hwu t ht
  have hsol : TorSol (Icc a b) w 0 u :=
    ⟨hu, fun _ ht => (hp' _ ht).1.per,
      fun t ht x => (WaveChoice.op_actual ..).symm.trans (congrFun (heq ht) x)⟩
  have op t ht := torOpen (hp.slice t ht)
  have hv (t) (ht : t ∈ Icc a b) :
      Vanish (Ω t) (y t) ↔ ∀ x ∈ Ω t, u t x = 0 ∧ u.dt t x = 0 := by
    have ha : analyzePhase (u.pair t) = y t := by
      rw [he t ht, PhaseAPI.analyze_synth (pg_eval hy.mem ht)]
    rw [← ha]
    exact PhaseAPI.vanish (phaseCP_of_mem ⟨_, hp' _ ht⟩) (op _ ht)
  exact (hv b h.right).mpr (class_prop hw hab hp.past (op _ h.left).isOpen hsol
    ((hv a h.left).mp (hy.init.symm ▸ hz)) b h.right)

omit [ParaPhysAPI] [PhaseAPI] [WaveGenAPI] [FinitePropagation] in
private theorem allows21 (hw : WC.WaveReg (Icc a b) r M w) : c.Allows r 21 :=
  fun _ => ⟨by linarith [hw.threshold], by linarith [hw.threshold]⟩

variable [WaveWPAPI] [ParaAPI] [DampAPI]

private theorem local21 (hw : WC.WaveReg (Icc a b) r M w) (hab : a ≤ b)
    (hc : c.Good) (hd : DampOK d) (hk : 0 ≤ k)
    (hp : WavePast (Icc a b) Ω c d k w) :
    LocalSol (waveWt 21) a b (wave c d k w) (fun t => Vanish (Ω t)) := by
  have hs := allows21 (c := .actual) hw
  have pair : PairWP (Icc a b) (waveWt 21) (waveWt 20) (trueGen w) := by
    have h := hw.wave_pair (c := .actual) trivial DampOK.zero le_rfl hs
    norm_num only at h
    exact h
  obtain ⟨_, lo⟩ := pair.low
  obtain ⟨_, hi⟩ := pair.high
  have hl := lo.localSol pair.compact pair.maps pair.cont
    (R := fun t => Vanish (Ω t))
    (fun t ht => kernel (hp.slice t ht))
    (fun _ _ h sub => base_flow (hw.restrict sub) (hp.mono sub) (lo.wp h sub))
    .rfl
  have eq : wave c d k w =
      instant (trueGen w) + instant (generator c d k w - trueGen w) := by
    rw [map_sub, add_sub_cancel]
    rfl
  rw [eq]
  refine hl.perturb (hi.wp hab .rfl) (fun t ht => kernel (hp.slice t ht)) ?_ ?_ ?_
  · obtain ⟨_, _, bd⟩ := WaveGenAPI.compare (by decide) I c.stencils
      (by linarith [hw.threshold]) hs.guard
    let G := fun t => WC.trueGen (w t) - c.gen (w t)
    have hm : MapsOn (Icc a b) (waveWt (21-1)) (waveWt 21) G :=
      ⟨_, fun t ht => bd rfl hc (hw.tor t ht)⟩
    have e : generator c d k w - trueGen w = -G + d.gen k := by
      funext t
      simp [trueGen, generator, G, WaveChoice.actual_gen]
      abel
    rw [e]
    exact (hm.neg.wmono (waveWt_mono (by norm_num)) le_rfl).add (hd.maps hk _)
  · intro y hy
    rw [map_sub]
    exact (hw.wave_path_cont hd hk (allows21 hw) hy).sub
      (hw.wave_path_cont DampOK.zero le_rfl hs hy)
  · intro t ht x hx hz
    have hi : WaveInward (Ω t) .actual 0 0 :=
      ⟨(hp.slice t ht).inward, (fun _ _ h => by cases h), fun h => (h rfl).elim⟩
    exact (vanish_gen hw hd (allows21 hw) (hp.slice t ht) ht hx hz).sub
      (vanish_gen hw DampOK.zero hs hi ht hx hz)

public theorem local_wave (hw : WC.WaveReg (Icc a b) r M w) (hab : a ≤ b)
    (hc : c.Good) (hd : DampOK d) (hk : 0 ≤ k)
    (hs : c.Allows r s)
    (hp : WavePast (Icc a b) Ω c d k w) :
    LocalSol (waveWt s) a b (wave c d k w) (fun t => Vanish (Ω t)) := by
  rcases le_total 21 s with h|h
  · exact (local21 hw hab hc hd hk hp).mono (waveWt_mono h)
  have pair := hw.wave_pair hc hd hk hs
  obtain ⟨_, wp⟩ := pair.low
  obtain ⟨_, hi⟩ := (hw.wave_pair hc hd hk (allows21 hw)).high
  refine wp.localSol pair.compact pair.maps pair.cont (fun t ht => kernel (hp.slice t ht)) ?_ .rfl
  intro a b hab sub
  have h21 := (local21 (hw.restrict sub) hab hc hd hk (hp.mono sub)).flow
    (hi.wp hab sub) (fun _ _ => Vanish.zero)
  obtain ⟨_, ha⟩ := (hp.slice a (sub (left_mem_Icc.mpr hab))).inward
  obtain ⟨_, hb⟩ := (hp.slice b (sub (right_mem_Icc.mpr hab))).inward
  exact h21.lower (waveWt_mono (by linarith)) (hi.wp hab sub) (wp.wp hab sub)
    (kernel_st ha) (kernel_st hb) (kernel_st ha).maps
    (fun _ hx => ha.vanish_sub_extend (distr hx))

end

open SmoothBranching SmoothBranching.Micro

open _root_.Set Branching.Ground SmoothBranching.Ground SmoothBranching.He Branching.Ha SmoothBranching.Ha _root_.Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-! ## Workshop

For solutions on the chamber, the analyzed trajectory solves a trajectory
equation where source is only prescribed up to vanishing there. Locality
gives uniqueness up to this vanishing; the chamber projector (restriction
followed by extension) removes the ambiguity. This also gives quantitative
estimates, by comparison with full torus trajectories.

For existence, the trajectory constructed from the torus solution is its
projection. A second application of `HighPath.synth` realizes the projection
by a C² field, and we use locality of the generator to compare residuals.
-/

variable {I : Type} [Fintype I] {m : Machine I} {c : Shop} {a b t r M s : ℝ}
  {u v f : Ground (I → ℝ)}

local notation "T" => Icc a b

private structure Low (m : Machine I) (a b : ℝ) (y F : Traj (WaveIdx 3 I)) : Prop where
  sol : TrajSol (waveQ 1) a b (machineWave m) (y a) F y
  mem : (wpg (Icc a b) (waveWt 1)).mem F

variable {y z F G : Traj (WaveIdx 3 I)}

private theorem Low.sub (h : Low m a b y F) (g : Low m a b z G) :
    Low m a b (y-z) (F-G) :=
  ⟨h.sol.sub (fixedQ_good ..) g.sol, (wpg_valid ..).sub_mem h.mem g.mem⟩

private theorem Low.intro {x} (hs : 1 ≤ s)
    (hy : TrajSol (waveQ s) a b (machineWave m) x F y)
    (hf : (wpg T (waveWt s)).mem F) :
    Low m a b y F :=
  ⟨by rw [hy.init]; exact hy.wmono (waveWt_mono hs), wpg_mem_mono hf (waveWt_mono hs)⟩

variable (h : m.Regular c r (Icc a b) M)

private theorem allows_one (h : m.Regular c r T M) : m.choice.Allows r 1 :=
  fun _ => ⟨by linarith [(machine_waveReg h).threshold], by linarith [(machine_waveReg h).threshold]⟩

local notation "P" => c.st.extend c.out

variable [WaveGenAPI]

include h in
private theorem Low.force [ParaAPI] [DampAPI] (hab : a < b) (hy : Low m a b y F)
    (hz : ∀ t ∈ T, P (y t) = 0) :
    ∀ t ∈ T, Vanish c.out (F t) := by
  have hw := machine_waveReg h
  have hg := hw.wave_mem h.damp h.k (allows_one h) hy.sol.mem
  have hk := kernel_st (s := 1) (I := I) h.shop.out
  have hk' := kernel_st (s := 1-1) (I := I) h.shop.out
  have hd := hk'.maps.path hy.sol.deriv (convex_Icc ..)
    ((wpg_fitsOn hg).add ((wpg_fitsOn hy.mem).wmono (waveWt_mono (by norm_num))))
  have hd := hd.congr (z := 0) (fun t ht => hz t ht) (fun _ _ => rfl)
  intro t ht
  have hf := pg_eval hy.sol.mem ht
  have hv := vanish_gen hw h.damp (allows_one h) ((machine_past_out h).slice t ht) ht hf
    ((hk.iff hf).mpr (hz t ht))
  have he : P (machineWave m y t + F t) = 0 :=
    funext fun i => (uniqueDiffOn_Icc hab t ht).eq_deriv _ (hd i t ht)
      (hasDerivWithinAt_const _ _ (0 : ℂ))
  have eq : P (machineWave m y t) = 0 := h.shop.out.extend_zero hv
  rw [map_add, eq, zero_add] at he
  exact (hk.iff (pg_eval hy.mem ht)).mpr he

variable [PhaseAPI]

omit [WaveGenAPI] in
private theorem vanish_force {O} (ho : TorOpen O) {f : V 3 → I → ℝ} (hf : FieldCP f) :
    Vanish O (analyzeForce f) ↔ ∀ x ∈ O, f x = 0 := by
  have hz : FieldCP (0 : V 3 → I → ℝ) := ⟨continuous_const, fun _ _ => rfl⟩
  rw [analyzeForce_eq, PhaseAPI.vanish ⟨hz,hf⟩ ho]
  simp

omit [WaveGenAPI] in
private theorem vanish_sub {O} (ho : TorOpen O) {f g : V 3 → I → ℝ}
    (hf : FieldCP f) (hg : FieldCP g) :
    Vanish O (analyzeForce f - analyzeForce g) ↔ EqOn f g O := by
  rw [← map_sub, vanish_force ho ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩]
  simp [EqOn, sub_eq_zero]

variable [ParaPhysAPI] (hab : a < b) (hn : m.NoDelay)
include h hab hn in
private theorem low_of (hw : (Wave 20 T).mem u) (hu : u.Class 2 T) :
    Low m a b (phasePath u) (forcePath (m.op u)) ∧ ∀ t ∈ T, FieldCP (m.op u t) := by
  have hb := bridge (machine_waveReg h) hab h.damp h.k hw hu (f := m.op u)
    (fun _ ht => (hn.op_apply hu ht).symm)
  exact ⟨⟨hb.traj,hb.force⟩,hb.cp⟩

variable [ParaAPI] [DampAPI]

include h hab hn in
private theorem lift_machine
    (hc : ∀ t ∈ T, FieldCP (f t))
    (hf : (wpg T (waveWt 20)).mem (forcePath f))
    {x} (hy : TrajSol (waveQ 20) a b (machineWave m) x (forcePath f) y) :
    ∃ v, m.Sol c.erase 20 T f v ∧
      ∀ t ∈ T, v.pair t = c.cutPair (synthPhase ℝ (y t)) := by
  have ho := h.shop.out
  have hw := machine_waveReg h
  obtain ⟨u, hu, hwu, he, heq⟩ := realize_R hw hab h.damp h.k hc hf hy
  have hp := HighPath.of_sol hw h.damp h.k hy hf (fun _ _ => by simp [forcePath, analyzeForce_apply])
  obtain ⟨v, hv, hwv, ev⟩ := (hp.extend c.st ho.torOpen.isOpen).synth ℝ hab.le
  have eq t ht : v.pair t = c.cutPair (synthPhase ℝ (y t)) :=
    (ev t ht).trans (PhaseAPI.cut_synth ho (pg_eval hp.mem ht)).symm
  have projected t (ht : t ∈ T) : phasePath v t = P (phasePath u t) := by
    rw [phasePath, phasePath, eq t ht, ← he t ht,
      PhaseAPI.analyze_cut ho (Wave_pair_mem hwu ht)]
  have fixed t (ht : t ∈ T) : P (phasePath v t) = phasePath v t := by
    rw [projected t ht, phasePath, ho.extend_extend (distr (fits_analyzePhase (Wave_pair_mem hwu ht)))]
  refine ⟨v, ⟨hwv, ?_, hv, ?_⟩, eq⟩
  · intro t ht
    have hm := Wave_pair_mem hwv ht
    have sy : synthPhase ℝ (phasePath v t) = v.pair t := PhaseAPI.synth_analyze hm
    have id : c.cutPair (v.pair t) = v.pair t := by
      rw [← sy, PhaseAPI.cut_synth (y := phasePath v t) ho (fits_analyzePhase hm), fixed t ht]
    exact ⟨⟨congrArg Prod.fst id, Shop.safe_erase⟩,
      ⟨congrArg Prod.snd id, Shop.safe_erase⟩⟩
  · obtain ⟨lv, cv⟩ := low_of h hab hn hwv hv
    obtain ⟨lu, cu⟩ := low_of h hab hn hwu hu
    intro t ht
    rw [← show m.op u t = f t from (hn.op_apply hu ht).trans (heq ht)]
    exact (vanish_sub ho.torOpen (cv t ht) (cu t ht)).mp
      ((lv.sub lu).force h hab (fun t ht => by
        rw [Pi.sub_apply, map_sub, fixed t ht, projected t ht, sub_self]) t ht)

omit [WaveGenAPI] [ParaPhysAPI] [ParaAPI] [DampAPI] in
private theorem forcing (hf : (c.force 20 T).mem f) :
    (∀ t ∈ T, FieldCP (f t)) ∧ (wpg T (waveWt 20)).mem (forcePath f) := by
  obtain ⟨N, -, hc, hw⟩ := hf
  norm_num at hw
  exact source hc ⟨_, hw⟩

variable [WaveWPAPI] [PDE.FinitePropagation]

include h hab hn

private theorem safe (hu : m.Sol c.erase 20 T f u)
    (hx : (c.state 20 a).mem (u.pair a))
    (hf : (c.force 20 T).mem f) :
    m.Sol c 20 T f u := by
  obtain ⟨lo, cp⟩ := low_of h hab hn hu.wave hu.smooth
  have p := machine_past_inner h
  have loc := local_wave (machine_waveReg h) hab.le h.choice h.damp h.k (allows_one h) p
  have v t (ht : t ∈ T) :
      Vanish (c.inner t) (phasePath u t) ↔ ∀ x ∈ c.inner t, u t x = 0 ∧ u.dt t x = 0 :=
    PhaseAPI.vanish (phaseCP_of_mem (Wave_pair_mem hu.wave ht)) (torOpen (p.slice t ht))
  have init : Vanish (c.inner a) (phasePath u a) :=
    (v _ (left_mem_Icc.mpr hab.le)).mpr fun x hx' =>
      let h := (Shop.state_mem.mp hx).1
      ⟨h.1.2 x hx', h.2.2 x hx'⟩
  obtain ⟨_, hs, -⟩ := hf
  have source t (ht : t ∈ T) : Vanish (c.inner t) (forcePath (m.op u) t) :=
    (vanish_force (torOpen (p.slice t ht)) (cp t ht)).mpr (fun x hx =>
      (hu.eqn t ht (h.shop.sub t hx)).trans (hs t ht x hx))
  refine ⟨hu.wave, fun t ht => ?_, hu.smooth, hu.eqn⟩
  have hz := (v t ht).mp (loc lo.sol lo.mem init source t ht)
  have h := hu.fits t ht
  exact ⟨⟨h.1.1, fun x hx => (hz x hx).1⟩, ⟨h.2.1, fun x hx => (hz x hx).2⟩⟩

omit hab hn [WaveGenAPI] [ParaPhysAPI] [ParaAPI] [DampAPI] [WaveWPAPI] [PDE.FinitePropagation] in
private theorem fixed (hu : m.Sol c 20 T f u) (ht : t ∈ T) :
    P (phasePath u t) = phasePath u t := by
  have id : c.cutPair (u.pair t) = u.pair t :=
    Prod.ext (hu.fits _ ht).1.1 (hu.fits _ ht).2.1
  rw [phasePath, ← PhaseAPI.analyze_cut h.shop.out (Wave_pair_mem hu.wave ht), id]

private theorem compare (hu : m.Sol c 20 T f u) {g : Ground (I → ℝ)}
    (hy : Low m a b y (forcePath g)) (hc : ∀ t ∈ T, FieldCP (g t))
    (he : ∀ t ∈ T, EqOn (g t) (f t) c.out)
    (hx : phasePath u a = y a) :
    ∀ t ∈ T, phasePath u t = P (y t) := by
  obtain ⟨lo, cp⟩ := low_of h hab hn hu.wave hu.smooth
  have loc := local_wave (machine_waveReg h) hab.le h.choice h.damp h.k (allows_one h)
    (machine_past_out h)
  have dif := lo.sub hy
  intro t ht
  have hz := h.shop.out.extend_zero (loc dif.sol dif.mem
    (by rw [Pi.sub_apply, hx, sub_self]; exact Vanish.zero)
    (fun t ht => (vanish_sub h.shop.out.torOpen (cp t ht) (hc t ht)).mpr
      ((hu.eqn t ht).trans (he t ht).symm))
    t ht)
  rw [Pi.sub_apply, map_sub, fixed h hu ht] at hz
  exact sub_eq_zero.mp hz

private theorem runs : m.Runs c a b where
  ex hx hf := by
    obtain ⟨⟨hd,hv⟩, hmem⟩ := Shop.state_mem.mp hx
    obtain ⟨_, hp⟩ := machine_wp h hab.le (allows20 (machine_waveReg h))
    obtain ⟨hc,hF⟩ := forcing hf
    obtain ⟨y, hy⟩ := hp.ex (fits_analyzePhase hmem) hF
    obtain ⟨u, hu, he⟩ := lift_machine h hab hn hc hF hy
    have he := he a hp.left
    rw [hy.init, PhaseAPI.synth_analyze hmem] at he
    have eq := he.trans (Prod.ext hd.1 hv.1)
    exact ⟨u, safe h hab hn hu (eq.symm ▸ hx) hf, eq⟩
  unique hu hv he := by
    obtain ⟨lo, cp⟩ := low_of h hab hn hv.wave hv.smooth
    intro t ht
    have hz := compare h hab hn hu lo cp hv.eqn (congrArg analyzePhase he) t ht
    rw [fixed h hv ht] at hz
    exact congrArg Prod.fst (PhaseAPI.inject (phaseCP_of_mem (Wave_pair_mem hu.wave ht))
      (phaseCP_of_mem (Wave_pair_mem hv.wave ht)) hz)

private theorem estimate (hs : 1 ≤ s) {A B C}
    (p : PhaseProps I ℝ A)
    (bd : Bd (waveWt s) (waveWt s) (c.st.extend c.out (I := Bool × I)) B)
    (wp : WP (waveQ s) a b (machineWave m) C) :
    m.Estimate c s a b (A * B * A * C) := by
  intro f u R d hu hx hf hd hb
  obtain ⟨hc, h20⟩ := forcing (Shop.force_mem_of_le hf (le_max_right ..))
  obtain ⟨_, -, -, hw⟩ := Shop.force_mem_of_le hf (le_max_left ..)
  have hF := (p.path_force (pg_cont h20) hw).mem
  obtain ⟨y, hy⟩ := wp.ex (fits_analyzePhase ⟨_, hx⟩) hF
  have eq := compare h hab hn hu (Low.intro hs hy hF) hc
    (fun _ _ _ _ => rfl) hy.init.symm
  have bound := p.bound_integral wp hy hF hx hd hb
  simp only [mul_assoc] at bound ⊢
  refine ⟨mul_nonneg p.pos.le (mul_nonneg bd.nonneg bound.nonneg),
    hu.smooth.of_le (by decide), fun t ht => ?_⟩
  exact p.of_analyze (phaseCP_of_mem (Wave_pair_mem hu.wave ht))
    (show Ball _ (phasePath u t) _ from (eq t ht).symm ▸ bd.ap (bound.bound _ ht))

omit h hab hn

public theorem makeWavePhysicalAPI : WavePhysicalAPI where
  gen_local := by
    intro I _ T' r M s w hw c _ d hd k _ hs O hi t ht x hx hz
    exact vanish_gen hw hd hs hi ht hx hz
  localSol := by
    intro I _ a b r M s w hw hab c hc d hd k hk hs Ω hp
    exact local_wave hw hab hc hd hk hs hp
  bridge := by
    intro I _ a b r M l hl hab c _ d hd k hk u hw hu f he
    exact bridge hl hab hd hk hw hu he
  bridge_C := by
    intro I _ a b r M l hl hab c _ d hd k hk u hw hu f he
    exact bridge_C hl hab hd hk hw hu he
  noDelay_runs h hn hab := runs h hab hn
  noDelay_estimate I _ st s hs := by
    obtain ⟨A, p⟩ := PhaseAPI.props I ℝ
    obtain ⟨B, hB, bd⟩ := wave_extend (I := I) st s
    refine ⟨_, mul_pos (mul_pos p.pos hB) p.pos, ?_⟩
    intro a b r M m c h hn hab eq _ C hw
    subst st
    exact estimate h hab hn hs p (bd _ h.shop.out.torOpen.isOpen) hw
  noDelay_lift := by
    intro I _ a b r M m c h hn hab x y hy
    refine lift_machine h hab hn (fun _ _ => ⟨continuous_const, fun _ _ => rfl⟩) ?_ (x := x) ?_
    · rw [forcePath_zero]
      exact (wpg_valid ..).zero_mem
    · rw [forcePath_zero]; exact hy

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Micro.PhysProof.makeWavePhysicalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysProof
