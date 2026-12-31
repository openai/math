module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Calculus.RightDerivative.Calculus
import OAI.Analysis.Calculus.JetBounds.Pointwise
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Compactness of paths of periodic fields

Two ingredients for taking limits of evolution equations here and
(in different generality) in the universal sampling argument:

* `compact_paths`: compactness in $C([a, b]; C^k)$ assuming a bounded
  extra derivative and Lipschitz through values in time.
* `integral_limit`: DCT given uniform Lipschitz and a.e. convergence of
  right derivatives.

Apply both for a vanishing viscosity lemma with varying terminal times
(`IncompressibleFlow.Vorticity.Chamber.Euler.vanishing`). Use the right-derivative formalism
since the background can be discontinuous (just right continuous).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace Vorticity.Limit

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastVorticity

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L a b : ℝ}

/-! ## Compact embedding for snapshots -/

open BoundedContinuousFunction Metric

private def snapshot (k : ℕ) (L A : ℝ) : Set (BUC k (V d) E) :=
  {f | SpatiallyPeriodic (k+1 : ℕ) L ⇑f ∧ bcNorm (k+1) ⇑f ≤ A}

private lemma modulus (k : ℕ) (hL : 0 < L) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f g : BUC k (V d) E}, f ∈ snapshot k L A → g ∈ snapshot k L A →
      (∀ x, dist (f x) (g x) ≤ δ) → dist f g < ε := by
  obtain ⟨δ, hδ, h⟩ := small_jetNorm_of_small (E := V d) (F := E) k 1 (A+A)
    zero_lt_one (half_pos hε)
  refine ⟨δ, hδ, fun hf hg hb => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (BUC.norm_le_iff.mpr (fun _ _ => h
    (fun z _ => ((hf.1.jetOn hL z trivial).weaken hf.2).sub
      ((hg.1.jetOn hL z trivial).weaken hg.2))
    (fun z _ => (dist_eq_norm ..).ge.trans (hb z)))) (half_lt_self hε)

private lemma snapshot_compact [ProperSpace E] (k : ℕ) (hL : 0 < L) (A : ℝ) :
    IsCompact (closure (snapshot (E := E) (d := d) k L A)) := by
  let D := closure (perBox (d := d) L)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closure_perBox L)
  let S := snapshot (E := E) (d := d) k L A
  let R (f : S) : D →ᵇ E := mkOfCompact ⟨_, f.val.continuous.comp continuous_subtype_val⟩
  -- On this family, uniform convergence of values on D suffices.
  have hr : IsUniformInducing R := by
    rw [Metric.isUniformInducing_iff]
    refine ⟨uniformContinuous_iff.mpr (fun ε hε => ⟨ε, hε, fun {f g} h =>
      lt_of_le_of_lt ((dist_le dist_nonneg).mpr (fun x => f.val.dist_apply_le g.val x)) h⟩), ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := modulus (E := E) (d := d) k hL A hε
    refine ⟨δ, hδ, fun {f g} h => hm f.property g.property fun x => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift_mem_perBox hL x
    rw [← f.property.1.per.perShift x n, ← g.property.1.per.perShift x n]
    exact (dist_coe_le_dist ⟨_, subset_closure hn⟩).trans h.le
  have hc : IsCompact (closure (range R)) := arzela_ascoli _ (isCompact_closedBall (0 : E) A) _
    (by
      rintro _ x ⟨f, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((f.property.1.norm_le hL x).trans f.property.2)) (by
      apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ A.toNNReal
      rintro ⟨_, f, rfl⟩
      change LipschitzWith _ (D.domRestrict ⇑f.val)
      rw [← lipschitzOnWith_iff_restrict]
      apply LipschitzWith.lipschitzOnWith
      exact lipschitzWith_of_nnnorm_fderiv_le
        (f.property.1.smooth.differentiable (by simp)) (fun x => by
          rw [← NNReal.coe_le_coe]
          refine le_trans ?_ (le_max_left A 0)
          simpa using ((f.property.1.jetOn hL x trivial).weaken f.property.2).fderiv_le
            zero_lt_one (by omega)))
  have hs : TotallyBounded (univ : Set S) := by
    rw [← totallyBounded_image_iff hr, image_univ]
    exact hc.totallyBounded.subset subset_closure
  have ht : TotallyBounded S := by simpa using hs.image uniformContinuous_subtype_val
  exact ht.closure.isCompact_of_isClosed isClosed_closure

/-! ## Compact paths -/

/-- A path with a spare derivative, and a Lipschitz bound on values. -/
structure PathBound (k : ℕ) (L : ℝ) (I : Set ℝ) (B M : ℝ)
    (u : ℝ → V d → E) : Prop where
  reg : ∀ t ∈ I, SpatiallyPeriodic (k+1 : ℕ) L (u t)
  bound : ∀ t ∈ I, bcNorm (k+1) (u t) ≤ B
  lip : ∀ t ∈ I, ∀ s ∈ I, ∀ x, dist (u t x) (u s x) ≤ M * dist t s

/-- Such paths belong to one compact in continuous maps from time to BUC. -/
lemma compact_paths [ProperSpace E] (k : ℕ) (hL : 0 < L) (a b B M : ℝ) :
    ∃ D : Set (Icc a b →ᵇ BUC k (V d) E), IsCompact D ∧ (∀ f ∈ D, ∀ t, IsPer L ⇑(f t)) ∧
      ∀ u, PathBound k L (Icc a b) B M u → ∃ f ∈ D, ∀ t, ⇑(f t) = u t := by
  let S := {u : ℝ → V d → E | PathBound k L (Icc a b) B M u}
  let p (u : S) (t : Icc a b) :=
    ((u.property.reg t t.property).of_le (Nat.cast_le.mpr (Nat.le_succ k))).buc hL
  have hp u t : p u t ∈ snapshot k L B :=
    ⟨u.property.reg t t.property, u.property.bound t t.property⟩
  have he : Equicontinuous p := by
    refine UniformEquicontinuous.equicontinuous (uniformEquicontinuous_iff.mpr fun ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := modulus (E := E) (d := d) k hL B hε
    have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left ..)
    refine ⟨_, div_pos hδ hM, fun t s hts u => h (hp u t) (hp u s) fun x => ?_⟩
    exact (u.property.lip _ t.property _ s.property x).trans
      ((mul_le_mul_of_nonneg_right (le_max_right 1 M) dist_nonneg).trans
        ((lt_div_iff₀' hM).mp hts).le)
  let P u := mkOfCompact ⟨_, he.continuous u⟩
  refine ⟨closure (range P), arzela_ascoli _ (snapshot_compact k hL B) _ ?_ ?_, ?_,
    fun u hu => ⟨P ⟨u, hu⟩, subset_closure (mem_range_self _), fun _ => rfl⟩⟩
  · rintro _ _ ⟨u, rfl⟩
    exact subset_closure (hp u _)
  · simp only [Equicontinuous, EquicontinuousAt, forall_subtype_range_iff]
    exact he
  · intro f hf t i x
    have hc x : Continuous (fun g : Icc a b →ᵇ BUC k (V d) E => g t x) :=
      (BUC.evalCLM ℝ x).continuous.comp (continuous_eval_const t)
    refine closure_minimal ?_ (isClosed_eq (hc _) (hc _)) hf
    rintro _ ⟨u, rfl⟩
    exact (hp u t).1.per i x

/-! ## Passing time integrals -/

variable {M : ℝ}

private def Dominated (a b M : ℝ) (f : ℝ → E) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc a b)) ∧
  ∀ᵐ t ∂volume.restrict (Ioc a b), ‖f t‖ ≤ M

omit [NormedSpace ℝ E] in
private lemma dominated_limit {f : ℕ → ℝ → E} {g : ℝ → E}
    (hf : ∀ n, Dominated a b M (f n))
    (ht : ∀ᵐ t ∂volume.restrict (Ioc a b), Tendsto (f · t) atTop (𝓝 (g t))) :
    Dominated a b M g := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hf n).1) ht, ?_⟩
  filter_upwards [ht, ae_all_iff.mpr fun n => (hf n).2] with t ht hf
  exact le_of_tendsto ht.norm (.of_forall hf)

omit [NormedSpace ℝ E] in
private lemma Dominated.int {g : ℝ → E} (hg : Dominated a b M g) (hab : a ≤ b) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (.of_bound measure_Ioc_lt_top hg.1 M hg.2)

private lemma derivative_bound {u g : ℝ → E} (hg : HasDerivR u g (Icc a b))
    (hm : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, dist (u t) (u s) ≤ M * dist t s) :
    Dominated a b M g := by
  -- Use slope approximations on the interior.
  obtain ⟨r, _, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let y n t := min (t + r n) b
  have hy n t (h : t ∈ Ioo a b) : t < y n t := lt_min ((lt_add_iff_pos_right _).mpr (hr n)) h.2
  have hy' n : MapsTo (y n) (Ioo a b) (Icc a b) :=
    fun t h => ⟨h.1.le.trans (hy n t h).le, min_le_right ..⟩
  apply dominated_limit (f := fun n t => slope u t (y n t))
  · intro n
    rw [Dominated, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ⟨ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo, ?_⟩
    · simp_rw [slope_def_module]
      have hc : ContinuousOn (y n) (Ioo a b) := by unfold y; fun_prop
      exact ((hc.sub continuousOn_id).inv₀ fun t h => (sub_pos.mpr (hy n t h)).ne').smul
        ((hg.cont.comp hc (hy' n)).sub (hg.cont.mono Ioo_subset_Icc_self))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [slope_def_module, norm_smul, norm_inv, ← dist_eq_norm, ← dist_eq_norm]
      exact (inv_mul_le_iff₀' (dist_pos.mpr (hy n t ht).ne')).mpr
        (hm _ (hy' n ht) _ (Ioo_subset_Icc_self ht))
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hg.right ⟨ht.1.le, ht.2⟩)).comp
    exact tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [min_eq_left ht.2.le] using (hr'.const_add t).min (tendsto_const_nhds (x := b)),
      .of_forall fun n => ⟨(hy n t ht).le, (hy n t ht).ne'⟩⟩

/-- DCT for derivatives of uniformly Lipschitz paths. -/
lemma integral_limit [CompleteSpace E] (hab : a ≤ b)
    {U G : ℕ → ℝ → E} {u g : ℝ → E}
    (hd : ∀ n, HasDerivR (U n) (G n) (Icc a b))
    (hm : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, dist (U n t) (U n s) ≤ M * dist t s)
    (hu : ∀ t ∈ Icc a b, Tendsto (U · t) atTop (𝓝 (u t)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioc a b), Tendsto (G · t) atTop (𝓝 (g t))) :
    IntervalIntegrable g volume a b ∧ u b - u a = ∫ t in a..b, g t := by
  have h n := derivative_bound (hd n) (hm n)
  have hi := tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (h n).1)
    (integrable_const M) (fun n => (h n).2) hg
  rw [intervalIntegral.integral_of_le hab]
  refine ⟨(dominated_limit h hg).int hab, tendsto_nhds_unique
    ((hu b ⟨hab, le_rfl⟩).sub (hu a ⟨le_rfl, hab⟩)) (hi.congr fun n => ?_)⟩
  rw [← intervalIntegral.integral_of_le hab]
  exact (hd n).integral_eq_sub hab ((h n).int hab)

/-- Variant when the limiting derivative is right continuous, allowing
approximation just on strict prefixes. -/
private lemma hasDerivR_limit [CompleteSpace E] {U G : ℕ → ℝ → E} {u g : ℝ → E}
    (hu : ContinuousOn u (Icc a b)) (hg : ContinuousOnR g (Icc a b))
    (htu : ∀ t ∈ Ico a b, Tendsto (U · t) atTop (𝓝 (u t)))
    (htg : ∀ t ∈ Ico a b, Tendsto (G · t) atTop (𝓝 (g t)))
    (hd : ∀ t ∈ Ico a b, ∀ᶠ n in atTop, HasDerivR (U n) (G n) (Icc a t) ∧
      ∀ s ∈ Icc a t, ∀ r ∈ Icc a t, dist (U n s) (U n r) ≤ M * dist s r) :
    HasDerivR u g (Icc a b) := by
  have hi t (ht : t ∈ Ico a b) : IntervalIntegrable g volume a t ∧
      u t - u a = ∫ s in a..t, g s := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hd t ht)
    have hi : Icc a t ⊆ Ico a b := Icc_subset_Ico_right ht.2
    exact integral_limit ht.1 (fun n => (hm (n+m) le_add_self).1)
      (fun n => (hm (n+m) le_add_self).2) (fun _ h => (htu _ (hi h)).comp (tendsto_add_atTop_nat m))
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h =>
        (htg _ (hi (Ioc_subset_Icc_self h))).comp (tendsto_add_atTop_nat m))
  apply HasDerivR.of_right hu
  intro t ht
  obtain ⟨s, hs, hs'⟩ := exists_between ht.2
  have he : HasDerivR u g (Icc a s) := by
    have hd := (hg.mono (Icc_subset_Icc_right hs'.le)).hasDerivR_integral
      (hi _ ⟨ht.1.trans hs.le, hs'⟩).1
    exact ((HasDerivR.const (u a) _).add hd).congr (fun r hr =>
      eq_add_of_sub_eq' (hi r (Icc_subset_Ico_right hs' hr)).2) (fun _ _ => by simp)
  exact he.right ⟨ht.1, hs⟩

/-! ## Vanishing viscosity -/

variable {A : ℝ}

private lemma PathBound.stop {u : ℝ → V d → E} {c : ℝ}
    (h : PathBound k L (Icc a c) A M u) (ha : a ≤ c) (hM : 0 ≤ M) :
    PathBound k L (Icc a b) A M (fun t => u (min t c)) := by
  have ht : MapsTo (min · c) (Icc a b) (Icc a c) :=
    fun t h => ⟨le_min h.1 ha, min_le_right ..⟩
  exact ⟨fun _ h' => h.reg _ (ht h'), fun _ h' => h.bound _ (ht h'), fun _ h' _ h'' x =>
    (h.lip _ (ht h') _ (ht h'') x).trans
      (mul_le_mul_of_nonneg_left
        ((abs_min_sub_min_le_max ..).trans (max_le le_rfl (by simp))) hM)⟩

variable [ProperSpace E]

/-- Compactness assuming the RHS is continuous jointly in state (BUC k),
viscosity and driving signal (`p`, right-continuous with precompact range). -/
private lemma pde_limit {P : Type*} [MetricSpace P] {D : Set P} {p : ℝ → P}
    {f : V d → E} {R : ℝ → ℝ → (V d → E) → V d → E}
    {S : ℝ → (V d → E) → Prop}
    (hL : 0 < L)
    (hS : IsClosed {z : ℝ × BUC k (V d) E | S z.1 ⇑z.2})
    (hd : IsCompact D) (hp : ContinuousOnR p (Icc a b)) (hm : MapsTo p (Icc a b) D)
    {G : ℝ × P × BUC k (V d) E → BUC 0 (V d) E}
    (hg : Continuous G) (hr : ∀ ν t, t ∈ Icc a b → ∀ u : BUC k (V d) E,
      ⇑(G (ν, p t, u)) = R ν t ⇑u)
    (A : ℝ)
    (ap : ∀ ν ∈ Ioc (0 : ℝ) 1, ∃ c ∈ Icc a b, ∃ w, CxPer (k+1 : ℕ) L w (Icc a c) ∧
      HasDtR w (fun t => R ν t (w t)) (Icc a c) ∧ w a = f ∧ S c (w c) ∧
      ∀ t ∈ Icc a c, bcNorm (k+1) (w t) ≤ A) :
    ∃ c ∈ Icc a b, ∃ w, CxPer k L w (Icc a c) ∧
      HasDtR w (fun t => R 0 t (w t)) (Icc a c) ∧ w a = f ∧ S c (w c) := by
  -- An approximating sequence.
  obtain ⟨ν, _, hn, hn'⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  replace hn n := Ioo_subset_Ioc_self (hn n)
  choose e he w hw hdw hw0 hs hb using fun n => ap _ (hn n)
  -- Uniform Lipschitz bound through values, using static compactness.
  have hk := snapshot_compact (E := E) (d := d) k hL A
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (hd.prod hk)).exists_bound_of_continuousOn hg.continuousOn
  have hi n : Icc a (e n) ⊆ Icc a b := Icc_subset_Icc_right (he n).2
  have hpb n : PathBound k L (Icc a (e n)) A (max M 0) (w n) := by
    refine ⟨(hw n).slice, hb n, fun s hs t ht x => ?_⟩
    rw [dist_eq_norm]
    refine (hdw n x).norm_sub ?_ hs ht
    intro t ht
    have ht := Ico_subset_Icc_self ht
    have hu := (hw n).slice t ht
    let g := (hu.of_le (Nat.cast_le.mpr (Nat.le_succ k))).buc hL
    change ‖R _ _ ⇑g x‖ ≤ _
    rw [← hr _ _ (hi n ht)]
    exact le_max_of_le_left ((BUC.norm_apply_le _ x).trans (hM _
      ⟨Ioc_subset_Icc_self (hn n), hm (hi n ht), subset_closure ⟨hu, hb n t ht⟩⟩))
  -- Compactness on the fixed interval (constant extension).
  obtain ⟨K, hK, hper, hmem⟩ := compact_paths (E := E) (d := d) k hL a b A (max M 0)
  choose F hF hFw using fun n => hmem _ ((hpb n).stop (he n).1 (le_max_right ..))
  obtain ⟨⟨c, W⟩, ⟨hc, hW⟩, j, hj, h⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x := fun n => (e n, F n)) (fun n => ⟨he n, hF n⟩)
  let P := projIcc a b (hc.1.trans hc.2)
  have hFw n t (ht : t ∈ Icc a (e n)) : ⇑(F n (P t)) = w n t := by
    rw [hFw]
    simp only [P, projIcc_of_mem _ (hi n ht), min_eq_left ht.2]
  have hWc := W.continuous.comp (f := P) continuous_projIcc
  have ht : Tendsto (fun n => e (j n)) atTop (𝓝 c) := h.fst_nhds
  have ht' : Tendsto (fun n => F (j n)) atTop (𝓝 W) := h.snd_nhds
  have heval {k} x : Continuous (fun f : BUC k (V d) E => f x) := (BUC.evalCLM ℝ x).continuous
  refine ⟨c, hc, _, CxPer.of_buc hWc.continuousOn (fun _ _ => hper W hW _), ?_, ?_, ?_⟩
  · -- Pass right derivatives via DCT on strict prefixes.
    intro x
    have hi' : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
    refine (hasDerivR_limit
      (U := fun n t => F (j n) (P t) x)
      (G := fun n t => G (ν (j n), p t, F (j n) (P t)) x)
      ((heval x).comp hWc).continuousOn
      (continuous_comp_continuousOnR (heval x) (continuous_comp_continuousOnR hg
        ((continuousOnR_of_continuousOn (continuousOn_const (c := 0))).prodMk
          ((hp.mono hi').prodMk (continuousOnR_of_continuousOn hWc.continuousOn)))))
      (fun t _ => ((heval x).tendsto _).comp (ht'.eval tendsto_const_nhds))
      (fun t _ => ((heval x).tendsto _).comp ((hg.tendsto _).comp
        ((hn'.comp hj.tendsto_atTop).prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (ht'.eval tendsto_const_nhds)))))
      (M := max M 0) ?_).congr (fun _ _ => rfl) (fun t ht => congrFun (hr _ _ (hi' ht) _).symm _)
    intro t htc
    filter_upwards [ht.eventually (lt_mem_nhds htc.2)] with n hn
    have hi : Icc a t ⊆ Icc a (e (j n)) := Icc_subset_Icc_right hn.le
    refine ⟨((hdw (j n) x).mono hi).congr (fun s hs => congrFun (hFw _ _ (hi hs)) x) ?_, ?_⟩
    · intro s hs
      dsimp only
      rw [hr _ _ ((Icc_subset_Icc_right (he _).2) (hi hs)), hFw _ _ (hi hs)]
    · intro s hs t ht
      rw [hFw _ _ (hi hs), hFw _ _ (hi ht)]
      exact (hpb _).lip _ (hi hs) _ (hi ht) x
  · ext x
    refine tendsto_nhds_unique (((heval x).tendsto _).comp (ht'.eval tendsto_const_nhds))
      (tendsto_const_nhds.congr fun n => ?_)
    change _ = F (j n) (P a) x
    rw [hFw _ _ ⟨le_rfl, (he _).1⟩, hw0]
  · refine hS.mem_of_tendsto (ht.prodMk_nhds (ht'.eval ((continuous_projIcc.tendsto _).comp ht)))
      (.of_forall fun n => ?_)
    change S _ ⇑(F (j n) (P _))
    rw [hFw _ _ ⟨(he _).1, le_rfl⟩]
    exact hs _

private lemma data {f : ℝ → V d → E} (hf : CxRPer (k+1 : ℕ) L f (Icc a b))
    (hL : 0 < L) :
    ∃ (D : Set (BUC k (V d) E)) (p : ℝ → BUC k (V d) E), IsCompact D ∧
      ContinuousOnR p (Icc a b) ∧ MapsTo p (Icc a b) D ∧ ∀ t ∈ Icc a b, ⇑(p t) = f t := by
  have hk := Nat.cast_le (α := ℕ∞ω) |>.mpr (Nat.le_succ k)
  obtain ⟨p, hp, he⟩ := (hf.of_le hk).exists_buc hL
  obtain ⟨A, hA⟩ := hf.bdd (k+1) le_rfl
  exact ⟨_, p, snapshot_compact k hL A,
    hp.cont, fun t ht => subset_closure
      ⟨by rw [he _ ht]; exact hf.slice t ht, by rw [he _ ht]; exact hA t ht⟩, he⟩

/-- Vanishing viscosity with stopping times. Assumes a uniform bound
through k+1 derivatives for approximate solutions through their
(possibly varying) terminal times satisfying an arbitrary closed
state/time constraint. Obtain an inviscid solution through k derivatives
with the same terminal constraint. Velocity given in terms of the state
and the background, continuously in the C^k topology. -/
theorem _root_.OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Euler.vanishing
    {U : (V d → V d) → (V d → E) → V d → V d}
    {H : ℝ → V d → V d} {F : ℝ → V d → E}
    {B : (V d → V d) → (V d → E) → V d → E} (hB : IsTransport B)
    {f : V d → E} {S : ℝ → (V d → E) → Prop}
    (hk : 2 ≤ k) (hL : 0 < L)
    (hH : CxRPer (k+1 : ℕ) L H (Icc a b)) (hF : CxRPer (k+1 : ℕ) L F (Icc a b))
    (hS : IsClosed {z : ℝ × BUC k (V d) E | S z.1 ⇑z.2})
    (hU : ∃ g : BUC k (V d) (V d) × BUC k (V d) E → BUC k (V d) (V d),
      Continuous g ∧ ∀ v w, ⇑(g (v, w)) = U ⇑v ⇑w)
    (A : ℝ)
    (ap : ∀ ν ∈ Ioc (0 : ℝ) 1, ∃ c ∈ Icc a b, ∃ w, CxPer (k+1 : ℕ) L w (Icc a c) ∧
      TransportEquation B (fun _ => ν) (fun t => U (H t) (w t)) F w (Icc a c) ∧
      w a = f ∧ S c (w c) ∧ ∀ t ∈ Icc a c, bcNorm (k+1) (w t) ≤ A) :
    ∃ c ∈ Icc a b, ∃ w, CxPer k L w (Icc a c) ∧
      TransportEquation B (fun _ => 0) (fun t => U (H t) (w t)) F w (Icc a c) ∧
      w a = f ∧ S c (w c) := by
  let X := BUC k (V d) E
  let Y := BUC k (V d) (V d)
  obtain ⟨g, hg, heg⟩ := hU
  have h1 : 1 ≤ k := by omega
  let G (z : ℝ × (Y × X) × X) :=
    z.1 • ((BUCLin.coordLaplacian ℝ).lift 0 (BUC.orderCLM ℝ hk z.2.2)) -
      hB.bucBil.lift 0 (BUC.orderCLM ℝ h1 (g (z.2.1.1, z.2.2))) (BUC.orderCLM ℝ h1 z.2.2) +
      BUC.orderCLM ℝ (Nat.zero_le k) z.2.1.2
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨_, p, hd, hp, hpm, hpe⟩ := data hH hL
  obtain ⟨_, q, hd', hq, hqm, hqe⟩ := data hF hL
  refine pde_limit (R := fun ν t w => ν • coordLaplacian w - B (U (H t) w) w + F t) hL hS
    (hd.prod hd') (hp.prodMk hq) (fun t ht => ⟨hpm ht, hqm ht⟩) hc ?_ A ap
  intro ν t ht u
  change ν • coordLaplacian ⇑u - B ⇑(g (p t, u)) ⇑u + ⇑(q t) = _
  rw [heg, hpe t ht, hqe t ht]

end Vorticity.Limit

end

end OAI.Analysis.IncompressibleFlow
