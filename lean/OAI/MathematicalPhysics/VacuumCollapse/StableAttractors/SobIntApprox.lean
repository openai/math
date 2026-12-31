module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HLiftVec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

-- internal

/-!
# Approximation properties on bounded Lipschitz domains

Completeness (for high continuous spaces), compactness, interpolation,
and density.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : Set (X d)} {f g : X d → E}
  [FiniteDimensional ℝ E] {n m : ℕ} {L : ℝ} {u : ℕ → X d → E} {r : ℝ}

/-! ## Completeness and pointwise limits

In the high regime, point evaluations are continuous linear functionals.
`cluster`: take convex combinations as for intrinsic Fatou.
-/

-- begin internal

private lemma highRep (hs : HGeom s L) (hn : d < 2*n) (hf : MemH n f s) :
    ∃ g, HOn n g s ∧ f =ᵐ[volIn s] g :=
  ⟨_, (hf.extend_high hs hn).mono (subset_univ _), (hf.ae_extend hs).symm⟩

private lemma shift_lim (hu : ∀ j, MemH n (u j) s)
    (hf : MemH n f s)
    (h : Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0)) (he : f =ᵐ[volIn s] g) :
    Tendsto (fun j => hNorm n (u j - g) s) atTop (𝓝 0) :=
  h.congr fun j => ((hu j).sub hf).norm_congr (EventuallyEq.rfl.sub he)

-- end internal

lemma hOn_complete (hs : HGeom s L) (hn : d < 2*n) (hu : ∀ j, HOn n (u j) s)
    (hc : ∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, hNorm n (u i - u j) s < ε) :
    ∃ f, HOn n f s ∧ Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0) := /-impl-/ by
  have hm := fun i => (hu i).mem
  obtain ⟨f, hf, h⟩ := memH_complete hm hc
  obtain ⟨g, hg, he⟩ := highRep hs hn hf
  exact ⟨g, hg, shift_lim hm hf h he⟩

lemma hOnSpace_complete (hs : HGeom s L) (hn : d < 2*n) :
    (hOnSpace n s E).Complete :=
  ⟨fun hu hc => hOn_complete hs hn hu hc⟩

-- begin internal

private lemma cluster (hs : HGeom s L) (hn : d < 2*n) (hu : ∀ j, HOn n (u j) s)
    {b : ℕ → ℝ} (hb : ∀ j, hNorm n (u j) s ≤ b j) (ht : Tendsto b atTop (𝓝 r)) :
    ∃ g, HOn n g s ∧ hNorm n g s ≤ r ∧
      ∀ x ∈ s, ∀ a, Tendsto (fun j => u j x) atTop (𝓝 a) → g x = a := by
  obtain ⟨f, hf, bd, v, hv, cv⟩ := memH_convex_limit (fun i => (hu i).mem) hb ht
  obtain ⟨g, hg, he⟩ := highRep hs hn hf
  refine ⟨g, hg, (hf.norm_congr he) ▸ bd, fun x hx a ha => ?_⟩
  apply tendsto_nhds_unique _ (tendsto_eval_convex ha (fun j => (hv j).1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have cv' := (shift_lim (fun j => (hv j).2) hf cv he).const_mul (hExtCost E d n L)
  rw [mul_zero] at cv'
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) cv'
  have hc : Convex ℝ {f : X d → E | HOn n f s} :=
    fun _ hf _ hg _ _ _ _ _ => (hf.smul _).add (hg.smul _)
  have hj : HOn n (v j) s :=
    convexHull_min (by rintro _ ⟨i, _, rfl⟩; exact hu i) hc (hv j).1
  exact (hj.sub hg).eval hs hn hx

-- end internal

lemma hOn_fatou (hs : HGeom s L) (hn : d < 2*n) (hu : ∀ j, HOn n (u j) s)
    {b : ℕ → ℝ} (hb : ∀ j, hNorm n (u j) s ≤ b j) (ht : Tendsto b atTop (𝓝 r))
    (hf : ∀ x ∈ s, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    HOn n f s ∧ hNorm n f s ≤ r := /-impl-/ by
  obtain ⟨g, hg, bd, e⟩ := cluster hs hn hu hb ht
  have he : EqOn g f s := fun x hx => e x hx _ (hf x hx)
  exact ⟨hg.congr he, (hg.mem.norm_congr (ae_volIn_of_eqOn he)) ▸ bd⟩

lemma tendsto_pointwise_of_lp (hs : HGeom s L) (hn : d < 2*n)
    (hu : ∀ j, HOn n (u j) s) (hb : ∀ j, hNorm n (u j) s ≤ r) (hf : HOn n f s)
    (ht : Tendsto (fun j => lpNorm (u j - f) 2 (volIn s)) atTop (𝓝 0)) :
    ∀ x ∈ s, Tendsto (fun j => u j x) atTop (𝓝 (f x)) := /-impl-/ by
  intro x hx
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ, _, hae⟩ := hNorm_subseq_ae
    (fun j => (hu (φ j)).mem.of_le (Nat.zero_le n)) (hf.mem.of_le (Nat.zero_le n))
    (by simp only [hNorm_order_zero]; exact ht.comp hφ)
  have hx' (j) : u j x ∈ Metric.closedBall 0 (hExtCost E d n L * r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((hu j).eval hs hn hx).trans
      (mul_le_mul_of_nonneg_left (hb j) (hExtCost_nonneg ..))
  obtain ⟨a, _, e, he, cv⟩ := (isCompact_closedBall ..).tendsto_subseq (fun j => hx' (φ (ψ j)))
  obtain ⟨g, hg, _, eq⟩ :=
    cluster hs hn (fun j => hu (φ (ψ (e j)))) (fun j => hb _) tendsto_const_nhds
  have heq : EqOn g f s := by
    apply eqOn_of_volIn hg.continuousOn hf.continuousOn
    · rw [hs.lipDomain.closure_interior]; exact subset_closure
    filter_upwards [hae, ae_volIn] with y hy hy'
    exact eq y hy' _ (hy.comp he.tendsto_atTop)
  rw [← heq hx, eq x hx a cv]
  exact ⟨ψ ∘ e, cv⟩

/-! ## Compactness

Work componentwise in the torus lifts. For compactness with the *same*
limiting bound on the highest order norm, finish by intrinsic Fatou.
`lim_unpack` transfers convergence, also useful for density.
-/

-- begin internal

open Torus HLiftVec

private lemma lim_unpack (hL : 1 ≤ L)
    {p : ℕ → Idx E → D d} {q : Idx E → D d}
    (hp : ∀ j i, (tor d).Has n (p j i)) (hq : ∀ i, (tor d).Has n (q i))
    (he : ∀ j, unpack E L (p j) =ᵐ[volIn s] u j)
    (he' : unpack E L q =ᵐ[volIn s] f)
    (ht : ∀ i, Tendsto (fun j => (tor d).norm n (p j i - q i)) atTop (𝓝 0)) :
    Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ
    (fun i _ => (ht i).const_mul (unpackCost d n * L^d))
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine squeeze_zero (fun j => hNorm_nonneg ..) (fun j => ?_) h
  have ha (i) : (tor d).Has n ((p j - q) i) := (hp j i).sub (hq i)
  refine (via_unpack hL ha ?_).trans (unpack_bound (fun i => (ha i).bd) hL)
  exact ((unpack_sub (fun i => (hp j i).lower (by positivity))
    (fun i => (hq i).lower (by positivity)) hL).filter_mono
      (ae_mono Measure.restrict_le_self)).trans ((he j).sub he')

-- end internal

lemma memH_compact (hs : HGeom s L) (hm : m < n) (hu : ∀ j, MemH n (u j) s)
    (hb : ∀ j, hNorm n (u j) s ≤ r) :
    ∃ f, MemH n f s ∧ hNorm n f s ≤ r ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => hNorm m (u (φ j) - f) s) atTop (𝓝 0) := /-impl-/ by
  let R := liftCost d n L * r
  have pb (j i) : (tor d).Bd n (pack s L (u j) i) R :=
    (pack_bd hs (hu j) i).mono (mul_le_mul_of_nonneg_left (hb j) (liftCost_nonneg ..))
  let K := {q : D d | (tor d).Bd n q R}
  have hk : IsCompact K := by
    have h : IsCompact (id '' K) := (tor d).compact_read_ball ..
    simpa using h
  obtain ⟨q, hq, φ, hφ, cv⟩ := (isCompact_univ_pi (fun _ : Idx E => hk)).tendsto_subseq
    (x := fun j => pack s L (u j)) (fun j i _ => pb j i)
  have qm (i) : (tor d).Has n (q i) := HScale.Bd.has (hq i trivial)
  have ct : Tendsto (fun j => hNorm m (u (φ j) - unpack E L q) s) atTop (𝓝 0) := by
    have hlt : (m : ℝ) < n := by exact_mod_cast hm
    apply lim_unpack hs.one_le (fun j i => (pb (φ j) i).has.lower hlt.le)
      (fun i => (qm i).lower hlt.le) (fun j => unpack_pack hs (hu _)) EventuallyEq.rfl
    exact fun i => (proper_tor d).tendsto_norm_sub hlt (qm i)
      (Eventually.of_forall (fun j => pb _ i)) (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv i))
  have hf := (unpack_mem qm hs.one_le).mono (subset_univ s)
  refine ⟨_, hf, ?_, φ, hφ, ct⟩
  obtain ⟨ψ, _, ce⟩ := hNorm_subseq_ae (fun j => (hu (φ j)).of_le hm.le) (hf.of_le hm.le) ct
  exact (memH_fatou (fun j => hu (φ (ψ j))) (fun j => hb _) tendsto_const_nhds ce).2

lemma hOn_compact (hs : HGeom s L) (hn : d < 2*n) (hm : m < n)
    (hu : ∀ j, HOn n (u j) s) (hb : ∀ j, hNorm n (u j) s ≤ r) :
    ∃ f, HOn n f s ∧ hNorm n f s ≤ r ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => hNorm m (u (φ j) - f) s) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨f, hf, bd, φ, hφ, h⟩ := memH_compact hs hm (fun j => (hu j).mem) hb
  obtain ⟨g, hg, he⟩ := highRep hs hn hf
  exact ⟨g, hg, (hf.norm_congr he) ▸ bd, φ, hφ,
    shift_lim (fun j => (hu (φ j)).mem.of_le hm.le) (hf.of_le hm.le) h he⟩

/-! ## Interpolation

Polynomial loss in geometry with degree linear in the *output* index.
(The exponent coefficient is the same as `hExtExp`.)
-/

def hInterpExp (d : ℕ) : ℕ := /-impl-/ d + liftExp d

-- begin internal

private lemma level_cost (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ≤ n, unpackCost d m ≤ C ∧
      ∀ L, 1 ≤ L → liftCost d m L ≤ C * L ^ (liftExp d * (m+1)) := by
  let f (m) := max (unpackCost d m) (liftCost_bound d m).choose
  obtain ⟨C, h⟩ := ((finite_Iic n).image f).bddAbove
  refine ⟨max C 1, one_pos.trans_le (le_max_right ..), fun m hm => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ((h ⟨m, hm, rfl⟩).trans (le_max_left C 1))
  exact ⟨h₁, fun L hL => ((liftCost_bound d m).choose_spec.2 L hL).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))⟩

open HScale (geom)

private lemma level_geom {a k : ℕ} {θ C : ℝ} (hL : 0 < L) (hc : 0 ≤ C)
    (hk : (k : ℝ) = (1 - θ) * m + θ * n) :
    geom θ (C * L^(a*(m+1))) (C * L^(a*(n+1))) = C * L^(a*(k+1)) := by
  rw [HScale.geom_mul _ hc hc (by positivity) (by positivity), HScale.geom_self _ hc]
  congr 1
  unfold HScale.geom
  simp only [← Real.rpow_natCast_mul hL.le, ← Real.rpow_add hL]
  rw [← Real.rpow_natCast]
  congr 1
  push_cast
  rw [hk]
  ring

-- end internal

def hInterpCost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d n : ℕ) : ℝ := /-impl-/
  Module.finrank ℝ E * (level_cost d n).choose ^ 2

variable (E) in
lemma hInterpCost_nonneg (d n : ℕ) : 0 ≤ hInterpCost E d n := /-impl-/
  mul_nonneg (by positivity) (sq_nonneg _)

lemma MemH.interp (hf : MemH n f s) (hs : HGeom s L)
    {k : ℕ} {θ : ℝ} (hm : m ≤ n) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hk : (k : ℝ) = (1 - θ) * m + θ * n) :
    hNorm k f s ≤ hInterpCost E d n * L ^ (hInterpExp d * (k+1)) *
      (hNorm m f s ^ (1 - θ) * hNorm n f s ^ θ) := /-impl-/ by
  let C := (level_cost d n).choose
  obtain ⟨hC, h⟩ := (level_cost d n).choose_spec
  change 0 < C at hC
  let B (j) := C * L^(liftExp d * (j+1))
  let G := geom θ (hNorm m f s) (hNorm n f s)
  have hL := hs.pos
  have bn (j) : 0 ≤ B j := by unfold B; positivity
  have bd (j) (hj : j ≤ n) i : (tor d).Bd j (pack s L f i) (B j * hNorm j f s) :=
    (pack_bd hs (hf.of_le hj) i).mono
      (mul_le_mul_of_nonneg_right ((h j hj).2 L hs.one_le) (hNorm_nonneg ..))
  have bk (i) : (tor d).Bd k (pack s L f i) (B k * G) := by
    have h' := (bd m hm i).interp (bd n le_rfl i) (θ := θ) ⟨h0, h1⟩
    rw [HScale.mix, ← hk, HScale.geom_mul _ (bn _) (bn _) (hNorm_nonneg ..)
      (hNorm_nonneg ..), level_geom hL hC.le hk] at h'
    exact h'
  apply (via_unpack hs.one_le (fun i => (bk i).has) (unpack_pack hs hf)).trans
  apply (unpack_bound' bk hs.one_le).trans
  have kn : k ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [hk]
    exact convex_Iic (n : ℝ) (Nat.cast_le.mpr hm) self_mem_Iic (sub_nonneg.mpr h1) h0
      (sub_add_cancel ..)
  calc
    _ ≤ Module.finrank ℝ E * (C * L^(d*(k+1)) * (B k * G)) := by
      have hg : 0 ≤ G := HScale.geom_nonneg _ (hNorm_nonneg ..) (hNorm_nonneg ..)
      have bg := mul_nonneg (bn k) hg
      have : L^d ≤ L^(d*(k+1)) := pow_le_pow_right₀ hs.one_le (by rw [mul_add, mul_one]; omega)
      gcongr
      exact (h k kn).1
    _ = Module.finrank ℝ E * C ^ 2 * L^(hInterpExp d * (k+1)) * G := by
      rw [hInterpExp, add_mul, pow_add, sq]
      unfold B
      ac_rfl

/-! ## Approximation by compactly supported smooth functions

First on good domains via torus frequency truncation and `lim_unpack`,
then with support constraints via cutoffs.
-/

lemma MemH.approx (hf : MemH n f s) (hs : HGeom s L) :
    ∃ u : ℕ → X d → E,
      (∀ j, ContDiff ℝ ∞ (u j) ∧ HasCompactSupport (u j) ∧ HOn n (u j) univ) ∧
      Tendsto (fun j => hNorm n (u j - f) s) atTop (𝓝 0) := /-impl-/ by
  have ha := pack_has hs hf
  let p (j : ℕ) (i) := (tor d).cut j (pack s L f i)
  have hp (j i) : Fast (p j i) := ((ha i).reg.fast_cut j).torus
  have hm (j i) := (hp j i).has n
  refine ⟨fun j => unpack E L (p j), fun j => ?_, ?_⟩
  · have h := unpack_fast (hp j) hs.one_le
    exact ⟨h, (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
        (unpack_support hs.one_le),
      unpack_mem (hm j) hs.one_le, h.continuous.continuousOn⟩
  · exact lim_unpack hs.one_le hm ha (fun _ => EventuallyEq.rfl) (unpack_pack hs hf)
      fun i => (ha i).tendsto_cut.comp tendsto_natCast_atTop_atTop

lemma MemH.approx_support (hf : MemH n f univ) (hc : HasCompactSupport f)
    (ho : IsOpen t) (ht : tsupport f ⊆ t) :
    ∃ u : ℕ → X d → E,
      (∀ j, ContDiff ℝ ∞ (u j) ∧ HasCompactSupport (u j) ∧
        tsupport (u j) ⊆ t ∧ HOn n (u j) univ) ∧
      Tendsto (fun j => hNorm n (u j - f) univ) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨χ, hχ, he, _⟩ := exists_wtest_one hc (show tsupport f ⊆ interior t by
    rwa [ho.interior_eq])
  have fix : χ • f = f := by
    funext x
    rw [Pi.smul_apply']
    by_cases h : f x = 0
    · rw [h, smul_zero]
    · rw [(he x (subset_tsupport f h)).self_of_nhds, one_smul]
  obtain ⟨r, hr, hsub⟩ := hχ.compact.isBounded.subset_ball_lt 0 0
  let s := Metric.ball (0 : X d) r
  replace hsub : tsupport χ ⊆ interior s := by rwa [Metric.isOpen_ball.interior_eq]
  obtain ⟨L, hs⟩ := (lipDomain_ball (0 : X d) hr).hGeom Metric.isBounded_ball
  obtain ⟨u, hu, ht⟩ := (hf.mono (subset_univ s)).approx hs
  have hc' : ContDiff ℝ n χ :=
    contDiff_iff_contDiffAt.mpr fun _ => hχ.cAt
  obtain ⟨C, _, hb⟩ := MemH.cutoff_bound E hc' hχ.compact hsub
  refine ⟨fun j => χ • u j, fun j => ?_, ?_⟩
  · obtain ⟨hc, _, hm⟩ := hu j
    have cd := hχ.smooth.smul hc
    exact ⟨cd, hχ.compact.smul_right,
      (tsupport_smul_subset_left χ (u j)).trans (hχ.supp.trans interior_subset),
      (hb (hm.mem.mono (subset_univ _))).1,
      cd.continuous.continuousOn⟩
  · have h := ht.const_mul C
    rw [mul_zero] at h
    refine squeeze_zero (fun j => hNorm_nonneg ..) (fun j => ?_) h
    have hm := ((hu j).2.2.mem.sub hf).mono (subset_univ s)
    simpa only [smul_sub, fix] using (hb hm).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
