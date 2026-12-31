module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import Mathlib.MeasureTheory.Function.L2Space

-- internal

/-!
# Slicing at almost every time

Fubini in the chosen coordinates, then pass to the limit for spatial weak
derivatives using smooth approximation (so no need to count test functions).
Use bounded Lipschitz geometry only on the ambient domain; slices are taken
through its **interior**.

* `MemH.ae_slice`, `MemH.norm_slice`: sliced Sobolev spaces and L² estimate
* `ae_hAt_slice`: a localized version, using a countable covering
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set (X (d+1))} {L : ℝ} {f : X (d+1) → E}

-- begin internal

open scoped Topology ContDiff

private abbrev sl (s : Set (X (d+1))) (t : ℝ) := X.cons t ⁻¹' interior s

private lemma cons_c (t : ℝ) : Continuous (@X.cons d t) :=
  X.continuous_cons.comp (continuous_const.prodMk continuous_id)

private lemma sl_open (t : ℝ) : IsOpen (sl s t) := isOpen_interior.preimage (cons_c t)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrate_sq {f : X d → E} {t} (hf : MemLp f 2 (volIn t)) :
    lpNorm f 2 (volIn t) ^ 2 = ∫ x, ‖(interior t).indicator f x‖ ^ 2 := by
  rw [lpNorm_two_sq hf, volIn, ← integral_indicator isOpen_interior.measurableSet]
  exact congrArg (fun i => ∫ x : X d, i x) (indicator_comp_of_zero
    (f := f) (g := fun y : E => ‖y‖ ^ 2) (by simp))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma sl_lp (hf : MemLp f 2 (volIn s)) :
    (∀ᵐ t, MemLp (f ∘ X.cons t) 2 (volIn (sl s t))) ∧
    Integrable (fun t => lpNorm (f ∘ X.cons t) 2 (volIn (sl s t)) ^ 2) ∧
    ∫ t, lpNorm (f ∘ X.cons t) 2 (volIn (sl s t)) ^ 2 = lpNorm f 2 (volIn s) ^ 2 := by
  let g := (interior s).indicator f
  let G := fun p : ℝ × X d => g (X.cons p.1 p.2)
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr hf
  have hG : MemLp G 2 (volume.prod volume) := hg.comp_measurePreserving (volume_cons d)
  have iG := hG.norm.integrable_sq

  have mem : ∀ᵐ t, MemLp (f ∘ X.cons t) 2 (volIn (sl s t)) := by
    filter_upwards [hG.aestronglyMeasurable.prodMk_left, iG.prod_right_ae] with t ht hit
    rw [volIn, (sl_open t).interior_eq, ← memLp_indicator_iff_restrict (sl_open t).measurableSet]
    exact (memLp_two_iff_integrable_sq_norm ht).mpr hit
  have ae : ∀ᵐ t, lpNorm (f ∘ X.cons t) 2 (volIn (sl s t)) ^ 2 = ∫ x, ‖G (t, x)‖ ^ 2 := by
    filter_upwards [mem] with t ht
    rw [integrate_sq ht, (sl_open t).interior_eq]
    rfl
  refine ⟨mem, iG.integral_prod_left.congr (EventuallyEq.symm ae), (integral_congr_ae ae).trans
    ((integral_cons hg.norm.integrable_sq).symm.trans ?_)⟩
  exact (integrate_sq hf).symm

private lemma mem_sq {b : ℝ → ℝ} (h0 : ∀ t, 0 ≤ b t) (h : Integrable (fun t => b t ^ 2)) :
    MemLp b 2 volume ∧ lpNorm b 2 volume ^ 2 = ∫ t, b t ^ 2 := by
  have m : MemLp b 2 volume := (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.comp_aestronglyMeasurable h.1).congr
      (Eventually.of_forall fun t => Real.sqrt_sq (h0 t)))).mpr h
  exact ⟨m, by simpa using lpNorm_two_sq m⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma sl_subseq {u : ℕ → X (d+1) → E}
    (hu : ∀ j, MemLp (u j) 2 (volIn s))
    (ht : Tendsto (fun j => lpNorm (u j) 2 (volIn s)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ t, Tendsto (fun j => lpNorm (u (φ j) ∘ X.cons t) 2 (volIn (sl s t))) atTop (𝓝 0) := by
  let b j t := lpNorm (u j ∘ X.cons t) 2 (volIn (sl s t))
  have m j := mem_sq (b := b j) (fun _ => lpNorm_nonneg) (sl_lp (hu j)).2.1
  refine lpNorm_subseq_ae (u := b) (f := 0) (fun j => (m j).1) MemLp.zero (ht.congr fun j => ?_)
  rw [sub_zero]
  exact (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp (((m j).2.trans (sl_lp (hu j)).2.2).symm)

private lemma sl_deriv_smooth (hf : MemH 1 f s) (hc : ContDiff ℝ ∞ f) (i : Fin d) :
    ∀ᵐ t, IsWpd (sl s t) i (f ∘ X.cons t) (wpd s i.succ f ∘ X.cons t) := by
  filter_upwards [(sl_lp (hf.wpd' i.succ).lp).1] with t ht
  have df := hc.differentiable (by simp)
  have dc : Differentiable ℝ (@X.cons d t) :=
    X.differentiable_cons.comp ((differentiable_const _).prodMk differentiable_id)
  have eq : pd i (f ∘ X.cons t) = wpd s i.succ f ∘ X.cons t := by
    rw [hf.pd_eq (fun _ _ => (hc.of_le (by simp)).contDiffAt)]
    exact funext fun _ => pd_slice _ (df _)
  rw [← eq] at ht ⊢
  exact isWpd_pd (fun x _ => df.comp dc x) ht

private lemma sl_deriv (hf : MemH 1 f s) (hs : HGeom s L) (i : Fin d) :
    ∀ᵐ t, IsWpd (sl s t) i (f ∘ X.cons t) (wpd s i.succ f ∘ X.cons t) := by
  obtain ⟨u, h, lim⟩ := hf.approx hs
  have m j := (h j).2.2.mem.mono (subset_univ s)

  have fp := (hf.wpd' i.succ).lp
  obtain ⟨φ, hφ, l1⟩ := sl_subseq (fun j => ((m j).sub hf).lp)
    (squeeze_zero (fun _ => lpNorm_nonneg) (fun _ => lpNorm_le_hNorm ..) lim)
  obtain ⟨ψ, hψ, l2⟩ := sl_subseq (fun j => ((m (φ j)).wpd' i.succ).lp.sub fp)
    (squeeze_zero (fun _ => lpNorm_nonneg) (fun j => by
      exact (mae_lp ((m (φ j)).ae_sub hf (w := [i.succ]) le_rfl)).symm.le.trans
        (lpNorm_wpds_le _ _ le_rfl)) (lim.comp hφ.tendsto_atTop))
  filter_upwards [l1, l2, (sl_lp hf.lp).1, (sl_lp fp).1,
    ae_all_iff.mpr (fun j => (sl_lp (m j).lp).1),
    ae_all_iff.mpr (fun j => sl_deriv_smooth (m j) (h j).1 i)] with t l1 l2 mf mp mu der
  exact .limit (fun j => der (φ (ψ j))) (fun j => mu _) mf mp (l1.comp hψ.tendsto_atTop) l2

-- end internal

lemma MemH.ae_slice (hf : MemH n f s) (hs : HGeom s L) :
    ∀ᵐ t, MemH n (fun x => f (X.cons t x)) (X.cons t ⁻¹' interior s) := /-impl-/ by
  induction n generalizing f with
  | zero => simp only [memH_zero_iff]; exact (sl_lp hf.lp).1
  | succ n ih =>
    filter_upwards [(sl_lp hf.lp).1,
      ae_all_iff.mpr (fun i => sl_deriv (hf.of_le (by omega)) hs i),
      ae_all_iff.mpr (fun i => ih (hf.wpd' i))] with t mf der dw
    exact memH_succ mf fun i => ⟨_, der i, dw i.succ⟩

-- begin internal

private lemma slice_sq (hf : MemH n f s) (hs : HGeom s L) :
    Integrable (fun t => hNorm n (f ∘ X.cons t) (sl s t) ^ 2) ∧
    ∫ t, hNorm n (f ∘ X.cons t) (sl s t) ^ 2 ≤ hNorm n f s ^ 2 := by
  induction n generalizing f with
  | zero =>
    simp only [hNorm_order_zero]
    exact ⟨(sl_lp hf.lp).2.1, (sl_lp hf.lp).2.2.le⟩
  | succ n ih =>
    let a t := lpNorm (f ∘ X.cons t) 2 (volIn (sl s t)) ^ 2
    let b (i : Fin d) t := hNorm n (wpd s i.succ f ∘ X.cons t) (sl s t) ^ 2
    have ha : Integrable a := (sl_lp hf.lp).2.1
    have hb i : Integrable (b i) := (ih (hf.wpd' i.succ)).1
    have hsum : Integrable (fun t => ∑ i, b i t) := integrable_finsetSum _ fun i _ => hb i
    have ae : (fun t => hNorm (n+1) (f ∘ X.cons t) (sl s t) ^ 2) =ᵐ[volume]
        (fun t => a t + ∑ i, b i t) := by
      filter_upwards [hf.ae_slice hs,
        ae_all_iff.mpr (fun i => sl_deriv (hf.of_le (by omega)) hs i)] with t mf der
      rw [hNorm_sq_succ]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        congrArg (· ^ 2) ((mf.wpd' i).norm_congr (der i).ae))
    refine ⟨(ha.add hsum).congr ae.symm, ?_⟩
    rw [integral_congr_ae ae, integral_add ha hsum, integral_finsetSum _ (fun i _ => hb i),
      hNorm_sq_succ]
    refine add_le_add (sl_lp hf.lp).2.2.le ?_
    conv_rhs => rw [Fin.sum_univ_succ]
    exact (Finset.sum_le_sum fun i _ => (ih (hf.wpd' i.succ)).2).trans
      (le_add_of_nonneg_left (sq_nonneg _))

-- end internal

lemma MemH.norm_slice (hf : MemH n f s) (hs : HGeom s L) :
    let b t := hNorm n (fun x => f (X.cons t x)) (X.cons t ⁻¹' interior s)
    MemLp b 2 volume ∧ lpNorm b 2 volume ≤ hNorm n f s := /-impl-/ by
  intro b
  obtain ⟨m, e⟩ := mem_sq (b := b) (fun _ => hNorm_nonneg ..) (slice_sq hf hs).1
  exact ⟨m, (sq_le_sq₀ lpNorm_nonneg (hNorm_nonneg ..)).mp (e.le.trans (slice_sq hf hs).2)⟩

lemma ae_hAt_slice (n : ℕ) (f : X (d+1) → E) :
    ∀ᵐ t, ∀ x, HAt n f (X.cons t x) → HAt n (fun y => f (X.cons t y)) x := /-impl-/ by
  let K := {z | HAt n f z}
  have loc (z) (hz : z ∈ K) : ∃ U ∈ 𝓝 z, ∀ᵐ t, ∀ x,
      X.cons t x ∈ U → HAt n (fun y => f (X.cons t y)) x := by
    obtain ⟨s, hs, m⟩ := hz
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨L, hL⟩ := (lipDomain_ball z hr).hGeom Metric.isBounded_ball
    refine ⟨_, Metric.ball_mem_nhds z hr, ?_⟩
    filter_upwards [(m.mono sub).mem.ae_slice hL] with t mt x hx
    rw [Metric.isOpen_ball.interior_eq] at mt
    exact ⟨_, (Metric.isOpen_ball.preimage (cons_c t)).mem_nhds hx, mt,
      m.continuousOn.comp (cons_c t).continuousOn (fun _ hy => sub hy)⟩
  choose! U hU ae using loc
  have lind : IsLindelof K := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨S, c, h, cov⟩ := lind.elim_nhds_subcover U hU
  filter_upwards [(ae_ball_iff c).mpr (fun z hz => ae z (h z hz))] with t ht x hx
  obtain ⟨z, hz, hu⟩ := mem_iUnion₂.mp (cov hx)
  exact ht z hz x hu

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
