module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve.Gated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd

/-!
# Covariance and straightening

First we give a provider for the rail API used in compact evolution and trimming.

Then we reduce the gated evolution problem to the threaded case by a change
of coordinates, preserving time and fixing the bottom. This not only
preserves the exact equations and the data on the bottom but also
the small-defect and outer matching conditions of interest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
section
open _root_.Set _root_.Filter
open scoped Manifold Topology _root_.ContDiff

variable {g : V 4 → Mat 4 4} {K : Set (V 4)}

/-! ## Straightener -/

private lemma selector
    (compact : IsCompact K)
    (good : ∀ p ∈ K, ContinuousAt g p ∧ Sliced (g p)) :
    ∃ v : V 4 → V 3, ContDiff ℝ ∞ v ∧ (∃ C : ℝ, ∀ p, ‖v p‖ ≤ C) ∧
      ∀ p ∈ K, (Cone.ofSlice (g p)).time (tx 1 (v p)) := by
  obtain ⟨R,hR⟩ := compact.isBounded.subset_ball 0
  let e := tx 1 (0 : V 3)
  let T (p : V 4) : Set (V 4) :=
    {w | w 0 = 1 ∧ (p ∈ K → (Cone.ofSlice (g p)).time w) ∧
      (p ∉ Metric.closedBall 0 R → w = e)}
  have convex : ∀ p, Convex ℝ (T p) := by
    rintro p v ⟨v₀,vK,vout⟩ w ⟨w₀,wK,wout⟩ a b ha hb hab
    refine ⟨?_, fun h => (good p h).2.good.convex_time (vK h) (wK h) ha hb hab, fun h => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, v₀, w₀, smul_eq_mul, mul_one]; exact hab
    · rw [vout h, wout h, ← add_smul, hab, one_smul]
  have patch : ∀ p, ∃ w, ∀ᶠ q in 𝓝 p, w ∈ T q := by
    intro p
    by_cases h : p ∈ K
    · obtain ⟨hg,hs⟩ := good p h
      have n := hs.sliceFlow_time
      refine ⟨sliceFlow (g p), ?_⟩
      filter_upwards [(hg.bil continuousAt_const continuousAt_const).eventually (gt_mem_nhds n.1),
        Metric.isOpen_ball.mem_nhds (hR h)] with q hn hq
      exact ⟨hs.sliceFlow_zero, fun _ => ⟨hn,n.2⟩,
        fun he => (he (Metric.ball_subset_closedBall hq)).elim⟩
    · refine ⟨e, ?_⟩
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds h] with q hq
      exact ⟨by simp [e], fun hk => (hq hk).elim, fun _ => rfl⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, V 4)
    (n := ⊤) convex patch
  have cd : ContDiff ℝ ∞ (sp ∘ f) :=
    contDiff_sp.comp (contMDiff_iff_contDiff.mp f.contMDiff)
  refine ⟨_, cd, ?_, ?_⟩
  · obtain ⟨C,hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
      cd.continuous.continuousOn
    refine ⟨max C ‖sp e‖, fun p => ?_⟩
    by_cases h : p ∈ Metric.closedBall 0 R
    · exact le_max_of_le_left (hC _ h)
    · rw [Function.comp_apply, (hf p).2.2 h]
      exact le_max_right _ _
  · intro p h
    rw [Function.comp_apply, ← (hf p).1, tx_sp]
    exact (hf p).2.1 h

/-! ## Threading via the bounded vector field -/

open Metric in
private lemma lives_of_bound {w : ℝ × V 3 → V 3} {C : ℝ}
    (cd : ContDiff ℝ ∞ w) (bound : ∀ z, ‖w z‖ ≤ C)
    (s : ℝ) (x : V 3) (t : ℝ) : (ode univ w).Lives s x t := by
  let a := min s t
  let b := max s t
  let R := C * max (b-s) (s-a)
  obtain ⟨c,lip⟩ := cd.contDiffOn.exists_lipschitzOnWith (by decide)
    ((convex_Icc a b).prod (convex_closedBall x R))
    (isCompact_Icc.prod (isCompact_closedBall ..))
  have lip' : ∀ u ∈ Icc a b, LipschitzOnWith c (fun z => w (u,z)) (closedBall x R) := by
    intro u hu y hy z hz
    simpa [Prod.edist_eq] using
      lip (show (u,y) ∈ _ from ⟨hu,hy⟩) (show (u,z) ∈ _ from ⟨hu,hz⟩)
  have cpos := (norm_nonneg _).trans (bound 0)
  obtain ⟨γ,sol,start,-⟩ := exists_ode_ball (y := x) (subset_univ _)
    cd.continuous.continuousOn lip' cpos (fun z _ => bound z)
    (show s ∈ Icc a b from ⟨min_le_left _ _, le_max_left _ _⟩)
    (by rw [dist_self, sub_zero])
  exact ⟨γ, sol, start⟩

private lemma exists_rail (compact : IsCompact K)
    (good : ∀ p ∈ K, ContinuousAt g p ∧ Sliced (g p)) :
    ∃ r : Rail, ∀ p ∈ K, r.Works g p := by
  obtain ⟨v,cd,⟨C,bound⟩,time⟩ := selector compact good
  let w (q : ℝ × V 3) := v (tx q.1 q.2)
  have cw : ContDiff ℝ ∞ w := cd.comp (contDiff_fst.tx contDiff_snd)
  let P := ode univ w
  have good : P.Good := ode_good_of_contDiff isOpen_univ (cw.of_le (by decide))
  have lives : ∀ s x t, P.Lives s x t := lives_of_bound cw (fun _ => bound _)
  have cf : ContDiff ℝ ∞ P.flowMap :=
    contDiff_iff_contDiffAt.mpr fun _ => good.contDiffAt_flowMap (lives ..)
      (by decide) (by decide) (fun _ _ => cw.contDiffAt)
  have ct : ContDiff ℝ ∞ (fun q : V 4 => q 0) := contDiff_apply ℝ ℝ 0
  let r : Rail := {
    go q := tx (q 0) (P.flow 0 (sp q) (q 0))
    back q := tx (q 0) (P.flow (q 0) (sp q) 0)
    go_back _ := by simp [good.flow_back (lives ..)]
    back_go _ := by simp [good.flow_back (lives ..)]
    go_cd := ct.tx (cf.comp (contDiff_const.prodMk (contDiff_sp.prodMk ct)))
    back_cd := ct.tx (cf.comp (ct.prodMk (contDiff_sp.prodMk contDiff_const)))
    go_time _ := by simp
    go_bottom _ := by simp [P.flow_self]
  }
  refine ⟨r, fun p hp => ?_⟩
  have ef : r.atT p = fun t => tx t (P.flow 0 (r.proj p) t) := by
    ext t : 1
    simp [Rail.atT, r]
  have dv : HasDerivAt (r.atT p) (tx 1 (v (r.atT p (p 0)))) (p 0) := by
    rw [ef]
    exact (hasDerivAt_id _).tx (good.hasDerivAt (lives ..))
  have ev := (r.hasDerivAt_atT ..).unique dv
  rw [Rail.atT_self] at ev
  rw [Rail.Works, ev]
  exact (time p hp).1

/-! ## Past entry

We use pointwise entrance of past timelike germs, then pushup; thus the
top edge needn't be strictly spacelike for this result. At regular points
the outward gradients are causal; at the tip the negative Hessian multiplier
gives entrance to second order.
-/

section
open scoped _root_.Matrix

variable {u : V 4 → ℝ} {q : ℝ → V 4} {t : ℝ}

private lemma enter_regular
    (hs : Sliced (g (q t)))
    (hu : DifferentiableAt ℝ u (q t)) (hu0 : u (q t) = 0)
    (hg : 0 < Coord.gradUp g u (q t) 0)
    (hn : bil (g (q t)) (Coord.gradUp g u (q t)) (Coord.gradUp g u (q t)) ≤ 0)
    (hq : DifferentiableAt ℝ q t)
    (ht : (Cone.ofSlice (g (q t))).time (deriv q t)) :
    ∀ᶠ s in 𝓝[<] t, 0 ≤ u (q s) := by
  have nge : Coord.gradUp g u (q t) ≠ 0 :=
    fun h => ne_of_gt hg (congrArg (· 0) h)
  have n := hs.good.bil_time_causal ht (hs.causal_iff.mpr ⟨hn,hg.le⟩) nge
  have dn : fderiv ℝ u (q t) (deriv q t) < 0 := by
    rw [Cone.ofSlice_g, Coord.gradUp, hs.bil_raise_right, dotProduct_comm] at n
    rw [fderiv_apply_eq_sum_pd]
    exact n
  have sl := (hu.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).tendsto_slope
  filter_upwards [(sl.mono_left (nhdsLT_le_nhdsNE t)).eventually (gt_mem_nhds dn),
    self_mem_nhdsWithin] with s ns st
  rw [slope_def_field] at ns
  rw [div_lt_iff_of_neg (sub_neg.mpr st), zero_mul,
    Function.comp_apply, Function.comp_apply, hu0, sub_zero] at ns
  exact ns.le

private lemma enter_tip
    (hs : Sliced (g (q t)))
    (hg : ContinuousAt g (q t))
    (hu : ContDiffAt ℝ 2 u (q t)) (hu0 : u (q t) = 0)
    (hcrit : fderiv ℝ u (q t) = 0)
    (hess : ∃ b < (0 : ℝ), Coord.hessian g u (q t) = b • g (q t))
    (hq : ContDiffAt ℝ 1 q t)
    (ht : (Cone.ofSlice (g (q t))).time (deriv q t)) :
    ∀ᶠ s in 𝓝[<] t, 0 ≤ u (q s) ∧ 0 ≤ Coord.gradUp g u (q s) 0 := by
  obtain ⟨b,hb,he⟩ := hess
  have core (v : ℝ → V 4) (hv : ContinuousAt v t)
      (hvt : (Cone.ofSlice (g (q t))).time (v t)) :
      ∀ᶠ s in 𝓝[<] t, fderiv ℝ u (q s) (v s) < 0 := by
    have pos : 0 < fderiv ℝ (fderiv ℝ u) (q t) (deriv q t) (v t) := by
      have e := Coord.bil_hessian (g := g) hu (deriv q t) (v t)
      rw [he, hcrit, zero_apply, sub_zero, smul_bil] at e
      rw [← e]
      exact mul_pos_of_neg_of_neg hb (hs.good.bil_time ht hvt)
    have hd := ((hu.fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t (hq.differentiableAt (by decide)).hasDerivAt
    have ev : Continuous (fun x : (V 4 →L[ℝ] ℝ) × V 4 => x.1 x.2) :=
      continuous_fst.clm_apply continuous_snd
    have lim : Tendsto (fun s => slope (fderiv ℝ u ∘ q) t s (v s)) (𝓝[<] t)
        (𝓝 (fderiv ℝ (fderiv ℝ u) (q t) (deriv q t) (v t))) :=
      (ev.tendsto _).comp ((hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).prodMk_nhds
        (hv.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [lim.eventually (lt_mem_nhds pos), self_mem_nhdsWithin] with s p st
    rw [slope_def_module, Function.comp_apply, Function.comp_apply, hcrit, sub_zero,
      smul_apply, smul_eq_mul] at p
    exact neg_of_mul_pos_right p (inv_nonpos.mpr (sub_nonpos.mpr (le_of_lt st)))
  apply Eventually.and
  · have hv : ContinuousAt (deriv q) t :=
      (hq.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply continuousAt_const
    have pair : ∀ᶠ s in 𝓝[<] t, DifferentiableAt ℝ (u ∘ q) s ∧ deriv (u ∘ q) s < 0 := by
      filter_upwards [core _ hv ht, nhdsWithin_le_nhds (hq.eventually (by decide)),
        nhdsWithin_le_nhds (hq.continuousAt.eventually (hu.eventually (by decide)))]
        with s n qd ud
      have hd := (ud.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
        (qd.differentiableAt (by decide)).hasDerivAt
      exact ⟨hd.differentiableAt, hd.deriv.symm ▸ n⟩
    obtain ⟨a,hat,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp pair
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    have d : DifferentiableOn ℝ (u ∘ q) (Ioo s t) :=
      fun r hr => (h ⟨hs.1.trans hr.1,hr.2⟩).1.differentiableWithinAt
    have cont : ContinuousOn (u ∘ q) (Icc s t) := by
      intro r hr
      apply ContinuousAt.continuousWithinAt
      rcases hr.2.eq_or_lt with rfl | l
      · exact hu.continuousAt.comp hq.continuousAt
      · exact (h ⟨hs.1.trans_le hr.1,l⟩).1.continuousAt
    obtain ⟨r,hr,ee⟩ := exists_deriv_eq_slope _ hs.2 cont d
    have n := (h ⟨hs.1.trans hr.1,hr.2⟩).2
    rw [ee, div_lt_iff₀ (sub_pos.mpr hs.2), zero_mul, sub_neg,
      Function.comp_apply, hu0] at n
    exact n.le
  · have hv : ContinuousAt (fun s => -(g (q s))⁻¹ 0) t :=
      ((continuous_apply 0).continuousAt.comp
        ((hg.comp hq.continuousAt).matrix_inv hs.det_ne)).neg
    have vt : (Cone.ofSlice (g (q t))).time (-(g (q t))⁻¹ 0) := by
      have e : (g (q t))⁻¹ 0 = (g (q t))⁻¹.col 0 :=
        funext fun i => hs.isSymm.inv.apply i 0
      rw [e]
      exact hs.inv_col_time
    filter_upwards [core _ hv vt] with s h
    rw [map_neg, neg_lt_zero, fderiv_apply_eq_sum_pd] at h
    exact h.le

end

/-! ## Downward closure -/

private lemma interc
    {q : ℝ → V 4} {a b : ℝ}
    (closed : IsClosed K)
    (cont : ContinuousOn q (Icc a b))
    (last : q b ∈ K)
    (enter : ∀ t ∈ Ioc a b, q t ∈ K → ∀ᶠ s in 𝓝[<] t, q s ∈ K) :
    Icc a b ⊆ q ⁻¹' K := by
  have c := cont.preimage_isClosed_of_isClosed isClosed_Icc closed
  rw [inter_comm] at c
  apply c.Icc_subset_of_forall_exists_lt last
  rintro t ⟨ht,h⟩ y hy
  exact ((enter t h ht).and (Ico_mem_nhdsLT hy)).exists

private lemma chron_mem {G : Lor (flat 4)} {U : Set (V 4)}
    (closed : IsClosed K)
    (enter : ∀ q : ℝ → V 4, ∀ t : ℝ, q t ∈ U → q t ∈ K →
      CdAt line (flat 4) 1 q t →
      (∃ c : ℝ, 0 < c ∧ G.time (q t) (c • vel (flat 4) q t)) →
      ∀ᶠ s in 𝓝[<] t, q s ∈ K)
    {x y : V 4} (h : G.Chron U x y) (hy : y ∈ K) :
    x ∈ K := by
  obtain ⟨q,hq,maps,rfl,rfl⟩ := h
  refine interc closed hq.continuousOn hy ?_ (left_mem_Icc.mpr zero_le_one)
  intro t ht tx
  obtain ⟨p,e,cd,time⟩ := hq.left t (Ioc_subset_Icc_self ht)
  have tu := maps (Ioc_subset_Icc_self ht)
  have et : q t = p t := e.eq_of_nhdsWithin ⟨Ioc_subset_Icc_self ht, le_refl t⟩
  rw [et] at tu tx
  have less : 𝓝[<] t ≤ 𝓝[Icc 0 1 ∩ Iic t] t :=
    nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht.1)
      (fun _ hs => ⟨⟨hs.1,hs.2.le.trans ht.2⟩,hs.2.le⟩))
  filter_upwards [e.filter_mono less, enter p t tu tx cd time] with s es hs
  rwa [es]

private lemma vertical [Lor.PathTheory] {r : Rail}
    (closed : IsClosed K)
    (continuous : ∀ p ∈ K, ContinuousAt g p)
    (sliced : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Sliced (g q))
    (down : ∀ p ∈ K, 0 < p 0 → ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice g).Causal U q p → q ∈ K)
    (works : ∀ p ∈ K, r.Works g p)
    {p : V 4} (hp : p ∈ K) {t : ℝ} (ht : t ∈ Icc 0 (p 0)) :
    r.atT p t ∈ K := by
  have c : Continuous (r.atT p) :=
    continuous_iff_continuousAt.mpr fun t => (r.hasDerivAt_atT p t).continuousAt
  refine interc closed c.continuousOn ((r.atT_self p).symm ▸ hp) ?_ ht
  intro b hb h
  obtain ⟨U,hU,d⟩ := down _ h (by simpa using hb.1)
  obtain ⟨l,u,lb,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((c.tendsto b).eventually
    ((eventually_mem_set.mpr hU).and ((sliced _ h).and
      ((works _ h).eventually (continuous _ h)))))
  filter_upwards [Ioc_mem_nhdsLT lb.1] with a ha
  have i : Icc a b ⊆ Ioo l u := Icc_subset_Ioo ha.1 lb.2
  apply d
  refine .of_deriv ha.2 (fun _ _ => (r.hasDerivAt_atT ..).differentiableAt)
    (fun _ hs => (sub (i hs)).1) ?_
  intro s hs
  rw [(r.hasDerivAt_atT ..).deriv]
  obtain ⟨hs',ht⟩ := (sub (i hs)).2
  exact hs'.causal_iff.mpr ⟨ht.le, by simp⟩

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {k : ℕ∞ω} {m : Model}

private lemma enter (hm : m.Valid k)
    (q : ℝ → V 4) (t : ℝ) (pos : 0 < q t 0) (mem : q t ∈ m.K)
    (cd : CdAt line (flat 4) 1 q t)
    (dir : ∃ c : ℝ, 0 < c ∧ (Lor.ofSlice m.f.g).time (q t) (c • vel (flat 4) q t)) :
    ∀ᶠ s in 𝓝[<] t, q s ∈ m.K := by
  have e := (hm.exact_ mem).self_of_nhds
  have hs := e.sliced
  have co : ContDiffAt ℝ 2 m.f.Ω (q t) :=
    (CEFE.cd_rawIΩ e.cd_raw).of_le (le_trans (by decide) hm.low)
  have cg : ContinuousAt m.f.g (q t) := (CEFE.cd_rawmetric e.cd_raw).continuousAt
  have ht : (Cone.ofSlice (m.f.g (q t))).time (deriv q t) := by
    obtain ⟨c,hc,h⟩ := dir
    have g := hs.good.time_smul (inv_pos.mpr hc) h
    rw [inv_smul_smul₀ hc.ne', vel_eq_deriv] at g
    exact g
  have cq : ContDiffAt ℝ 1 q t := (cdAt_iff_contDiffAt line (flat 4)).mp cd
  have dq := cq.differentiableAt (by decide)
  have lim : Tendsto q (𝓝[<] t) (𝓝 (q t)) :=
    dq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases tip : m.Tip (q t)
  · have ht' := hm.cone tip.1
    have Ω := ht'.Ω_zero
    have crit := ht'.crit
    have hess := ht'.hess
    have iff := ht'.cone_iff
    rw [← tip.2] at Ω crit hess iff
    filter_upwards [lim.eventually iff,
      enter_tip hs cg co Ω crit hess cq ht] with s h h'
    exact h.mpr h'
  · have iff := hm.local_iff mem tip
    obtain ⟨_,o,w⟩ := iff.self_of_nhds.mp mem
    have scale : ∀ᶠ s in 𝓝[<] t, 0 ≤ m.f.Ω (q s) := by
      rcases o.eq_or_lt with zero | pos
      · obtain ⟨g,n⟩ := hm.scri mem tip zero.symm
        exact enter_regular hs (co.differentiableAt (by decide)) zero.symm g n.le dq ht
      · exact lim.eventually (co.continuousAt.eventually (le_mem_nhds pos))
    have top : ∀ᶠ s in 𝓝[<] t, 0 ≤ m.w (q s) := by
      rcases w.eq_or_lt with zero | pos
      · obtain ⟨g,n⟩ := hm.top mem zero.symm
        have h := (hm.cd_w mem zero.symm).self_of_nhds
        exact enter_regular hs (h.differentiableAt (ne_of_gt (lt_of_lt_of_le (by decide) hm.low)))
          zero.symm g n dq ht
      · obtain ⟨d,hd,h⟩ := hm.gap mem pos
        exact (lim.eventually h).mono fun _ p => (hd.trans p).le
    filter_upwards [lim.eventually iff,
      ((continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp lim).eventually
        (le_mem_nhds pos), scale, top] with s h hp ho hw
    exact h.mpr ⟨hp,ho,hw⟩

private lemma model_down [Lor.PathTheory] [Lor.PushAPI] (hm : m.Valid k)
    (p : V 4) (hp : p ∈ m.K) (pos : 0 < p 0) :
    ∃ U ∈ 𝓝 p, ∀ q, (Lor.ofSlice m.f.g).Causal U q p → q ∈ m.K := by
  obtain ⟨U,sub,open_U,pu⟩ := mem_nhds_iff.mp
    ((hm.exact_ hp).and ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds pos)))
  have reg : (Lor.ofSlice m.f.g).Regular 1 U := by
    have hs : ∀ x ∈ U, Sliced (m.f.g x) := fun x hx => (sub hx).1.sliced
    have cd : ContDiffOn ℝ 1 m.f.g U :=
      fun x hx => ((CEFE.cd_rawmetric (sub hx).1.cd_raw).of_le
        (le_trans (by decide) hm.low)).contDiffWithinAt
    refine Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ?_, open_U, cd⟩
    exact ⟨fun x hx => (hs x hx).good, cd.continuousOn.cone_ofSlice hs⟩
  refine ⟨U, open_U.mem_nhds pu, fun q path => ?_⟩
  have freq := (reg.toGoodOn.frequent_chron (open_U.mem_nhds path.left_mem)).2
  by_contra nq
  obtain ⟨y,h,ny⟩ := (freq.and_eventually
    (eventually_mem_set.mpr (hm.compact.isClosed.isOpen_compl.mem_nhds nq))).exists
  exact ny (chron_mem hm.compact.isClosed
    (fun q t u => enter hm q t (sub u).2)
    (reg.pushUp.left h path) hp)

public theorem railAPI [Lor.PathTheory] [Lor.PushAPI] : RailAPI where
  exists_rail := exists_rail
  vertical := vertical
  model_down := model_down

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Evolve.railAPI

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Sweep CEFE
open scoped _root_.Matrix

/-! ## Rail covariance of fields -/

variable (r : Rail)

private def flip : Rail where
  go := r.back
  back := r.go
  go_back := r.back_go
  back_go := r.go_back
  go_cd := r.back_cd
  back_cd := r.go_cd
  go_time := r.back_time
  go_bottom := r.back_bottom

section
variable (u : Fields)

private lemma cancel :
    pullRaw (pullRaw u r.go) r.back = u := by
  funext p
  rw [← pullRaw_comp u (r.go_diff _) (r.back_diff _),
    show r.go ∘ r.back = id from funext r.go_back, pullRaw_id]

private lemma cancel' :
    pullRaw (pullRaw u r.back) r.go = u := cancel (flip r) u

private lemma cap_g (p : V 4) :
    (cap (pullRaw u r.go)).g p = pull ((cap u).g (r.go p)) (jacmat r.go p) :=
  pullRaw_metric ..

private lemma cone (p : V 4) :
    (lor (pullRaw u r.go)).cone p = ((lor u).cone (r.go p)).pull (jacmat r.go p) := by
  apply Cone.ext (cap_g ..)
  funext v
  change (bil ((cap (pullRaw u r.go)).g p) v v < 0 ∧ 0 < v 0) =
    (bil ((cap u).g (r.go p)) (jacmat r.go p *ᵥ v) (jacmat r.go p *ᵥ v) < 0 ∧
      0 < (jacmat r.go p *ᵥ v) 0)
  rw [cap_g, bil_pull, Rail.jac_go_time]

variable {u} {p : V 4}

private lemma temporal (h : TimeFrame (u (r.go p)).cof) :
    TimeFrame (pullRaw u r.go p).cof := by
  have e : (jacmat r.go p)ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [Matrix.mulVec_single_one]
    funext i
    simpa [Pi.single_apply, eq_comm] using r.jac_go_time p (Pi.single i 1)
  rw [pullRaw_cof, timeFrame_iff_temporal, Cone.pull_mul,
    ← e, Cone.pull_temporal _ (r.det_go p)]
  · exact h.temporal
  · rw [Matrix.det_mul]; exact mul_ne_zero h.det (r.det_go p)

private lemma thread (h : TimeFrame (u (r.go p)).cof)
    (hv : r.Works (cap u).g (r.go p)) :
    Thread (pullRaw u r.go p).cof 0 := by
  rw [(temporal r h).thread_iff]
  change bil ((cap _).g p) _ _ < 0
  rw [cap_g, bil_pull, tx_single_zero]
  simpa only [Rail.Works, Rail.vel_eq, Rail.back_go] using hv

end

/-! ### The bottom datum is unchanged -/

section
variable {P : Mat 4 4} (h : ∀ i : Fin 3, ∀ j : Fin 4, P j i.succ = (Pi.single i.succ 1 : V 4) j)
    {E : Type} [AddCommGroup E] [Module ℝ E]
include h

private lemma bottom1 (a : Frm E) : tail (pull₁ P a) = tail a := by
  funext i
  simp [tail, pull₁, push, h, sum4_eq, Pi.single_apply]

private lemma bottom2 (r : Two E) : (pull₂ P r).2 = r.2 := by
  have e (i j : Fin 3) : (pull₂ P r).get i.succ j.succ = r.get i.succ j.succ := by
    simp [pull₂_get, h, sum4_eq, Pi.single_apply]
  funext i
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

private lemma bottom_raw (a : Raw) : (pullRawAt P a).spatial = a.spatial :=
  Prod.ext rfl (Prod.ext (bottom1 h _) (bottom2 h _))

end

private lemma cut (u : Fields) : cutSp (pullRaw u r.go) 0 = cutSp u 0 := by
  funext x
  rw [cutSp, pullRaw, Rail.go_bottom]
  apply bottom_raw
  intro i j
  rw [jacmat_apply, ← pd_tx_right (r.go_diff _),
    funext r.go_bottom, pd_tx_right']

/-! ### Drainage -/

section
variable [Lor.PathCalc] {u : Fields} {p q : V 4} {U K : Set (V 4)}

private lemma causal (h : (lor (pullRaw u r.go)).Causal (r.go ⁻¹' U) p q) :
    (lor u).Causal U (r.go p) (r.go q) := by
  refine h.map (fun _ hu => hu) ?_ ?_
  · exact fun _ _ => cdAt_flat_iff.mpr (r.go_cd.contDiffAt.of_le (by decide))
  · intro x _ v hv
    rw [Lor.causal, cone, Cone.pull_causal _ (r.det_go x), jacmat_eq_jac] at hv
    exact hv

private lemma drained (h : Drained .space (lor u) K) :
    Drained .space (lor (pullRaw u r.go)) (r.go ⁻¹' K) where
  compact := by
    have e : r.go ⁻¹' K = r.back '' K := by
      ext p
      exact ⟨fun hp => ⟨_, hp, r.back_go p⟩,
        by rintro ⟨p,hp,rfl⟩; simpa using hp⟩
    rw [e]; exact h.compact.image r.back_cd.continuous
  sub := subset_univ _
  pos p hp ht := by
    obtain ⟨U,hU,d⟩ := h.pos _ hp (by simpa)
    refine ⟨_, ?_, fun q h => d _ (causal r h)⟩
    exact (r.go_cd.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_univ ..)) hU
  neg p hp ht := by
    obtain ⟨U,hU,d⟩ := h.neg _ hp (by simpa)
    refine ⟨_, ?_, fun q h => d _ (causal r h.of_reverse).reverse⟩
    exact (r.go_cd.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_univ ..)) hU

end

/-! ### Regularity, exactness and error -/

variable {k : ℕ∞} {u v : Fields} {p : V 4}

private lemma smooth_jac : ContDiff ℝ ∞ (jacmat r.go) :=
  contDiff_iff_contDiffAt.mpr fun _ => r.go_cd.contDiffAt.jacmat (by decide)

private lemma tracks {v : Hy Fields} (h : JetTracks k v u (r.go p)) :
    JetTracks k (pullRaw v r.go) (pullRaw u r.go) p := by
  intro x hx
  have hg := JetClose.smooth (k := k) r.go_cd hx
  have hu := hg.andThen (h _ hg.near)
  have hh : ContDiff ℝ ∞ (fun z : Mat 4 4 × Raw => pullRawAt z.1 z.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_pullRawAt contDiffAt_fst contDiffAt_snd
  exact ((JetClose.smooth (smooth_jac r) hx).prodMk hu).map hh

section
variable [TransformAPI]

private lemma exact_near {κ : ℝ} (h : ExactNear u κ (r.go p))
    (cd : ContDiffAt ℝ 1 u (r.go p)) :
    ExactNear (pullRaw u r.go) κ p :=
  (r.go_cd.continuous.continuousAt.eventually (h.and (cd.eventually (by decide)))).mono
    fun q h => h.1.coordinate_vac (h.2.differentiableAt_one)
      (r.go_cd.contDiffAt.of_le (by decide)) (r.det_go q)

private lemma match_return (h : Match u (pullRaw v r.go) (r.back p))
    (cd : ContDiffAt ℝ 1 v p) :
    Match (pullRaw u r.back) v p := by
  have gp := r.go_back p
  constructor
  · rw [← cancel r v, show r.back = (flip r).go from rfl, cap_g, cap_g]
    exact congrArg (pull · _) h.g
  · exact h.Ω.trans (congrArg (cap v).Ω gp)
  · intro hv
    rw [← cancel r v]
    apply congrArg (pullRawAt _)
    apply h.full
    exact Exact.coordinate_vac (by rwa [gp]) (by rw [gp]; exact cd.differentiableAt_one)
      (r.go_cd.contDiffAt.of_le (by decide)) (r.det_go _)

/-- Off-shell covariance preserves the required error. -/
private lemma flaw_cov {u : Hy Fields} {x : Hy (V 4)} {β : Hy ℝ}
    (hx : Near (𝓝 p) x) (hb : Rate β)
    (h : flaw u (r.go x) ≲ β) (cd : Ev (ContDiffAt ℝ 1 u (r.go x))) :
    flaw (pullRaw u r.go) x ≲ β := by
  let err : Hy Res := unsplitAt u (r.go x) 0
  have he : ‖err‖ ≲ β :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))) h
  apply Bound.add
  · have ne : Near (𝓝 0) err := by
      apply (Near.const 0).trans_dist
      simp only [dist_zero_left]
      exact near_zero_iff.mpr (he.trans_strict hb.tiny)
    let f (z : V 4 × Res) := pullRes (jacmat r.go z.1) z.2
    have jt : JetTracks ⊤ f f (p,0) :=
      .fixed (.of_forall fun _ =>
        cd_pullRes ((smooth_jac r).comp contDiff_fst).contDiffAt contDiffAt_snd)
    have e := jt.lip le_top (hx.prodMk ne) (hx.prodMk (.const 0))
    refine .trans (e.congr ?_ ?_) he
    · filter_upwards [cd] with _ hc
      have eq := unsplit_pullRaw hc.differentiableAt_one
        (r.go_cd.contDiffAt.of_le (by decide)) 0
      rw [pull₃_zero_current] at eq
      simp only [f, (linear_pullRes _).map_zero, dist_zero_right, eq, err]
    · exact .of_forall (by simp [Prod.dist_eq])
  · exact .trans (.of_le (.of_forall (abs_nonneg _))
      (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))) h

end

private lemma retains_return [Lor.PathCalc] [TransformAPI] {κ β : ℝ} {O R : Set (V 4)}
    (h : Retains u κ β O)
    (cd : ∀ p ∈ R, ContDiffAt ℝ 1 u p) :
    Retains (pullRaw u r.back) κ β (r.back ⁻¹' (O ∩ R)) := by
  intro L sub hd high p hp
  apply exact_near (flip r) _ (cd _ (sub hp).2)
  have sub' : r.go ⁻¹' L ⊆ O := by
    intro q hq
    simpa using (sub hq).1
  refine h _ sub' ?_ ?_ _ ?_
  · simpa only [cancel'] using drained r hd
  · intro q hq
    have h : 4*β ≤ (cap u).Ω (r.back (r.go q)) := high _ hq
    rwa [Rail.back_go] at h
  · exact show r.go (r.back p) ∈ L from by simpa

/-! ## Change of variables for the gated evolution problem -/

private def shift (s : Setup) : Setup :=
  { s with
    K := r.go ⁻¹' s.K
    ref := pullRaw s.ref r.go
    outer := pullRaw s.outer r.go }

variable {s : Setup}

private lemma shift_feet : (shift r s).feet = s.feet := by
  ext x
  change r.go (tx 0 x) ∈ s.K ↔ _
  rw [Rail.go_bottom]
  rfl

private lemma go_rim (hp : p ∈ s.rim) : r.go p ∈ s.rim := by
  obtain ⟨x,hx,rfl⟩ := hp
  exact ⟨x,hx,(r.go_bottom x).symm⟩

private lemma shift_outer [TransformAPI] (h : s.Outer (r.go p)) :
    (shift r s).Outer p where
  tracks := tracks r h.tracks
  high x hx := by
    have nh := hx.map_nhds r.go_cd.continuous.continuousAt
    exact filter_all _ => fun hi =>
      exact_near r ((¡(h.high _ nh)) hi)
        ¡((h.tracks.of_le (le_top : 1 ≤ (⊤ : ℕ∞))).cd _ nh)
  dense x hx := by
    have nh := hx.map_nhds r.go_cd.continuous.continuousAt
    obtain ⟨y,hy,e⟩ := h.dense _ nh
    have ny := dist_negligible_near nh hy
    refine ⟨r.back y, ?_, ?_⟩
    · have jt : JetTracks ⊤ r.back r.back (r.go p) :=
        .fixed (.of_forall fun _ => r.back_cd.contDiffAt)
      have lip := jt.lip le_top nh ny
      simp only [Rail.back_go] at lip
      exact hy.of_limited lip
    · filter_upwards [e, (h.tracks.of_le (le_top : 1 ≤ (⊤ : ℕ∞))).cd _ ny] with _ ey cy
      have transfer (κ : ℝ) (ey : ExactNear s.outer κ y) :
          ExactNear (shift r s).outer κ (r.back y) := by
        apply exact_near r <;> rwa [Rail.go_back]
      exact ey.imp (transfer _) (transfer _)

private lemma one_k (h : s.Valid) : 1 ≤ s.k := (by decide : (1:ℕ∞) ≤ 4).trans h.low

private lemma shift_valid [Lor.PathCalc] [TransformAPI] (h : s.Valid) :
    (shift r s).Valid where
  low := h.low
  rate := h.rate
  tiny := h.tiny
  drained := drained r h.drained
  reference := by
    have td : Tendsto r.go (𝓝ˢ (shift r s).K) (𝓝ˢ s.K) :=
      r.go_cd.continuous.tendsto_nhdsSet (fun _ hx => hx)
    filter_upwards [td.eventually h.reference] with p ⟨cd,time,ex⟩
    refine ⟨cd_pullRaw cd (r.go_cd.contDiffAt.of_le ?_), temporal r time,
      ex.coordinate_vac (cd.differentiableAt ?_)
        (r.go_cd.contDiffAt.of_le (by decide)) (r.det_go p)⟩
    · exact coe_le_smooth (k := cost s.k + 1)
    · exact ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 1)
        (WithTop.coe_le_coe.mpr ((one_k h).trans (le_cost _))))
  compact_patch := h.compact_patch
  sub := by rw [shift_feet]; exact h.sub
  outer := ((r.go_cd.continuous.tendsto_nhdsSet (fun _ => go_rim r)).eventually h.outer).mono
    fun _ => shift_outer r
  seed := by
    rw [shift_feet, show (shift r s).ref = pullRaw s.ref r.go from rfl, cut]
    exact h.seed
  patch_match x hx y hy := by
    change Ev (cutSp (pullRaw s.outer r.go) 0 y = _)
    simp only [cut]
    exact h.patch_match _ hx _ hy
  exact_sp := by rw [shift_feet]; exact h.exact_sp

private lemma solution_return [Lor.PathCalc] [TransformAPI] {u : Hy Fields}
    (h : s.Valid) (sol : (shift r s).Solution u) :
    s.Solution (pullRaw u r.back) := by
  have map : MapsTo r.back s.K (shift r s).K := by
    intro p hp
    change r.go (r.back p) ∈ s.K
    simpa
  have td := r.back_cd.continuous.tendsto_nhdsSet map
  have cd (p) (hp : p ∈ (shift r s).K) :
      Throughout p (fun x => ContDiffAt ℝ 1 u x) :=
    ((sol.tracks.self_of_nhdsSet _ hp).of_le (one_k (s := s) h)).cd
  constructor
  · filter_upwards [td.eventually sol.tracks] with p hp
    rw [← cancel r s.ref]
    exact tracks (flip r) hp
  · intro p hp x hx
    have nh := hx.map_nhds r.back_cd.continuous.continuousAt
    exact flaw_cov (flip r) hx h.rate (sol.flaw _ (map hp) _ nh) (cd _ (map hp) _ nh)
  · intro z hz x hx
    have ez := sol.seed z (by rwa [shift_feet]) x hx
    simp only [show r.back = (flip r).go from rfl, cut]
    exact ez
  · intro p hp x hx
    have nh := hx.map_nhds r.back_cd.continuous.continuousAt
    have m := sol.outer _ (go_rim (flip r) hp) _ nh
    exact filter_all _ => match_return r ¡m
      ¡(((h.outer.self_of_nhdsSet p hp).tracks.of_le (le_top : 1 ≤ (⊤ : ℕ∞))).cd x hx)
  · obtain ⟨O,ho,e⟩ := sol.retains
    obtain ⟨R,hr,c⟩ := compact_room (shift_valid r h).compact _ cd
    exact ⟨_, td (inter_mem ho hr), filter_all _ => retains_return r ¡e ¡c⟩

/-- Reduction to the threaded case. -/
public theorem gatedAPI [Lor.PathCalc] [TransformAPI] [RailAPI] [ThreadedAPI] :
    GatedAPI where
  solve {s} h := by
    have ref := h.reference.self_of_nhdsSet
    obtain ⟨r,hr⟩ := RailAPI.exists_rail (g := (cap s.ref).g) h.compact fun p hp =>
      ⟨(cd_rawmetric (ref p hp).1).continuousAt, (ref p hp).2.1.sliced⟩
    have vert : (shift r s).Threaded :=
      fun _ hp => thread r (ref _ hp).2.1 (hr _ hp)
    obtain ⟨u,sol⟩ := ThreadedAPI.solve (shift_valid r h) vert
    exact ⟨_, solution_return r h sol⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Evolve.gatedAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve
