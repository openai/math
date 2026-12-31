module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalExit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An infinite-length test

Use paths with a uniform lower speed (no arc-length integration needed).
They cannot have endpoints, nor stay where a steep function stays bounded.
At a conformal outflow point construct such a transverse path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix

open Cone.Extensions SmoothBranching.Extensions

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {p : ℝ → M}

@[expose] def Forever (g : Lor M) (p : ℝ → M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, CdAt line M 1 p t ∧
    g.causal (p t) (vel M p t) ∧
    c ≤ Real.sqrt (-bil (g.mat (p t)) (vel M p t) (vel M p t))

namespace Forever

lemma map {W : Set N} {k : ℕ∞ω} {f : M → N}
    (hp : g.Forever p) (hf : g.LocalIso h k U W f) (m : ∀ᶠ t in atTop, p t ∈ U) :
    h.Forever (f ∘ p) := by
  obtain ⟨c, hc, hp⟩ := hp
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp, m] with t ht hu
  have cd := hf.cdAt_one hu
  refine ⟨cd.comp (M := line) t ht.1, ?_⟩
  rw [((cd.hasJacAt le_rfl).comp_hasVelAt t (ht.1.hasVelAt le_rfl)).vel,
    Function.comp_apply, hf.causal_iff hu, hf.bil hu]
  exact ht.2

private lemma no_bound (f : ℝ → ℝ) (B : ℝ) {c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ t in atTop, f t ≤ B ∧ ∃ d, HasDerivAt f d t ∧ c ≤ d) :
    False := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp he
  have hd : DifferentiableOn ℝ f (Ici x) := fun y hy =>
    let ⟨_, h, _⟩ := (hx y hy).2
    h.differentiableAt.differentiableWithinAt
  have lim : Tendsto (fun y => c * (y - x)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hc
  obtain ⟨y, hy, hfy⟩ := ((eventually_ge_atTop x).and
    (lim.eventually (eventually_gt_atTop (B - f x)))).exists
  refine hfy.not_ge (le_trans ?_ (sub_le_sub_right (hx y hy).1 _))
  refine (convex_Ici x).mul_sub_le_image_sub_of_le_deriv hd.continuousOn
    (hd.mono interior_subset) ?_ x self_mem_Ici y hy hy
  intro z hz
  obtain ⟨_, hd, hl⟩ := (hx z (interior_subset hz)).2
  exact hl.trans hd.deriv.ge

lemma not_bounded (hp : g.Forever p) (f : M → ℝ) (B : ℝ)
    (he : ∀ᶠ t in atTop, f (p t) ≤ B ∧ CdAt M line 1 f (p t) ∧
      ∀ v, g.causal (p t) v → Real.sqrt (-bil (g.mat (p t)) v v) ≤
        (jac M line f (p t) *ᵥ v) 0) :
    False := by
  obtain ⟨c, hc, hp⟩ := hp
  apply no_bound (f ∘ p) B hc
  filter_upwards [hp, he] with t ht hs
  exact ⟨hs.1, _, hasVelAt_line_iff.mp
    ((hs.2.1.hasJacAt le_rfl).comp_hasVelAt t (ht.1.hasVelAt le_rfl)),
    ht.2.2.trans (hs.2.2 _ ht.2.1)⟩

private lemma flat_end {G : Lor (SmoothBranching.flat 4)} {q : ℝ → V 4} {x : V 4} {k : Cone 4}
    (hq : G.Forever q) (lim : Tendsto q atTop (𝓝 x))
    (cg : Tendsto (fun t => G.cone (q t)) atTop (𝓝 k)) (good : k.Good) : False := by
  obtain ⟨c, hc, hq⟩ := hq
  -- Coordinate norm of velocity bounded below, using bounded metric.
  have b : ∀ᶠ tv in (atTop : Filter ℝ) ×ˢ 𝓝 (0 : V 4),
      Real.sqrt (-bil (G.mat (q tv.1)) tv.2 tv.2) < c :=
    (((cg.cone_g.comp tendsto_fst).bil tendsto_snd tendsto_snd).neg.sqrt).eventually
      (gt_mem_nhds (by simpa [bil_zero_right] using hc))
  obtain ⟨A, hA, V, hV, hb⟩ := mem_prod_iff.mp b
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨w, hw⟩ := good.exists_temporal
  obtain ⟨K, hK, hk⟩ := hw.eventually_speed
  -- Contradiction from scalar derivative bound.
  apply no_bound (fun t => w ⬝ᵥ q t) (w ⬝ᵥ x + 1) (div_pos hr hK)
  filter_upwards [hq, hA, (cg.prodMk_nhds tendsto_const_nhds).eventually hk,
    (tendsto_const_nhds.dotProduct lim).eventually
      (gt_mem_nhds (lt_add_one (w ⬝ᵥ x)))] with t ht ha hs hu
  have hd := (hasDerivAt_const t w).dotProduct
    (hasVelAt_flat_iff.mp (ht.1.hasVelAt le_rfl))
  rw [zero_dotProduct, zero_add] at hd
  refine ⟨hu.le, _, hd, (div_le_iff₀' hK).mpr (le_trans ?_ (hs _ ht.2.1))⟩
  by_contra! hsmall
  have hv : vel (SmoothBranching.flat 4) q t ∈ V := hball (by simpa using hsmall)
  exact ht.2.2.not_gt (@hb (t, _) ⟨ha, hv⟩)

lemma no_endpoint (hp : g.Forever p) (hg : g.GoodOn U)
    (m : ∀ᶠ t in atTop, p t ∈ U) {x} (hx : x ∈ U)
    (lim : Tendsto p atTop (𝓝 x)) : False := by
  have iso := (g.isoEmb_chart₁ (M.isChart x)).toLocalIso
  apply flat_end (hp.map iso (lim.eventually_mem (iso.isOpen.mem_nhds (M.mem x))))
    ((iso.continuousAt (M.mem x)).tendsto.comp lim) _ (hg.good x hx)
  rw [← g.inChart_chart_cone x]
  exact (hg.cont x hx x (M.mem x)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, m⟩)

lemma no_ceiling [PathCalc] [LimitAPI] (hp : g.Forever p) (hg : g.GoodOn U)
    (gh : g.GH U) {x} (h : ∀ᶠ t in atTop, g.Causal U (p t) x) : False := by
  have he := hp.choose_spec.2
  obtain ⟨a, ha⟩ := eventually_atTop.mp (he.and h)
  have hc : g.CausalOn p (Ici a) := .of_vel
    (fun _ ht => (ha _ ht).1.1) (fun _ ht => (ha _ ht).1.2.1)
  have m : MapsTo p (Ici a) U := fun _ ht => (ha _ ht).2.left_mem
  have K := gh.diamond isCompact_singleton
    (singleton_subset_iff.mpr (ha a le_rfl).2.left_mem) isCompact_singleton
    (singleton_subset_iff.mpr (ha a le_rfl).2.right_mem)
  have lim := gh.strong.tendsto_upper hc ordConnected_Ici m K
    (inter_subset_left.trans future_subset)
  rw [upperEnd_Ici] at lim
  apply Exists.elim (lim _) (fun _ hend =>
    hp.no_endpoint hg (h.mono fun _ ht => ht.left_mem) (future_subset hend.1.1) hend.2)
  exact (eventually_ge_atTop a).frequently.mono fun _ ht =>
    ⟨mem_future_singleton.mpr (hc.causal_of_le m ht Icc_subset_Ici_self),
     mem_past_singleton.mpr (ha _ ht).2⟩

end Forever

private lemma local_fast (hg : g.GoodOn U) {x} (hx : U ∈ 𝓝 x) :
    ∃ p : ℝ → M, p 0 = x ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), CdAt line M 1 p t ∧ g.time (p t) (vel M p t) ∧
        c ≤ Real.sqrt (-bil (g.mat (p t)) (vel M p t) (vel M p t)) := by
  have good := hg.good x (mem_of_mem_nhds hx)
  obtain ⟨v, hv⟩ := good.exists_time
  let e := M.chart x
  have iso := (g.isoEmb_chart_symm₁ (M.isChart x)).toLocalIso
  let q := fun t : ℝ => e x + t • v
  let p := e.symm ∘ q
  have q0 : q 0 = e x := by simp [q]
  have cd t : CdAt line (flat 4) 1 q t := by
    rw [cdAt_iff_contDiffAt]
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have dq t : HasVelAt (flat 4) q v t := by
    rw [hasVelAt_flat_iff]
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const v).const_add (e x)
  have target : q 0 ∈ e.target := q0 ▸ e.map_source (M.mem x)
  have p0 : p 0 = x := by rw [show p 0 = e.symm (q 0) from rfl, q0, e.left_inv (M.mem x)]
  have plim : Tendsto p (𝓝 0) (𝓝 x) := by
    rw [← p0]
    exact (iso.continuousAt target).tendsto.comp (cd 0).continuousAt
  have ev := (cd 0).continuousAt.eventually (e.open_target.eventually_mem target)
  have clim : Tendsto (fun t => (g.inChart e).cone (q t)) (𝓝 0) (𝓝 (g.cone x)) := by
    rw [← g.inChart_chart_cone x]
    have cg := (hg.cont _ (mem_of_mem_nhds hx) _ (M.mem x)).continuousAt hx
    apply (cg.tendsto.comp plim).congr'
    filter_upwards [ev] with t ht
    exact congrArg (g.inChart e).cone (e.right_inv ht)
  obtain ⟨c, hc, hc'⟩ := exists_between (Real.sqrt_pos.mpr
    (neg_pos.mpr ((good.time_iff hv).mp hv).1))
  refine ⟨p, p0, c, hc, ?_⟩
  filter_upwards [ev, clim.eventually_time_const hv,
    (clim.cone_g.bil tendsto_const_nhds tendsto_const_nhds).neg.sqrt.eventually
      (lt_mem_nhds hc')] with t ht hv' hc'
  have cj := iso.cdAt_one ht
  refine ⟨cj.comp (M := line) t (cd t), ?_⟩
  unfold p
  rw [((cj.hasJacAt le_rfl).comp_hasVelAt t (dq t)).vel, Function.comp_apply, iso.bil ht]
  exact ⟨(iso.time_iff ht).mpr hv', hc'.le⟩

private lemma slope_bound {f : ℝ → ℝ} {d} (hd : HasDerivAt f d 0) (h0 : f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] 0, f t ≤ C * -t := by
  obtain ⟨C, hc⟩ := exists_gt (max 0 (-d))
  refine ⟨C, (max_lt_iff.mp hc).1, ?_⟩
  have lim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE _)
  filter_upwards [lim.eventually (lt_mem_nhds (neg_lt.mp (max_lt_iff.mp hc).2)),
    self_mem_nhdsWithin] with t hs ht
  rw [slope_def_field, h0, sub_zero, sub_zero, lt_div_iff_of_neg ht, neg_mul] at hs
  rw [mul_neg]
  exact hs.le

private lemma speed_scale {m : Mat 4 4} {v : V 4} {w s C c : ℝ}
    (hw : 0 < w) (hs : 0 < s) (hC : 0 < C) (hws : w ≤ C * s)
    (hc : c ≤ Real.sqrt (-bil (w ^ 2 • m) v v)) :
    c / C ≤ Real.sqrt (-bil m (s • v) (s • v)) := by
  rw [smul_bil, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le] at hc
  rw [bil_smul_smul, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le,
      div_le_iff₀' hC, ← mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_right hws (Real.sqrt_nonneg _))

/-- A transverse approach with infinite physical length. -/
lemma Outflow.forever [PathTheory] [PushAPI] {g' : Lor M} {Ω : M → ℝ}
    (h : g.Outflow U Ω) (same : g.SameCones g')
    (conf : ∀ y ∈ U, 0 < Ω y → g.mat y = Ω y ^ 2 • g'.mat y)
    {x} (hx : x ∈ U) (hx0 : Ω x = 0) :
    ∃ p : ℝ → M, g'.Forever p ∧ Tendsto p atTop (𝓝 x) ∧
      ∀ᶠ t in atTop, g.Chron U (p t) x := by
  obtain ⟨W, sub, hw, past⟩ := h.new_open
  obtain ⟨q, rfl, c, hc, he⟩ := local_fast hw.toGoodOn (hw.isOpen.mem_nhds (sub hx))
  have cd := he.self_of_nhds.1
  obtain ⟨C, hC, hbound⟩ := slope_bound (hasVelAt_line_iff.mp
    (((h.cd _ hx).hasJacAt le_rfl).comp_hasVelAt 0 (cd.hasVelAt le_rfl))) hx0
  have hit : ∀ᶠ t in 𝓝[<] 0, g.Chron U (q t) (q 0) := by
    obtain ⟨a, b, hab, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (he.and (cd.continuousAt.eventually (hw.isOpen.eventually_mem (sub hx))))
    filter_upwards [Ioo_mem_nhdsLT hab.1] with t ht
    have mem s (hs : s ∈ Icc t 0) := hi (a := s) ⟨ht.1.trans_le hs.1, hs.2.trans_lt hab.2⟩
    exact past.chron hw.toGoodOn (Chron.of_vel ht.2 (fun s hs => (mem s hs).1.1)
      (fun s hs => (mem s hs).2) (fun s hs => (mem s hs).1.2.1)) hx
  -- Exponential reparametrization to give uniform physical speed.
  let f := fun t => -Real.exp (-t)
  have lim : Tendsto f atTop (𝓝 0) := by
    simpa only [neg_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have lim' : Tendsto f atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, .of_forall fun _ => neg_lt_zero.mpr (Real.exp_pos _)⟩
  refine ⟨q ∘ f, ⟨_, div_pos hc hC, ?_⟩, cd.continuousAt.tendsto.comp lim,
    lim'.eventually hit⟩
  filter_upwards [lim.eventually he, lim'.eventually hit, lim'.eventually hbound]
    with t ht hit bound
  have df : HasDerivAt f (-f t) t := by
    simpa [f] using! (hasDerivAt_id' t).neg.exp.neg
  have cf : CdAt line line 1 f t := by rw [cdAt_iff_contDiffAt]; unfold f; fun_prop
  have sf : 0 < -f t := neg_pos.mpr (neg_lt_zero.mpr (Real.exp_pos _))
  refine ⟨ht.1.comp (M := line) t cf, ?_⟩
  rw [((ht.1.hasVelAt le_rfl).scomp t df).vel, ← same.causal]
  refine ⟨((h.goodOn.good _ hit.left_mem).causal_of_time ht.2.1).smul sf.le,
    speed_scale (h.pos hit) sf hC bound ?_⟩
  rw [Function.comp_apply, ← conf _ hit.left_mem (h.pos hit)]
  exact ht.2.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
