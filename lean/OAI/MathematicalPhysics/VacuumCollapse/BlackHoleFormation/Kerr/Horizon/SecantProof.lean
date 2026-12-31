module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrHorizonSecant
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Profile
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SecantTools
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! First-order dependence through the horizon construction.

We consider the defect (discrepancy between secants) of the height. By
compactness using the jet difference bound this exists as a field. We
show it vanishes at time zero for unit angles, by linearizing the null
graph equation there and using redshift for uniqueness among bounded
solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Horizon
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra HJ
open scoped _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-- Nonnegative time and unit angles. -/
private def face : Set X := Ici 0 ×ˢ {n | rad n = 1}

private lemma in_half {y} (hy : y ∈ face) : y ∈ half :=
  lt_of_lt_of_le (by norm_num : (-0.01 : ℝ) < 0) hy.1

/-- Penalized maximum controlling the derivative in every projected unit-time direction. -/
private lemma max_test {u : X → ℝ} {M : ℝ}
    (hd : ∀ y ∈ face, DifferentiableAt ℝ u y)
    (hb : ∀ y ∈ face, u y ≤ M)
    {n : V 3} (hn : rad n = 1) (hp : 0 < u (0, n)) :
    ∃ y ∈ face, 0 < u y ∧
      ∀ z : V 4, x z < 2 → (z 0, ang z) = y →
        ∀ v : V 4, v 0 = 1 → fderiv ℝ u y (v 0, fderiv ℝ ang z v) ≤ u y/20 := by
  let a := u (0, n) / 20
  have ha : 0 < a := by unfold a; positivity
  let f (y : X) := u y - a * y.1
  let K : Set X := Icc 0 (M/a) ×ˢ {n | rad n = 1}
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq _)
  have sub : K ⊆ face := prod_mono Icc_subset_Ici_self Set.Subset.rfl
  have cover (y) (hy : y ∈ face) (h : 0 ≤ f y) : y ∈ K :=
    ⟨⟨hy.1, (le_div_iff₀' ha).mpr ((sub_nonneg.mp h).trans (hb y hy))⟩, hy.2⟩
  have eq : f (0, n) = u (0, n) := by simp only [f, mul_zero, sub_zero]
  have hm := cover (0, n) ⟨self_mem_Ici, hn⟩ (eq.symm ▸ hp.le)
  obtain ⟨y, hy, h⟩ := hc.exists_isMaxOn ⟨_, hm⟩ (f := f) (fun z hz => by
    exact ((hd z (sub hz)).continuousAt.sub (continuousAt_const.mul continuousAt_fst)).continuousWithinAt)
  have high : u (0, n) ≤ f y := eq.ge.trans (h hm)
  have hu : u (0, n) ≤ u y :=
    high.trans (sub_le_self _ (mul_nonneg ha.le (sub hy).1))
  refine ⟨y, sub hy, hp.trans_le hu, fun z hz he v hv => ?_⟩
  have hmz : IsLocalMaxOn (fun w : V 4 => f (w 0, ang w)) {w | 0 ≤ w 0} z := by
    filter_upwards [self_mem_nhdsWithin,
      continuous_x.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hz)] with w hw hw'
    change f _ ≤ f _
    rw [he]
    rcases le_total 0 (f (w 0, ang w)) with p | p
    · exact h (cover _ ⟨hw, rad_ang hw'⟩ p)
    · exact p.trans (hp.le.trans high)
  subst y
  have ht : v ∈ posTangentConeAt {w : V 4 | 0 ≤ w 0} z := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 0 ≤ z 0 + t * v 0
    rw [hv, mul_one]
    exact add_nonneg (sub hy).1 ht.le
  let proj := (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)
  have d := ((hd _ (sub hy)).hasFDerivAt.comp z
    (proj.hasFDerivAt.prodMk (differentiableAt_ang hz).hasFDerivAt)).sub
      (proj.hasFDerivAt.const_smul a)
  have j := hmz.hasFDerivWithinAt_nonpos d.hasFDerivWithinAt ht
  apply (sub_nonpos.mp j).trans
  change a * v 0 ≤ _
  rw [hv, mul_one]
  exact div_le_div_of_nonneg_right hu (by norm_num)

/-- Conditions for uniqueness, with gap widening bounded below in a germ. -/
private structure Base (δ C : ℝ) (d : Backdrop) : Prop where
  valid : d.Valid 40 δ
  good : d.h.Good d.g d.m C
  sliced : ∀ z ∈ Cylinder, Sliced (d.g z)
  cost : ∀ t, C * d.m.env t ≤ 1
  red : ∀ t, 0.1 < Model.kappa (d.m.path t) - C * d.m.env t

/-- Minimum speed, as a function of phase (putative height and its derivative). -/
private def speed (d : Backdrop) (y : X) (q : Phase) :=
  let z := polar y.1 q.1 y.2
  minSpeed (d.g z) (Pi.single 0 1) (cov z q.2)

variable {δ C : ℝ} {d : Backdrop} {y : X}

private lemma ring_nhds (h : Base δ C d) (hy : y ∈ face) :
    ringX ∈ 𝓝 (d.h y) :=
  have hr := h.good.range (in_half hy)
  Icc_mem_nhds ((show (0.499999 : ℝ) < _ by norm_num).trans hr.1)
    (hr.2.trans (by norm_num))

private lemma polar_tube (hy : y ∈ face) {r} (hr : r ∈ ringX) :
    polar y.1 r y.2 ∈ Height.tube :=
  ⟨in_half hy, (x_polar y.1 (ring_lt hr) hy.2).symm ▸ hr⟩

private lemma tube_cylinder {z} (hz : z ∈ Height.tube) : z ∈ Cylinder :=
  ⟨hz.1, ring_subset_cyl hz.2⟩

private lemma cov_at (h : Base δ C d) {z} (hz : z ∈ Height.tube)
    (e : (z 0, ang z) = y) :
    cov z (fderiv ℝ d.h y) = d.h.cov z := by
  subst y
  exact cov_height (ring_lt hz.2) ((h.good.cd hz.1).differentiableAt (by decide))

private lemma speed_eq (h : Base δ C d) (hy : y ∈ face) :
    speed d y (duo d.h y) = 0 := by
  have hr := mem_of_mem_nhds (ring_nhds h hy)
  let z := polar y.1 (d.h y) y.2
  have hz := polar_tube hy hr
  have he : (z 0, ang z) = y := Prod.ext rfl (ang_polar _ (ring_lt hr) hy.2)
  have sd := speed_cov (ring_lt hz.2) (h.sliced _ (tube_cylinder hz)) (fderiv ℝ d.h y)
  have gap : d.h.gap z = 0 := d.h.gap_pt (ring_lt hr) hy.2
  have hc := h.good.gap_rate hz
  rw [gap, mul_zero, sub_zero, abs_zero, mul_zero, abs_nonpos_iff] at hc
  refine sd.minVel_dot.symm.trans ?_
  rw [cov_at h hz he, Height.cov_dot, neg_eq_zero]
  exact hc

/-- Strict redshift test on a phase direction with positive height component
and small (or negative) slope along every projected future direction.
Estimate the minimum speed at a nearby phase with a trial velocity. -/
private lemma red_test (h : Base δ C d) (hy : y ∈ face) {p : Phase}
    (hs : DifferentiableAt ℝ (speed d y) (duo d.h y)) (hp : 0 < p.1)
    (ht : ∀ z : V 4, x z < 2 → (z 0, ang z) = y →
      ∀ v : V 4, v 0 = 1 → p.2 (v 0, fderiv ℝ ang z v) ≤ p.1/20) :
    0 < fderiv ℝ (speed d y) (duo d.h y) p := by
  let q (s : ℝ) := duo d.h y - s • p
  have q0 : q 0 = duo d.h y := by simp [q]
  have dq : HasDerivAt q (-p) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const p).const_sub (duo d.h y)
  rw [← q0] at hs
  have lim := (hs.hasFDerivAt.comp_hasDerivAt 0 dq).tendsto_slope_zero_right
  rw [map_neg, q0] at lim
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), (q s).1 ∈ ringX ∧
      0.1 < Model.kappa (d.m.path y.1) - C * (s*p.1 + d.m.env y.1) := by
    apply Eventually.and (dq.continuousAt.fst.eventually (by simp only [q0]; exact ring_nhds h hy))
    exact (continuousAt_const.sub (continuousAt_const.mul
      ((continuousAt_id.mul continuousAt_const).add continuousAt_const))).eventually
        (lt_mem_nhds (by simpa using h.red y.1))
  apply neg_neg_iff_pos.mp
  apply lt_of_le_of_lt _ (neg_neg_of_pos (show 0 < p.1/20 by positivity))
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds near]
    with s (hs : 0 < s) ⟨hr, hbig⟩
  rw [zero_add, Function.comp_apply, Function.comp_apply, q0, speed_eq h hy, sub_zero,
    smul_eq_mul, inv_mul_le_iff₀ hs]

  let z := polar y.1 (q s).1 y.2
  let v := d.h.light d.g z
  have hz := polar_tube hy hr
  have he : (z 0, ang z) = y := Prod.ext rfl (ang_polar _ (ring_lt hr) hy.2)
  have hsli := h.sliced _ (tube_cylinder hz)
  have sd := speed_cov (ring_lt hz.2) hsli (fderiv ℝ d.h y)
  rw [cov_at h hz he] at sd
  apply (hsli.speedMetric.minSpeed_le_unit _ sd.minVel_causal sd.minVel_unit).trans
  have test :
      cov z (q s).2 ⬝ᵥ v = - fderiv ℝ d.h.gap z v + s * p.2 (v 0, fderiv ℝ ang z v) := by
    rw [← Height.cov_dot, ← cov_at h hz he, cov_dot, cov_dot]
    let u := (v 0, fderiv ℝ ang z v)
    change _ - (fderiv ℝ d.h y u - s * p.2 u) = _
    rw [← sub_add]
  change cov z (q s).2 ⬝ᵥ v ≤ _
  rw [test]
  have gap : d.h.gap z = s*p.1 :=
    (d.h.gap_polar _ (ring_lt hr) hy.2).trans (sub_sub_cancel _ _)
  have hgap := h.good.gap_rate hz
  rw [gap, abs_of_pos (mul_pos hs hp), abs_le, polar_zero] at hgap
  have hv := ht z (ring_lt hz.2) he v (h.good.light_time hz)
  linarith only [mul_lt_mul_of_pos_right hbig (mul_pos hs hp),
    hgap.1, mul_le_mul_of_nonneg_left hv hs.le]

/-- Uniqueness for bounded solutions of the linearized equation. -/
private lemma unique_linear {u : X → ℝ} {M}
    (h : Base δ C d)
    (hd : ∀ y ∈ face, DifferentiableAt ℝ u y)
    (hb : ∀ y ∈ face, |u y| ≤ M)
    (hs : ∀ y ∈ face, DifferentiableAt ℝ (speed d y) (duo d.h y))
    (he : ∀ y ∈ face, fderiv ℝ (speed d y) (duo d.h y) (duo u y) = 0)
    {n : V 3} (hn : rad n = 1) : u (0, n) = 0 := by
  rcases lt_trichotomy 0 (u (0, n)) with p | p | p
  · obtain ⟨y, hy, hp, ht⟩ := max_test hd (fun y hy => (abs_le.mp (hb y hy)).2) hn p
    exact False.elim ((red_test h hy (p := duo u y) (hs y hy) hp ht).ne' (he y hy))
  · exact p.symm
  · obtain ⟨y, hy, hp, ht⟩ := max_test (u := -u) (fun y hy => (hd y hy).neg)
      (fun y hy => neg_le.mpr (abs_le.mp (hb y hy)).1) hn (neg_pos.mpr p)
    have hj : duo (-u) y = -duo u y :=
      Prod.ext rfl (fderiv_neg (𝕜 := ℝ))
    have hr := red_test h hy (p := duo (-u) y) (hs y hy) hp ht
    rw [hj, map_neg, he y hy, neg_zero] at hr
    exact False.elim (lt_irrefl _ hr)

/-! ## First order dependence -/

variable {θ : Quad} {b : Hy (Four → Backdrop)}

private lemma speed_smooth (h : Base δ C d) (hy : y ∈ face)
    (hg : ∀ z ∈ Cylinder, θ.SmoothAt 2 (fun a => (b a).g) d.g z) :
    θ.SmoothAt 1 (fun a => speed (b a) y) (speed d y) (duo d.h y) := by
  let q := duo d.h y
  let z (p : Phase) := polar y.1 p.1 y.2
  have dz : ContDiff ℝ 1 z := contDiff_polar contDiff_const contDiff_fst contDiff_const
  have hz : z q ∈ Height.tube := polar_tube hy (mem_of_mem_nhds (ring_nhds h hy))
  have dg := ((hg _ (tube_cylinder hz)).of_le (show 1 ≤ _ by decide)).pre (g := z) dz.contDiffAt
  have dc := Quad.SmoothAt.fixed (θ := θ) (k := 1)
    (cd_cov dz.contDiffAt (ring_lt hz.2) contDiffAt_snd)
  have post : ContDiffAt ℝ 2 (fun r : Mat 4 4 × V 4 => minSpeed r.1 (Pi.single 0 1) r.2)
      (d.g (z q), cov (z q) q.2) :=
    contDiffAt_fst.minSpeed contDiffAt_const contDiffAt_snd
      (speed_cov (ring_lt hz.2) (h.sliced _ (tube_cylinder hz)) _)
  exact (dg.prodMk dc).post post le_rfl

private lemma defect_zero {u : X → ℝ} {M}
    (h : Base δ C d) (hb : Ev (∀ a, Base δ C (b a)))
    (hg : ∀ z ∈ Cylinder, θ.SmoothAt 2 (fun a => (b a).g) d.g z)
    (hu : ∀ y ∈ face, θ.HasDefectAt 2 (fun a => (b a).h) d.h u y)
    (bound : ∀ y ∈ face, |u y| ≤ M)
    {n} (hn : rad n = 1) : u (0, n) = 0 := by
  refine unique_linear h (fun y hy => (hu y hy).cd_defect.differentiableAt (by decide))
    bound (fun y hy => (speed_smooth h hy hg).cd.differentiableAt (by decide)) ?_ hn
  intro y hy
  have ht := hu y hy
  have j : θ.HasDefectAt 0 (fun a => duo (b a).h) (duo d.h) (duo u) y :=
    (ht.of_le (Nat.zero_le _)).prodMk (ht.fderiv_right (by decide))
  have c := j.andThen (speed_smooth h hy hg).hasDefectAt le_rfl
  have e := c.smooth_iff.mp ((Quad.Smooth.const 0).congr (fun a =>
    hb.mono fun ha => (speed_eq (ha a) hy).symm))
  exact (add_zero _).symm.trans e

private lemma jet_bound (h : Base δ C d) (hy : y ∈ half) :
    JBound 3 d.h y 1 := by
  have jc : JBound 30 (fun w => d.h w - Model.xPlus (d.m.path y.1)) y 1 :=
    ⟨(h.good.cd hy).sub contDiffAt_const, (h.good.jet hy).trans (h.cost _)⟩
  have v := h.good.range hy
  exact (jc.of_le (by decide)).uncenter
    (abs_le.mpr ⟨le_trans (by norm_num) v.1.le, v.2.le.trans (by norm_num)⟩)

/-- Compactness yields a defect, bounded uniformly. -/
private lemma get_defect
    (H : Bounds height δ C)
    (h : Base δ C d) (hb : Ev (∀ a, Base δ C (b a)))
    (tame : θ.Tame (OutClose 40) (fun a => (b a).g))
    (near : ∀ a, ∃ η : Hy ℝ, η ≺ 1 ∧ Ev (OutClose 40 (b a).g d.g η)) :
    ∃ u, (∀ y ∈ face, θ.HasDefectAt 2 (fun a => (b a).h) d.h u y) ∧
      ∃ M, ∀ y ∈ face, |u y| ≤ M := by
  let f : Hy (Four → X → ℝ) := fun a => (b a).h
  have lip {i j : Backdrop} (hi : Base δ C i) (hj : Base δ C j)
      {r : ℝ} (e : OutClose 40 i.g j.g r) (y : X) (hy : y ∈ half) :
      jnorm 3 (i.h - j.h) y ≤ C*r :=
    (jnorm_mono (by decide)).trans (H.lip hi.valid hj.valid e hy)
  have nh (y : X) (hy : y ∈ half) (a) : Near (𝓝 (d.h y)) (f a y) := by
    obtain ⟨r, hr, e⟩ := near a
    apply (Near.const _).trans_dist
    refine near_zero_iff.mpr (Bound.trans_strict ((Bound.of_le (.of_forall dist_nonneg) ?_).trans
      (Bound.const_mul C .rfl)) hr)
    filter_upwards [hb, e] with _ hb e
    rw [dist_comm, dist_eq_norm]
    exact (norm_le_jnorm _ (f a - d.h) y).trans (lip (hb _) h e y hy)
  have rate (i : Bool) : ∃ K : ℝ, Ev (∀ y ∈ half,
      jnorm 3 (f (i, true) - f (i, false)) y ≤ K * θ.ε) := by
    obtain ⟨r, hr, e⟩ := tame (i, true) (i, false)
    obtain ⟨K, _, hk⟩ := Bound.const_mul C (hr.same rfl)
    use K
    filter_upwards [hb, e, hk, θ.pos] with _ hb e hk pos
    rw [abs_of_pos pos] at hk
    exact fun y hy => (lip (hb _) (hb _) e y hy).trans ((le_abs_self _).trans hk)
  have defect (y : X) (hy : y ∈ face) : θ.HasDefectAt 2 f d.h (θ.deltaFn f) y := by
    have ho := open_half.mem_nhds (in_half hy)
    refine Quad.FieldBounds.ascoli_of_near ⟨?_, ?_⟩
      ((eventually_mem_set.mpr ho).mono nh)
    · intro a w hw
      have j := (hb.and (hw.mem ho)).mono (fun h => jet_bound (h.1 a) h.2)
      exact ⟨j.mono (·.cd), Bound.of_le (.of_forall (jnorm_nonneg ..)) (j.mono (·.bound))⟩
    · intro i w hw
      obtain ⟨K, hk⟩ := rate i
      exact (Bound.of_le (.of_forall (jnorm_nonneg ..))
        ((hk.and (hw.mem ho)).mono fun h => h.1 _ h.2)).trans (Bound.const_mul K .rfl)
  choose K hk using rate
  refine ⟨_, defect, K true + K false, fun y hy => ?_⟩
  have sec (i : Bool) : |θ.sec (fun a => f a y) i| ≤ K i := by
    apply le_of_tendsto ((defect y hy).loose.secant i).tendsto.abs
    filter_upwards [hk i, θ.pos] with _ hk hp
    rw [Quad.slope, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_comm]
    exact (norm_le_jnorm 3 (f _ - f _) y).trans (hk y (in_half hy))
  exact (abs_sub _ _).trans (add_le_add (sec _) (sec _))

private lemma regime (H : Bounds height δ C) :
    Backdrop.HorizonQuadRegime {d | Base δ C d} := by
  intro θ d (h : Base δ C d) b (hb : Ev (∀ a, Base δ C (b a))) tame calm near n hn
  have hg (z) (hz : z ∈ Cylinder) :
      θ.SmoothAt 2 (fun a => (b a).g) d.g z := by
    have nn (a : Four) (w) (hw : w ∈ Cylinder) : Near (𝓝 (d.g w)) ((b a).g w) := by
      obtain ⟨r, hr, e⟩ := near a
      apply (Near.const _).trans_dist
      refine near_zero_iff.mpr ((Bound.of_le (.of_forall dist_nonneg) ?_).trans_strict hr)
      filter_upwards [e] with _ e
      rw [dist_comm, dist_eq_norm]
      exact (norm_le_bnorm _ _ _).trans (bnorm_le_bnorm2.trans (e w hw))
    have cd {d} (h : Base δ C d) (z) (hz : z ∈ Cylinder) :
        ContDiffAt ℝ ((40 : ℕ) + 2) d.g z :=
      (h.valid.settles.vacuum.smooth z hz).of_le
        (add_le_add_left (Nat.cast_le.mpr h.valid.order) _)
    have floor : Ev (∀ a, OutClose 40 (b a).g d.g 1) := by
      apply eventually_all.mpr
      intro a
      obtain ⟨r, hr, e⟩ := near a
      exact (e.and ((near_zero_iff.mpr hr).mem (ge_mem_nhds zero_lt_one))).mono
        fun h z hz => (h.1 z hz).trans h.2
    have s := smoothAt_ofTame θ Exterior.cyl_open
      (fun z hz => ⟨hz.2.1, Exterior.slab_lt (Exterior.cyl_slab hz)⟩)
      (cd h) ((hb.and floor).mono fun h a z hz => ⟨cd (h.1 a) z hz, h.2 a z hz⟩)
      tame calm hz
    exact (s.of_le (by decide)).congr_lim ((Exterior.cyl_open.eventually_mem hz).mono
      fun w hw => Quad.limit_eq_of_near (nn _ w hw))

  obtain ⟨u, hu, _, bound⟩ := get_defect H h hb tame near
  have s := hu (0, dir n) ⟨self_mem_Ici, rad_dir hn⟩
  refine (s.pre (g := fun m => (0, dir m))
    (contDiffAt_const.prodMk (contDiffAt_dir hn))).congr_lim .rfl ?_
  exact (eventually_ne_nhds hn).mono fun m hm => defect_zero h hb hg hu bound (rad_dir hm)

public theorem horizonQuad [HorizonAPI] : Backdrop.HorizonQuadAPI := by
  obtain ⟨δ, hδ, C, hC, H⟩ := spec
  refine ⟨_, ?_, regime H⟩
  obtain ⟨σ, hσ, _, hs⟩ := Exterior.sliced
  change ∀ᶠ d in Backdrop.general, Base δ C d
  filter_upwards [Backdrop.eventually_valid 40 hδ, Backdrop.eventually_valid 2 hσ,
    Backdrop.eventually_valid 0 (show (0 : ℝ) < 0.001 by norm_num),
    Backdrop.tendsto_ε.eventually (ge_mem_nhds (show 0 < 0.1 / C by positivity))]
    with d hd hs' hsmall he
  have cost (t) : C * d.m.env t ≤ 0.1 := by
    rw [← le_div_iff₀' hC]
    have hdec : decay t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
    exact (hd.settles.env_le t).trans ((mul_le_of_le_one_right hd.pos.le hdec).trans he)
  refine ⟨hd, H.good hd, fun _ hz => (hs hs' hz).1,
    fun t => (cost t).trans (by norm_num), fun t => ?_⟩
  have hp : ‖d.m.path t‖ < 1/100 :=
    (norm_le_norm_sub_add _ _).trans_lt
      ((add_le_add ((hd.settles.near t).trans hsmall.le) hsmall.small).trans_lt (by norm_num))
  linarith only [(Model.kappa_bounds hp).1, cost t]

end Kerr.Horizon
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Horizon.horizonQuad
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
