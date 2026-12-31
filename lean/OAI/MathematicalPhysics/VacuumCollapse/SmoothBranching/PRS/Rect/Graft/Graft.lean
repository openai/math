module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RectanglePersist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintBaseLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Graft.Swap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Tone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Grafting

Here we solve the compact problem in `Swap`, using the PDE step in
`Evolve`. The result is the finite continuation needed for the
rectangle (compare PRS VI.B.3 and VI.C.2–3), including recovery
of high regularity and the application to regular resolutions.
Recall we have a fixed spacetime region in one box as well as old and
new solutions.

* Extend the old as a sliced metric d globally, mollify for
  high regularity and incorporate the new solution by a local
  cutoff. These dummies dᵢ on a torus converge to d.
* Choose settings with gauge constraint zero for dᵢ.
  Look for solutions whose *reduced residual* is a multiple μ
  of the dummy one; in a disk likewise for the *constraint residual* of
  the initial data. μ is a fixed cutoff, 1 wherever d isn't
  vacuum. Thus the changes tend to zero.
* Use the directed constraint solver a finite number of times,
  keeping Sobolev control with *no* loss of derivatives at
  each step, to launch the data. Arrange exact agreement on
  a protected disk (where μ=1).
* Solve by tracking dᵢ over the slab together with high regularity
  persistence. Apply finite speed for agreement in a protected cap,
  and for vacuum propagation in a region where the residuals
  are switched off.

## Outward march for the constraints

The march corrects data to have prescribed constraint residuals
throughout a disk, assuming the mismatch is small and initially
zero through a smaller disk, on which we preserve data exactly.
Applied with target residuals zero on a region of interest. The
metric and second form are extended over a torus and we march
through a small fraction of that torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Graft

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise

section
namespace March
open scoped RealArith

open Constraint PDE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Support geometry

We advance out of radius s with correction supported at radii
≥ s. We need cone geometry uniformly for s in [a, 0.2].
-/

variable {a s : ℝ} {c x : V 3}

def disk (c : V 3) (s : ℝ) : Set (V 3) := {x | rad (x - c) < s}

def region (c : V 3) (s : ℝ) : Set (V 3) := (copies (disk c s))ᶜ

theorem out (h : x ∈ disk c s) : x ∉ region c s :=
  not_not.mpr (subset_copies _ h)

theorem rad_dist (x y : V 3) : rad x - rad y ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  refine (rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _)

/-- Check the cone after translation by any lattice vector, in
coordinates centered at a copy of the disk. Direction is a
fraction of reduced displacement, aperture a/32. -/
theorem cone_ball {y z : V 3} {t : ℝ}
    (ha : 0 < a) (hs : s ∈ Icc a 0.2)
    (hy : s ≤ rad y) (hxy : dist x y < a / 32)
    (ht : t ∈ Ioc 0 1)
    (h : dist (y + (t * (1 / 4)) • reduce x) z < t * (a / 32)) :
    s ≤ rad z := by
  have ht' : 0 < t * (1 / 4) := mul_pos ht.1 (by norm_num)
  by_contra! hz
  -- A counterexample would have to be close to the center.
  have hx : ‖x‖ < 1 / 2 := by
    have hd := dist_triangle4 x y (y + (t * (1 / 4)) • reduce x) z
    rw [dist_comm y, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht'.le] at hd
    have hn := norm_sub_norm_le x z
    rw [← dist_eq_norm] at hn
    rarith [hd, hn, hxy, h, ht' * norm_reduce_le x, norm_le_rad z, hz, hs.1, hs.2,
      ht.2 * ha, ht.2, show (0.2 : ℝ) = 1/5 by norm_num]
  rw [reduce_eq hx] at h
  -- Compare to the exact radial expansion of y.
  have hd := dist_triangle ((1 + t * (1 / 4)) • y) (y + (t * (1 / 4)) • x) z
  conv_rhs at hd =>
    rw [add_smul, one_smul, dist_add_left, dist_smul₀, Real.norm_of_nonneg ht'.le, dist_comm y x]
  have hr := rad_dist ((1 + t * (1 / 4)) • y) z
  rw [rad_smul, abs_of_pos (add_pos zero_lt_one ht')] at hr
  rarith [hd, h, ht' * hxy, hr, hy, hz, ht.1 * hy, ht.1 * hs.1, ht.1 * ha]

theorem cones (c : V 3) (ha : 0 < a) :
    ConeFamily (region c '' Icc a 0.2) where
  closed := by
    rintro _ ⟨s, _, rfl⟩
    apply IsOpen.isClosed_compl
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨k, hk⟩
    have cv : Continuous (fun y => rad (y + latt k - c)) :=
      continuous_rad.comp ((continuous_id.add continuous_const).sub continuous_const)
    exact ((cv.tendsto x).eventually (gt_mem_nhds hk)).mono fun _ hy => ⟨k, hy⟩
  periodic := by
    rintro _ ⟨s, _, rfl⟩ x k
    exact not_congr (isPeriodicSet_copies _ x k)
  cone := by
    intro x
    refine ⟨a / 32, by positivity, (1 / 4 : ℝ) • reduce (x - c), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ y hy hxy t ht z hz ⟨k, hk⟩
    refine not_lt_of_ge (show s ≤ rad (z + latt k - c) from ?_) hk
    refine cone_ball (x := x + latt k - c) (y := y + latt k - c) ha hs
      (not_lt.mp (fun h => hy ⟨k, h⟩)) (by simpa) ht ?_
    rw [add_sub_right_comm x, reduce_add_latt, sub_add_eq_add_sub,
      dist_sub_right, add_right_comm y, dist_add_right, mul_smul, dist_comm]
    exact hz

theorem front_step (hs : 0 < s) {d : ℝ} (hd : 0 < d) :
    disk c (s + d) ⊆ front (region c s) d := by
  intro x hx bad
  have p := add_pos hs hd
  let y := (s / (s + d)) • (x - c) + c
  have h {e : ℝ} (he : 0 < e) : rad ((e / (s + d)) • (x - c)) < e := by
    rw [rad_smul, abs_of_pos (div_pos he p), div_mul_eq_mul_div, div_lt_iff₀ p]
    exact mul_lt_mul_of_pos_left hx he
  have hy : y ∈ disk c s := by
    change rad (_ + c - c) < s
    simpa using h hs
  refine out hy (bad ?_)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have step : (d / (s + d)) • (x - c) + y = x := by
    unfold y
    rw [← add_assoc, add_comm (_ • _) (_ • _), ← add_smul, ← add_div,
      div_self p.ne', one_smul, sub_add_cancel]
  rw [← eq_sub_iff_add_eq.mpr step]
  exact (norm_le_rad _).trans_lt (h hd)

/-! ## Two levels of Sobolev control

At low level we keep convergence and at high level just
regularity. A single step preserves both. High level can be
arbitrarily large, or even all orders for smooth data.
-/

structure Stable (m : ℕ) (n : ℕ∞ω) (w : ℕ → Pair) (v : Pair) : Prop where
  valid : Valid v
  base : ∃ b, PairBall (m + 6 + 1) v b
  near : Shrinks (PairBall (m + 6 + 1)) atTop (fun i => w i - v)
  high : ∀ᶠ i in atTop, Valid (w i) ∧ ∀ k : ℕ, ↑k ≤ n → ∃ b, PairBall (k + 6 + 1) (w i) b

/-- Target residuals. -/
structure Target (m : ℕ) (n : ℕ∞ω) (r : ℕ → Source) (v : Pair) : Prop where
  near : Shrinks (HBall (m + 6)) atTop (fun i => r i - Res 0 v)
  high : ∀ᶠ i in atTop, ∀ k : ℕ, ↑k ≤ n → ∃ b, HBall (k + 6) (r i) b

variable {m : ℕ} {n : ℕ∞ω} {w : ℕ → Pair} {v : Pair} {r : ℕ → Source}

theorem Stable.h7 (h : Stable m n w v) : ∃ b, PairBall 7 v b :=
  h.base.imp fun _ hb => hb.lower (by omega)

theorem Stable.bounded (h : Stable m n w v) :
    ∃ b, 1 ≤ b ∧ ∀ᶠ i in atTop, PairBall (m + 6 + 1) (w i) b := by
  obtain ⟨p, hp⟩ := h.base
  exact ⟨_, le_add_of_nonneg_right hp.nonneg,
    (h.near 1 zero_lt_one).mono fun _ hw => hw.of_sub_right hp⟩

theorem Stable.residual [Residual.API] (h : Stable m n w v) :
    Target m n (fun i => Res 0 (w i)) v where
  near := by
    intro ε hε
    obtain ⟨_, hb⟩ := h.base
    obtain ⟨δ, hδ, small⟩ := Residual.API.map_small 0 (by omega) h.valid hb hε
    filter_upwards [h.near δ hδ, h.high] with i hi hi'
    exact small (by simpa using hδ.le) hi'.1.1 hi
  high := by
    filter_upwards [h.high] with i hi k hk
    obtain ⟨_, hb⟩ := hi.2 k hk
    exact Residual.API.regular _ (by omega) hi.1 hb

/-- Change residuals by a smooth multiplier respecting the limit. -/
theorem Target.mul (h : Target m n r v) {μ : V 3 → ℝ} (hp : IsPeriodic μ)
    (hc : ContDiff ℝ ∞ μ) (hz : ∀ x, μ x • Res 0 v x = Res 0 v x) :
    Target m n (fun i x => μ x • r i x) v := by
  have est (k : ℕ) : ∃ C > 0, ∀ {f : Source} {b : ℝ}, HBall (k + 6) f b →
      HBall (k + 6) (fun x => μ x • f x) (C * b) := by
    have hμ : ContDiff ℝ (↑(k + 6 : ℕ)) μ :=
      hc.of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨p, hp'⟩ := hp.exists_hBall hμ
    let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ × V 3)
    obtain ⟨C, hC, e⟩ := mul_estimate (m := k + 6) L le_rfl le_rfl (by omega)
    exact ⟨C * max p 1, mul_pos hC (lt_max_of_lt_right zero_lt_one),
      fun hf => e (hp'.mono (le_max_left ..)) hf⟩
  constructor
  · obtain ⟨C, hC, e⟩ := est m
    refine h.near.imp_mul hC (.of_forall fun i b hb => ?_)
    simpa only [Pi.sub_apply, smul_sub, hz] using! e hb
  · filter_upwards [h.high] with i hi k hk
    obtain ⟨_, hr⟩ := hi k hk
    obtain ⟨_, _, e⟩ := est k
    exact ⟨_, e hr⟩

/-- One correction. Residual update is supported because already
correct on the previous disk. Solver gives exact new residual
through its uniform front. -/
theorem step [Residual.API] (hw : Stable m n w v) (hr : Target m n r v)
    {d δ : ℝ} {z : ℝ → Pair → Source → Pair}
    (ha : 0 < a) (hs : s ∈ Icc a 0.2) (hd : 0 < d) (hδ : 0 < δ)
    (hz : Solves 0 v (region c '' Icc a 0.2) (fun D => front D d) δ z)
    (correct : ∀ᶠ i in atTop, EqOn (Res 0 (w i)) (r i) (disk c s)) :
    ∃ w' : ℕ → Pair, Stable m n w' v ∧
      ∀ᶠ i in atTop, EqOn (w' i) (w i) (disk c s) ∧
        EqOn (Res 0 (w' i)) (r i) (disk c (s + d)) := by
  let f (i) := r i - Res 0 (w i)
  have small : Shrinks (HBall (m + 6)) atTop f := by
    simpa only [sub_sub_sub_cancel_right] using hr.near.sub hw.residual.near
  have D : region c s ∈ region c '' Icc a 0.2 := ⟨_, hs, rfl⟩
  have L : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ.le
  have good : ∀ᶠ i in atTop, Input v (region c s) δ (w i) (f i) := by
    filter_upwards [hw.high, hw.near δ hδ, small δ hδ, correct] with i hi hn hf he
    refine ⟨hi.1, hn.lower (by omega), hf.lower (by omega), ?_⟩
    rintro x hx ⟨k, hk⟩
    refine hx ?_
    rw [← hf.periodic x k]
    exact sub_eq_zero.mpr (he hk).symm
  let w' (i) := z 0 (w i) (f i)
  refine ⟨w', ⟨hw.valid, hw.base, ?_, ?_⟩, ?_⟩
  · -- Low estimate with uniform constant.
    have fixSmall : Shrinks (PairBall (m + 6 + 1)) atTop (fun i => w' i - w i) := by
      obtain ⟨p, hp, hb⟩ := hw.bounded
      obtain ⟨C, e⟩ := hz.estimate (m + 6) (by omega)
      have hC : 0 < max (C p) 1 := lt_max_of_lt_right zero_lt_one
      refine small.imp_mul hC ?_
      filter_upwards [good, hb, small 1 zero_lt_one] with i hi hb' h1 b hf
      exact (e.bound D L hi hb' (h1.mono hp) hf).mono
        (mul_le_mul_of_nonneg_right (le_max_left ..) hf.nonneg)
    intro ε hε
    filter_upwards [fixSmall _ (half_pos hε), hw.near _ (half_pos hε)] with i hf hn
    exact (hf.sub_trans hn).mono (add_halves ε).le
  · -- High estimates just for regularity, but at all levels jointly.
    filter_upwards [good, hw.high, hw.residual.high, hr.high] with i hi wh sh rh
    refine ⟨hz.valid D L hi, fun k hk => ?_⟩
    obtain ⟨_, h₁⟩ := wh.2 k hk
    obtain ⟨_, h₂⟩ := sh k hk
    obtain ⟨_, h₃⟩ := rh k hk
    have hf := h₃.sub' h₂
    obtain ⟨_, e⟩ := hz.estimate (k + 6) (by omega)
    exact ⟨_, (e.bound D L hi (h₁.mono (le_max_left ..))
      (hf.mono (le_max_right ..)) hf).of_sub_right h₁⟩
  · filter_upwards [good] with i hi
    constructor
    · intro x hx
      by_contra h
      exact out hx (hz.support D L hi (sub_ne_zero.mpr h))
    · have e := hz.res D L hi
      rw [show Res 0 (w i) + f i = r i by exact add_sub_cancel ..] at e
      exact e.mono (front_step (ha.trans_le hs.1) hd)

theorem disk_mono {s' : ℝ} (h : s ≤ s') : disk c s ⊆ disk c s' :=
  fun _ hx => lt_of_lt_of_le hx h

theorem march [Constraint.API] [Residual.API] (hw : Stable m n w v) (hr : Target m n r v)
    (ha : 0 < a)
    (correct : ∀ᶠ i in atTop, EqOn (Res 0 (w i)) (r i) (disk c a)) :
    ∃ w' : ℕ → Pair, Stable m n w' v ∧
      ∀ᶠ i in atTop, EqOn (w' i) (w i) (disk c a) ∧
        EqOn (Res 0 (w' i)) (r i) (disk c 0.2) := by
  obtain ⟨d, hd, δ, hδ, z, hz⟩ :=
    Constraint.API.directed 0 v _ hw.valid hw.h7 (cones c ha)
  by_contra nope
  have reach (k : ℕ) : ∃ u, Stable m n u v ∧
      ∀ᶠ i in atTop, EqOn (u i) (w i) (disk c a) ∧
        EqOn (Res 0 (u i)) (r i) (disk c (a + k • d)) := by
    induction k with
    | zero =>
      rw [zero_smul, add_zero]
      exact ⟨w, hw, correct.mono fun _ he => ⟨fun _ _ => rfl, he⟩⟩
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      obtain ⟨u, hu, he⟩ := ih
      rcases le_total 0.2 (a + k • d) with h | h
      · exact (nope ⟨u, hu, he.mono fun _ hi => ⟨hi.1, hi.2.mono (disk_mono h)⟩⟩).elim
      have hl : a ≤ a + k • d := le_add_of_nonneg_right (nsmul_nonneg hd.le _)
      obtain ⟨u', hu', he'⟩ := step hu hr ha ⟨hl, h⟩ hd hδ hz (he.mono fun _ hi => hi.2)
      refine ⟨u', hu', ?_⟩
      filter_upwards [he, he'] with i hi hi'
        using ⟨(hi'.1.mono (disk_mono hl)).trans hi.1, hi'.2⟩
  obtain ⟨k, hk⟩ := Archimedean.arch 0.2 hd
  have h := hk.trans (le_add_of_nonneg_left ha.le)
  obtain ⟨u, hu, he⟩ := reach k
  exact nope ⟨u, hu, he.mono fun _ hi => ⟨hi.1, hi.2.mono (disk_mono h)⟩⟩

/-! ## Return to classical norms -/

theorem pair_plus {k : ℕ} : (↑(k + 6 + 1 + 1) : ℕ∞ω) = ↑k + 8 := by
  rw [show k + 6 + 1 + 1 = k + 8 from rfl, Nat.cast_add, Nat.cast_ofNat]

theorem stable (hv : Valid v) (hp : IsPeriodic v)
    (hc : TendsCOn (↑m + 8) atTop w v univ)
    (hw : ∀ᶠ i in atTop, Valid (w i) ∧ IsPeriodic (w i) ∧ ContDiff ℝ (n + 8) (w i)) :
    Stable m n w v where
  valid := hv
  base := by
    have cv : ContDiff ℝ (↑(m + 6 + 1 + 1 : ℕ)) v := by
      rw [pair_plus]
      exact contDiff_iff_contDiffAt.mpr fun x => (hc x trivial).contDiffAt
    exact (hp.exists_hBall cv).imp fun _ => PairBall.of_both
  near :=
    (hc.sub_limit.shrinks_hBall pair_plus.le (hw.mono fun _ h => h.2.1.sub hp)).imp
      (.of_forall fun _ _ => PairBall.of_both)
  high := by
    filter_upwards [hw] with i hi
    refine ⟨hi.1, fun k hk => ?_⟩
    have h : (↑(k + 6 + 1 + 1 : ℕ) : ℕ∞ω) ≤ n + 8 :=
      pair_plus.le.trans (add_le_add_left hk _)
    exact (hi.2.1.exists_hBall (hi.2.2.of_le h)).imp fun _ => PairBall.of_both

theorem Stable.tends (h : Stable m n w v) : TendsCOn m atTop w v univ := by
  have near' : Shrinks (HBall (m + 6 + 1)) atTop (fun i => w i - v) :=
    h.near.imp (.of_forall fun _ _ => PairBall.both)
  have hk : m + 2 ≤ m + 6 + 1 := by omega
  obtain ⟨_, hb⟩ := h.base
  exact (near'.hBall_tendsCOn hk).of_sub_limit fun _ _ => (hb.both.contDiff hk).contDiffAt

theorem Stable.regular (h : Stable m n w v) (hn : n ≤ ∞) :
    ∀ᶠ i in atTop, Valid (w i) ∧ IsPeriodic (w i) ∧ ContDiff ℝ n (w i) := by
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp (hn.trans_lt (WithTop.coe_lt_top _)).ne
  filter_upwards [h.high] with i hi
  obtain ⟨_, h0⟩ := hi.2 0 (by simp)
  refine ⟨hi.1, h0.periodic, contDiff_iff_forall_nat_le.mpr (fun k hk => ?_)⟩
  obtain ⟨_, hb⟩ := hi.2 k (WithTop.coe_le_coe.mpr hk)
  exact hb.both.contDiff (by omega)

/-- Correct the constraints toward multiple μ of original residual,
keeping high regularity and convergence in possibly lower regularity.
Exact preservation up to radius a, exact correction up to radius 0.2. -/
theorem correct [Constraint.API] [Residual.API] {μ : V 3 → ℝ}
    (hn : n ≤ ∞) (hv : Valid v) (hp : IsPeriodic v)
    (hc : TendsCOn (↑m + 8) atTop w v univ)
    (hw : ∀ᶠ i in atTop, Valid (w i) ∧ IsPeriodic (w i) ∧ ContDiff ℝ (n + 8) (w i))
    (ha : 0 < a) (mp : IsPeriodic μ) (mc : ContDiff ℝ ∞ μ)
    (one : ∀ x, rad (x - c) < a → μ x = 1)
    (fix : ∀ x, μ x • Res 0 v x = Res 0 v x) :
    ∃ u, TendsCOn m atTop u v univ ∧
      ∀ᶠ i in atTop, Valid (u i) ∧ IsPeriodic (u i) ∧ ContDiff ℝ n (u i) ∧
        (∀ x, rad (x - c) < a → u i x = w i x) ∧
        (∀ x, rad (x - c) < 0.2 → Res 0 (u i) x = μ x • Res 0 (w i) x) := by
  have h := stable hv hp hc hw
  obtain ⟨u, hu, he⟩ := march h (h.residual.mul mp mc fix) ha (c := c)
    (.of_forall fun i x hx => by simp only [one x hx, one_smul])
  exact ⟨u, hu.tends, ((hu.regular hn).and he).mono fun i hi =>
    ⟨hi.1.1, hi.1.2.1, hi.1.2.2, hi.2.1, hi.2.2⟩⟩

end March
end

section
namespace Evolve

open PDE PDE.Ein Constraint _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

/-! ## Two levels of regularity for evolution

The rest of the construction is in classical regularity.
Track both levels by a single number of spare derivatives. -/

/-- Base low order m (for tracking), high order n (for persistence). -/
structure Levels where
  m : ℕ
  n : ℕ∞ω
  hm : (12 : ℕ∞ω) ≤ ↑m
  mn : ↑m ≤ n
  hn : n ≤ ∞

namespace Levels

variable (l : Levels)

def lo (k : ℕ) : ℕ∞ω := ↑l.m + ↑k
def hi (k : ℕ) : ℕ∞ω := l.n + ↑k

theorem gap (k) : l.lo k ≤ l.hi k := add_le_add_left l.mn _
theorem lo_mono : Monotone l.lo := fun _ _ h => add_le_add_right (Nat.cast_le.mpr h) _
theorem hi_mono : Monotone l.hi := fun _ _ h => add_le_add_right (Nat.cast_le.mpr h) _

theorem top (k) : l.hi k ≤ ∞ :=
  (add_le_add_left l.hn _).trans (WithTop.coe_le_coe.mpr le_top)

theorem lo_step (k) : l.lo k + 1 ≤ l.lo (k + 1) := by simp [lo, add_assoc]
theorem hi_step (k) : l.hi k + 1 ≤ l.hi (k + 1) := by simp [hi, add_assoc]

end Levels

/-- Index a family also by 'none', for its limiting member.
'late' properties should hold both at this member and eventually. -/
def late : Filter (Option ℕ) := pure none ⊔ map some atTop

theorem ev {P : Option ℕ → Prop} : (∀ᶠ i in late, P i) ↔ P none ∧ ∀ᶠ i in atTop, P (some i) :=
  Iff.rfl

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d k : ℕ} {q : Freq → V d} {l : Levels} {u : Option ℕ → V d → E}

/-- Periodic family, with convergence at the low level and
regularity at the high level. q inserts periods, either in
spacetime or on slices. -/
structure Run (q : Freq → V d) (l : Levels) (k : ℕ) (u : Option ℕ → V d → E) : Prop where
  tc : TendsCOn (l.lo k) atTop (fun i => u (some i)) (u none) univ
  high : ∀ᶠ i in atTop, ContDiff ℝ (l.hi k) (u (some i))
  per : ∀ᶠ i in late, ∀ x a, u i (x + q a) = u i x

namespace Run

theorem reg (h : Run q l k u) : ∀ᶠ i in late, ContDiff ℝ 3 (u i) := by
  have lo : 3 ≤ l.lo k := (show (3 : ℕ∞ω) ≤ 12 by decide).trans (l.hm.trans le_self_add)
  exact ev.mpr ⟨contDiff_iff_contDiffAt.mpr fun x => (h.tc x trivial).contDiffAt.of_le lo,
    h.high.mono fun _ h' => h'.of_le (lo.trans (l.gap k))⟩

@[elab_without_expected_type]
theorem lower (h : Run q l k u) (s : ℕ) (hs : s ≤ k := by decide) : Run q l s u :=
  ⟨h.tc.of_le (l.lo_mono hs), h.high.mono (fun _ h' => h'.of_le (l.hi_mono hs)), h.per⟩

@[elab_without_expected_type]
theorem prod {v : Option ℕ → V d → F} (h : Run q l k u) (h' : Run q l k v) :
    Run q l k (fun i x => (u i x, v i x)) where
  tc x hx := (h.tc x hx).prodMk (h'.tc x hx)
  high := (h.high.and h'.high).mono fun _ p => p.1.prodMk p.2
  per := (h.per.and h'.per).mono fun _ p x a => Prod.ext (p.1 x a) (p.2 x a)

@[elab_without_expected_type]
theorem post (h : Run q l k u) (g : E → F)
    (hg : ∀ᶠ i in late, ∀ x, ContDiffAt ℝ ∞ g (u i x)) :
    Run q l k (fun i x => g (u i x)) where
  tc x hx := (h.tc x hx).post (((ev.mp hg).1 x).of_le ((l.gap k).trans (l.top k)))
  high := by
    filter_upwards [h.high, (ev.mp hg).2] with i hi hgi
    exact contDiff_iff_contDiffAt.mpr fun x => ((hgi x).of_le (l.top k)).comp _ hi.contDiffAt
  per := h.per.mono fun _ p x a => congrArg g (p x a)

@[elab_without_expected_type]
theorem map (h : Run q l k u) (g : E → F) (hg : ContDiff ℝ ∞ g) :
    Run q l k (fun i x => g (u i x)) :=
  h.post g (.of_forall fun _ _ => hg.contDiffAt)

@[elab_without_expected_type]
theorem gradient (h : Run q l (k + 1) u) : Run q l k (fun i => grad (u i)) where
  tc x hx := TendsCAt.pi fun _ =>
    ((h.tc x hx).fderiv_right (l.lo_step k)).clm_apply tendsCAt_fixed
  high := h.high.mono fun _ hi => contDiff_iff_contDiffAt.mpr fun _ =>
    hi.contDiffAt.grad (l.hi_step k)
  per := by
    filter_upwards [h.per] with i hi x a
    have e : (fun y => u i (y + q a)) = u i := funext fun y => hi y a
    rw [← grad_translate, e]

@[elab_without_expected_type]
theorem partials (h : Run q l (k + 1) u) (a : Fin d) : Run q l k (fun i => pd a (u i)) :=
  h.gradient.map (fun z => z a) (contDiff_apply ..)

theorem cd_tx {n : ℕ∞ω} : ContDiff ℝ n (tx (n := 3) 0) :=
  (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)

@[elab_without_expected_type]
theorem launch {u : Option ℕ → V 4 → E} (h : Run latt4 l k u) :
    Run latt l k (fun i => slice (u i) 0) where
  tc x _ := cd_tx.contDiffAt.tendsCAt.andThen (h.tc _ trivial)
  high := h.high.mono fun _ hi => hi.comp cd_tx
  per := by
    filter_upwards [h.per] with i hi x a
    rw [slice, tx_add_latt, hi]
    rfl

theorem perOn {u : Option ℕ → V 4 → E} (h : Run latt4 l k u) :
    ∀ᶠ i in atTop, PerOn univ (u (some i)) :=
  (ev.mp h.per).2.mono fun _ hi => PerOn.mk fun x _ => hi x

end Run
end

/-! ## Gauge choice

Insert the coordinates' gauge error with opposite sign into
the settings. Gauge then vanishes identically. -/

local notation "M" => Mat 4 4
local notation "Space" => V 4 → M

-- Avoid unfolding during elaboration.

attribute [local irreducible] Matrix.det

def settings (g : Space) (x : V 4) : Settings :=
  target (-gaugePrincipal (g x) (grad g x))

def residual (g : Space) := FΛ 0 (settings g) g

variable {l : Levels} {g : Space} {x : V 4}

theorem gauge_zero (g : Space) (x) : C (settings g) g x = 0 := by
  rw [C, settings, gauge_target, add_neg_cancel]

structure Regular (g : Space) : Prop where
  cd : ContDiff ℝ 3 g
  sliced : ∀ x, Sliced (g x)

namespace Regular

theorem metric (h : Regular g) (x) : Coord.IsMetricAt 2 g x :=
  ⟨h.cd.contDiffAt.of_le (by decide), .of_forall fun y => (h.sliced y).isSymm,
    (h.sliced x).det_ne⟩

theorem cdS (h : Regular g) (x) : ContDiffAt ℝ 2 (settings g) x :=
  ((gaugePrincipal_cd ((h.metric x).contDiffAt)
    (h.cd.contDiffAt.grad le_rfl) (h.sliced x).det_ne).neg).prodMk contDiffAt_const

theorem zero [Reduction] (h : Regular g) (hv : Coord.ricci g x = 0) :
    residual g x = 0 :=
  (ricci_iff 0 ((h.cdS x).of_le (by decide)) (h.metric x)
    (.of_forall <| gauge_zero g)).mp (by rwa [zero_smul])

end Regular

variable {d : Option ℕ → Space} {μ : V 4 → ℝ} {c y : V 3} {a : ℝ}

structure Frame (l : Levels) (d : Option ℕ → Space) (μ : V 4 → ℝ) (c : V 3) (a : ℝ) :
    Prop where
  run : Run latt4 l 22 d
  sliced : ∀ᶠ i in late, ∀ x, Sliced (d i x)
  smooth : ContDiff ℝ ∞ μ
  per : PerOn univ μ
  fix : ∀ x, μ x = 1 ∨ Coord.ricci (d none) x = 0
  radius : 0 < a
  one : ∀ y, rad (y - c) < a → μ (tx 0 y) = 1

namespace Frame

theorem regular (h : Frame l d μ c a) : ∀ᶠ i in late, Regular (d i) :=
  (h.run.reg.and h.sliced).mono fun _ hi => ⟨hi.1, hi.2⟩

theorem runS (h : Frame l d μ c a) :
    Run latt4 l 21 (fun i => settings (d i)) :=
  ((h.run.lower 21).prod h.run.gradient).post
    (fun z => target (-gaugePrincipal z.1 z.2)) <|
      h.sliced.mono fun _ hs x =>
        (gaugePrincipal_cd contDiffAt_fst contDiffAt_snd (hs x).det_ne).neg.prodMk
          contDiffAt_const

theorem runR (h : Frame l d μ c a) :
    Run latt4 l 20 (fun i => residual (d i)) where
  tc := by
    intro x hx
    have hdet := ((ev.mp h.sliced).1 x).det_ne
    unfold residual
    rw [FΛ_zero]
    unfold F
    apply TendsCAt.sub
    · unfold wavePrincipal
      refine TendsCAt.sum fun i _ => TendsCAt.sum fun j _ => ?_
      exact (((h.run.lower 20).tc x hx).post
        ((contDiffAt_id.matrix_inv hdet).matrix_elem i j)).smul
          (((h.run.partials j).partials i).tc x hx)
    · have L := (h.runS.lower 20).prod h.runS.gradient
      have G := (h.run.lower 20).prod (h.run.gradient.lower 20)
      exact ((L.prod G).tc x hx).post
        (P_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst contDiffAt_snd.snd hdet)
  high := by
    have hle : l.hi 20 + 2 ≤ l.hi 22 := by unfold Levels.hi; norm_num [add_assoc]
    filter_upwards [h.run.high, h.runS.high, (ev.mp h.sliced).2] with i hd hS hs
    exact contDiff_iff_contDiffAt.mpr fun x => FΛ_regular _
      (hS.contDiffAt.of_le (l.hi_step _)) (hd.contDiffAt.of_le hle) (hs x).det_ne
  per := by
    filter_upwards [h.run.per, h.runS.per] with i hd hS x n
    unfold residual
    rw [← FΛ_translate, show (fun y => d i (y + latt4 n)) = d i from funext fun _ => hd _ n,
      show (fun y => settings (d i) (y + latt4 n)) = settings (d i) from
        funext fun _ => hS _ n]

end Frame

def wanted (μ : V 4 → ℝ) (g : Space) : Space := fun x => μ x • residual g x

theorem Frame.runW (h : Frame l d μ c a) :
    Run latt4 l 20 (fun i => wanted μ (d i)) := by
  have p : Run latt4 l 20 (fun _ => μ) :=
    ⟨fun _ _ => (h.smooth.contDiffAt.of_le ((l.gap 20).trans (l.top 20))).tendsCAt,
     .of_forall fun _ => h.smooth.of_le (l.top 20),
     .of_forall fun _ _ => h.per.add_latt4 trivial⟩
  exact (p.prod h.runR).map (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

theorem Frame.w_limit [Reduction] (h : Frame l d μ c a) :
    wanted μ (d none) = residual (d none) := by
  funext x
  rw [wanted]
  rcases h.fix x with he | hv
  · rw [he, one_smul]
  · rw [((ev.mp h.regular).1.zero hv), smul_zero]

theorem Regular.symm (μ : V 4 → ℝ) (h : Regular g) (x) : (wanted μ g x).IsSymm :=
  (FΛ_symm _ _ (h.metric x).eventually_isSymm).smul _

/-! ## Extract the initial constraints -/

def velocity0 (g : Space) := slice (pd 0 g) 0

def data (g : Space) : Pair :=
  fun y => (dataH (slice g 0) y, dataK (slice g 0) (velocity0 g) y)

theorem Regular.vsym (h : Regular g) (y) : (velocity0 g y).IsSymm :=
  pd_symm (h.metric _).eventually_isSymm _

theorem Regular.valid [CauchyAPI] (h : Regular g) : Valid (data g) := by
  have p (y : V 3) := (h.sliced (tx 0 y)).sliceMetric_posDef
  exact ⟨fun y => ⟨(p y).isSymm, CauchyAPI.isSymm_dataK _ (h.vsym y)⟩, p⟩

theorem Regular.res [CauchyAPI] [Reduction] (h : Regular g)
    (hv : Coord.ricci g (tx 0 y) = 0) : Res 0 (data g) y = 0 := by
  have hz : C (settings g) g = fun _ => 0 := funext (gauge_zero g)
  exact (res_zero 0 h.valid y).mpr (CauchyAPI.constrainedAtΛ_of_vanish
    (h.metric _) (h.sliced _) ((h.cdS _).of_le (by decide)) (h.zero hv)
    (gauge_zero g _) (by rw [hz, grad_const])).2

theorem Frame.runData [CauchyAPI] (h : Frame l d μ c a) :
    Run latt l 21 (fun i => data (d i)) := by
  have z := h.run.launch.lower 21
  have jet := z.prod (h.run.launch.gradient.prod (h.run.partials 0).launch)
  have H : ContDiff ℝ ∞ (sliceMetric (m := 3)) :=
    contDiff_matrix.mpr fun i j => contDiff_id.matrix_elem i.succ j.succ
  exact (z.map _ H).prod <| jet.post (fun p => kJet p.1 p.2.1 p.2.2) <|
    h.sliced.mono fun _ hi _ => CauchyAPI.contDiffAt_kJet (hi _)

/-! ## Correct the constraints -/

structure Correct (g : Space) (μ : V 4 → ℝ) (c : V 3) (a : ℝ) (v : Pair) : Prop where
  valid : Valid v
  preserved : ∀ y, rad (y - c) < a → v y = data g y
  res : ∀ y, rad (y - c) < 0.2 → Res 0 v y = μ (tx 0 y) • Res 0 (data g) y

def family {E : Type} (w : ℕ → E) (v : E) : Option ℕ → E
  | none => v
  | some i => w i

theorem Frame.prepare [CauchyAPI] [Reduction] [Constraint.API] [Residual.API]
    (h : Frame l d μ c a) :
    ∃ v : Option ℕ → Pair, v none = data (d none) ∧ Run latt l 13 v ∧
      ∀ᶠ i in atTop, Correct (d (some i)) μ c a (v (some i)) := by
  have hg := (ev.mp h.regular).1
  have fix (y) : slice μ 0 y • Res 0 (data (d none)) y = Res 0 (data (d none)) y := by
    rcases h.fix (tx 0 y) with he | hv
    · rw [slice, he, one_smul]
    · rw [hg.res hv, smul_zero]
  have ar := h.runData
  have cast : (↑(l.m + 13 : ℕ) : ℕ∞ω) = l.lo 13 := Nat.cast_add ..
  have lo : (↑(l.m + 13 : ℕ) : ℕ∞ω) + 8 ≤ l.lo 21 := by
    rw [cast]; unfold Levels.lo; norm_num [add_assoc]
  have hi : l.hi 13 + 8 ≤ l.hi 21 := by unfold Levels.hi; norm_num [add_assoc]
  obtain ⟨w, tc, wh⟩ := March.correct (l.top 13) hg.valid (ev.mp ar.per).1
    (ar.tc.of_le lo) (by
      filter_upwards [(ev.mp h.regular).2, (ev.mp ar.per).2, ar.high] with i g p k
      exact ⟨g.valid, p, k.of_le hi⟩)
    h.radius (h.per 0 trivial) (h.smooth.comp Run.cd_tx) h.one fix
  exact ⟨family w (data (d none)), rfl,
    ⟨tc.of_le cast.ge, wh.mono fun _ h' => h'.2.2.1,
      ev.mpr ⟨(ev.mp ar.per).1, wh.mono fun _ h' => h'.2.1⟩⟩,
    wh.mono fun _ h' => ⟨h'.1, h'.2.2.2.1, h'.2.2.2.2⟩⟩

/-! ## Launch

Reconstruct the metric data from the constraint data,
keeping the clock row and imposing zero gauge. -/

def head (g : Space) (v : Pair) (y : V 3) : M :=
  assemble (slice g 0 y 0) (v y).1

def speed (g : Space) (v : Pair) :=
  velocity (slice (settings g) 0) (head g v) (snd v) 0

section
variable [CauchyAPI]

theorem Regular.head_eq (h : Regular g) : head g (data g) = slice g 0 :=
  funext fun _ => CauchyAPI.assemble_sliceMetric (h.sliced _).isSymm

theorem Regular.speed_eq (h : Regular g) : speed g (data g) = velocity0 g := by
  have hz : dataC (slice (settings g) 0) (slice g 0) (velocity0 g) = 0 :=
    funext fun _ =>
      (CauchyAPI.dataC_slice _ (h.cd.differentiable (by decide) _)).trans (gauge_zero g _)
  rw [speed, h.head_eq, ← hz]
  exact funext fun _ => CauchyAPI.velocity_data _ (h.sliced _) (h.vsym _)
end

structure Launch (g : Space) (μ : V 4 → ℝ) (c : V 3) (a : ℝ) (u v : V 3 → M) : Prop where
  position : ∀ y, (u y).IsSymm
  velocity : ∀ y, (v y).IsSymm
  preserved : ∀ y, rad (y - c) < a → u y = slice g 0 y ∧ v y = velocity0 g y
  constraint : ∀ y, rad (y - c) < 0.2 → (μ (tx 0 y) = 0 ∨ Coord.ricci g (tx 0 y) = 0) →
    ConstrainedAtΛ 0 (slice (settings g) 0) u v y

theorem disk_ev (hy : rad (y - c) < a) : ∀ᶠ z in 𝓝 y, rad (z - c) < a :=
  ((continuous_rad.comp (continuous_id.sub continuous_const)).tendsto y).eventually
    (gt_mem_nhds hy)

theorem Correct.launch [Reduction] [CauchyAPI] {v : Pair} (h : Correct g μ c a v)
    (hg : Regular g) (hs : ∀ y, Sliced (head g v y)) :
    Launch g μ c a (head g v) (speed g v) where
  position y := (hs y).isSymm
  velocity y := CauchyAPI.isSymm_velocity _ _ _ (h.valid.1 y).2
  preserved y hy := by
    have he : head g v =ᶠ[𝓝 y] head g (data g) := by
      filter_upwards [disk_ev hy] with z hz
      rw [head, head, h.preserved z hz]
    rw [← hg.head_eq, ← hg.speed_eq]
    exact ⟨he.eq_of_nhds, CauchyAPI.velocity_congr rfl he
      (congrArg Prod.snd (h.preserved y hy)) rfl⟩
  constraint y hy he := by
    refine ⟨CauchyAPI.dataC_velocity _ _ _ (hs y), ?_⟩
    have H : dataH (head g v) = fst v :=
      funext fun _ => CauchyAPI.sliceMetric_assemble ..
    have K : dataK (head g v) (speed g v) = snd v :=
      funext fun y => CauchyAPI.dataK_velocity _ _ _ (hs y)
    rw [H, K, ← res_zero 0 h.valid, h.res y hy]
    rcases he with hz | hv
    · rw [hz, zero_smul]
    · rw [hg.res hv, smul_zero]

theorem Run.sliced {u : Option ℕ → V 3 → M} {k : ℕ} (h : Run latt l k u)
    (hs : ∀ y, Sliced (u none y))
    (hv : ∀ᶠ i in atTop, ∀ y, (u (some i) y).IsSymm) :
    ∀ᶠ i in late, ∀ y, Sliced (u i y) := by
  have box : ∀ᶠ i in atTop, ∀ y ∈ Metric.closedBall 0 (1/2),
      (u (some i) y).IsSymm → Sliced (u (some i) y) :=
    (isCompact_closedBall ..).eventually_all fun y _ =>
      (h.tc y trivial).tendsto.eventually (hs y).eventually_symm
  refine ev.mpr ⟨hs, ?_⟩
  filter_upwards [box, hv, (ev.mp h.per).2] with i hi sym p y
  rw [← IsPeriodic.reduce p y]
  exact hi _ (by simpa using norm_reduce_le y) (sym _)

structure Launching (l : Levels) (d : Option ℕ → Space) (μ : V 4 → ℝ) (c : V 3) (a : ℝ)
    (u v : Option ℕ → V 3 → M) : Prop where
  runU : Run latt l 13 u
  runV : Run latt l 12 v
  limitU : u none = slice (d none) 0
  limitV : v none = velocity0 (d none)
  prop : ∀ᶠ i in atTop, Launch (d (some i)) μ c a (u (some i)) (v (some i))

theorem Frame.launch [Reduction] [CauchyAPI] [Constraint.API] [Residual.API]
    (h : Frame l d μ c a) : ∃ u v, Launching l d μ c a u v := by
  obtain ⟨w, w₀, wr, wc⟩ := h.prepare
  let u i := head (d i) (w i)
  have hg := (ev.mp h.regular).1
  have hr : Run latt l 13 u := by
    have row : ContDiff ℝ ∞ (fun A : M => A 0) :=
      contDiff_pi.mpr fun j => contDiff_id.matrix_elem 0 j
    exact (((h.run.launch.lower 13).map _ row).prod (wr.map _ contDiff_fst)).map _
      CauchyAPI.contDiff_assemble
  have u₀ : u none = slice (d none) 0 := by unfold u; rw [w₀, hg.head_eq]
  have hs : ∀ᶠ i in late, ∀ y, Sliced (u i y) := by
    refine hr.sliced (by rw [u₀]; exact fun y => hg.sliced _) ?_
    exact wc.mono fun _ hi y => CauchyAPI.isSymm_assemble _ (hi.valid.1 y).1
  refine ⟨u, fun i => speed (d i) (w i), hr, ?_, u₀, by rw [w₀, hg.speed_eq], ?_⟩
  · have K := (wr.lower 12).map (fun z => (z.2, (0 : V 4))) (contDiff_snd.prodMk contDiff_const)
    exact ((h.runS.launch.lower 12).prod ((hr.lower 12).prod (hr.gradient.prod K))).post
      (fun z => velocityJet z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (hs.mono fun _ hi y => CauchyAPI.contDiffAt_velocityJet (hi y))
  · filter_upwards [wc, (ev.mp h.regular).2, (ev.mp hs).2] with i hc hg' hs'
    exact hc.launch hg' hs'

/-! ## Reduced solve and upgrade -/

def strip : Set (V 4) := slab (Ioo (-1) 1)

theorem time_zero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

structure Solution (n : ℕ∞ω) (g : Space) (μ : V 4 → ℝ) (c : V 3) (a : ℝ)
    (p : Space) : Prop where
  order : 3 ≤ n
  background : Regular g
  cd : ContDiffOn ℝ n p strip
  sliced : ∀ x ∈ strip, Sliced (p x)
  eqn : EqOn (FΛ 0 (settings g) p) (wanted μ g) strip
  launch : Launch g μ c a (slice p 0) (velocity0 p)

/-- Small error relative to another run. We use tracking
at unit scale. -/
theorem Run.delta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ} {q : Freq → V b} {u v : Option ℕ → V b → E}
    (hu : Run q l 10 u) (hv : Run q l 10 v) (he : u none = v none)
    {D : Set (V b)} :
    TendsCOn (↑l.m + 10) atTop (fun i => (1 : ℝ)⁻¹ • (u (some i) - v (some i))) 0 D := by
  simp only [inv_one, one_smul]
  intro x _
  simpa only [he, sub_self] using! (hu.tc x trivial).sub (hv.tc x trivial)

theorem Frame.solve [Reduction] [CauchyAPI] [Constraint.API] [Residual.API]
    [Ein.Evolution] [Persist] (h : Frame l d μ c a) :
    ∃ p, TendsCOn l.m atTop p (d none) strip ∧
      ∀ᶠ i in atTop, Solution l.n (d (some i)) μ c a (p i) := by
  obtain ⟨u, v, hu⟩ := h.launch
  have hm (k : ℕ) : (↑l.m : ℕ∞ω) ≤ l.hi k := l.mn.trans le_self_add
  obtain ⟨p, tc, props⟩ :=
    Ein.Evolution.solve_smooth 0 (n := l.m) (l.hm.trans' (by decide)) (l.mn.trans l.hn) (.inr rfl)
      isOpen_univ (subset_univ _) time_zero
      (((h.runS.lower 11).tc.of_le (l.lo_step 10)).mono (subset_univ _))
      ((h.run.lower 10).tc.mono (subset_univ _))
      (fun x _ => (ev.mp h.sliced).1 x)
      (t := fun _ => 1) (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩)
      ((hu.runU.lower 10).delta (h.run.launch.lower 10) hu.limitU)
      ((hu.runV.lower 10).delta ((h.run.partials 0).launch.lower 10) hu.limitV)
      ((h.runW.lower 10).delta (h.runR.lower 10) h.w_limit)
      (by
        filter_upwards [h.runS.perOn, h.runS.high] with i per cd
        have k : (↑l.m : ℕ∞ω) + 1 ≤ l.hi 21 := (add_le_add_left (hm 20) _).trans (l.hi_step 20)
        exact ⟨per, (cd.of_le k).contDiffOn⟩)
      (by
        filter_upwards [h.run.perOn, (ev.mp h.sliced).2] with i per hs
        exact ⟨per, fun x _ => (hs x).isSymm⟩)
      (by
        filter_upwards [(ev.mp hu.runU.per).2, hu.runU.high, hu.prop] with i per cd launch
        exact ⟨per, cd.of_le (hm _), launch.position⟩)
      (by
        filter_upwards [(ev.mp hu.runV.per).2, hu.runV.high, hu.prop] with i per cd launch
        exact ⟨per, cd.of_le (hm _), launch.velocity⟩)
      (by
        filter_upwards [h.runW.perOn, h.runW.high, (ev.mp h.regular).2] with i per cd hg
        exact ⟨per, (cd.of_le (hm _)).contDiffOn, fun _ _ => hg.symm μ _⟩)
  refine ⟨p, ?_, ?_⟩
  · simp only [inv_one, one_smul] at tc
    have low : (↑l.m : ℕ∞ω) ≤ l.lo 22 := le_self_add
    intro x hx
    simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add]
      using (tc x hx).add ((h.run.tc x trivial).of_le low)
  · filter_upwards [props, (ev.mp h.regular).2, hu.prop,
      (hu.runU.lower 12).high, hu.runV.high, (h.runS.lower 13).high,
      h.runS.perOn, (h.runW.lower 12).high] with i prop hg launch dU dV dS pS dW
    obtain ⟨pp, cd, sliced, eqn, pu, pv⟩ := prop
    refine ⟨(l.hm.trans l.mn).trans' (by decide), hg, ?_, sliced, eqn,
      by rwa [velocity0, pu, pv]⟩
    exact Persist.ein 0 time_zero l.hn (pS.mono (subset_univ _)) pp (cd.of_le l.hm) sliced
      (dS.of_le (l.hi_step 12)).contDiffOn (pu.symm ▸ dU) (pv.symm ▸ dV)
      (dW.contDiffOn.congr (fun _ hx => eqn hx))

/-! ## Agreement and vacuum

Agreement depends on the protected launch and unchanged residual on
the dependence region. Vacuum propagation may also use a second
source: near a set G the solution is already known to agree with
the dummy, so the gauge constraint is zero there. This lets us
propagate over a region with a hole in its center. -/

theorem open_strip : IsOpen strip := isOpen_slab isOpen_Ioo

namespace Solution

variable {n : ℕ∞ω} {p : Space} {K E G : Set (V 4)}
  (h : Solution n g μ c a p)

theorem at_launch (hx : x 0 = 0) : ∃ y, tx 0 y = x :=
  ⟨sp x, hx ▸ tx_sp x⟩

include h

theorem cd3 (hx : x ∈ strip) : ContDiffAt ℝ 3 p x :=
  (h.cd.contDiffAt (open_strip.mem_nhds hx)).of_le h.order

theorem ev_sliced (hx : x ∈ strip) : ∀ᶠ y in 𝓝 x, Sliced (p y) :=
  (open_strip.eventually_mem hx).mono h.sliced

theorem metric (hx : x ∈ strip) : Coord.IsMetricAt 2 p x :=
  ⟨(h.cd3 hx).of_le (by decide), (h.ev_sliced hx).mono fun _ hy => hy.isSymm,
    (h.sliced x hx).det_ne⟩

theorem launch_agree (hy : rad (y - c) < a) :
    g (tx 0 y) = p (tx 0 y) ∧ grad g (tx 0 y) = grad p (tx 0 y) := by
  have hx : tx 0 y ∈ strip := time_zero
  have e : slice g 0 =ᶠ[𝓝 y] slice p 0 :=
    (disk_ev hy).mono fun z hz => (h.launch.preserved z hz).1.symm
  refine ⟨e.eq_of_nhds, funext (Fin.cases (h.launch.preserved y hy).2.symm ?_)⟩
  intro i
  rw [grad, grad, ← pd_tx_right (h.background.cd.differentiable (by decide) _),
    ← pd_tx_right ((h.cd3 hx).differentiableAt (by decide))]
  exact e.pd_eq

theorem agree [Ein.Evolution] (hk : K ⊆ strip) (hμ : ∀ x ∈ K, μ x = 1)
    (hl : ∀ y, tx 0 y ∈ K → rad (y - c) < a)
    (hd : Depends g K {x | x 0 = 0}) :
    EqOn g p K := by
  intro x hx
  refine (Ein.Evolution.unique 0 (fun x _ => h.background.cdS x)
    (fun x _ => (h.background.metric x).contDiffAt)
    (fun _ hx => (h.metric (hk hx)).contDiffAt)
    (fun x _ => h.background.sliced x) (fun _ hx => h.sliced _ (hk hx))
    ?_ hd ?_ x hx).1
  · intro z hz
    rw [h.eqn (hk hz), wanted, hμ z hz, one_smul]
    rfl
  · rintro z ⟨hz, h0⟩
    obtain ⟨y, rfl⟩ := at_launch h0
    exact h.launch_agree (hl y hz)

theorem vac [Ein.Evolution] [CauchyAPI] [Reduction] (he : E ⊆ strip)
    (hm : ∀ x ∈ E, ∀ᶠ z in 𝓝 x, μ z = 0 ∨ Coord.ricci g z = 0)
    (hl : ∀ y, tx 0 y ∈ E → rad (y - c) < 0.2)
    (hg : ∀ x ∈ G, g =ᶠ[𝓝 x] p)
    (hd : Depends p E ({x | x 0 = 0} ∪ G)) :
    ∀ x ∈ E, Coord.ricci p x = 0 := by
  have red x (hx : x ∈ E) : FΛ 0 (settings g) p =ᶠ[𝓝 x] 0 := by
    filter_upwards [hm x hx, open_strip.eventually_mem (he hx)] with z hz hmem
    rw [h.eqn hmem, wanted, Pi.zero_apply]
    rcases hz with hz | hz
    · rw [hz, zero_smul]
    · rw [h.background.zero hz, smul_zero]
  intro x hx
  refine (Ein.Evolution.vanish 0 (fun x _ => h.background.cdS x)
    (fun _ hz => h.cd3 (he hz)) (fun _ hz => h.ev_sliced (he hz))
    red hd ?_ x hx).2.2.trans (zero_smul ..)
  rintro z ⟨hz, h0 | hG⟩
  · obtain ⟨y, rfl⟩ := at_launch h0
    refine CauchyAPI.vanish_of_constrainedAtΛ (h.metric (he hz)) (h.sliced _ (he hz))
      ((h.background.cdS _).of_le (by decide)) (red _ hz).eq_of_nhds ?_
    have ht := ((Run.cd_tx (n := 0)).continuous.tendsto y).eventually (hm _ hz)
    filter_upwards [disk_ev (hl y hz), ht] with y' hy' ht'
    exact h.launch.constraint y' hy' ht'
  · have zero : C (settings g) p =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(hg z hG).eventuallyEq_nhds] with w hw
      exact (C_congr .rfl hw.symm).trans (gauge_zero ..)
    exact ⟨zero.eq_of_nhds, (grad_congr zero).trans (grad_const ..)⟩

end Solution

/-- Correct a background sequence to extensions, with agreement
and vacuum properties on dependence regions as specified above.
μ is a cutoff to retain residuals; it must be 1 wherever the limiting
background isn't vacuum, and on some protected launch disk.

The backgrounds are periodic over space, globally defined.
Convergence and regularity requirements are only a fixed number
of derivatives above the output orders. -/
theorem extend [Reduction] [CauchyAPI] [Constraint.API] [Residual.API]
    [Ein.Evolution] [Persist] {m : ℕ} {n : ℕ∞ω} {b : ℕ → Space}
    (hm : 12 ≤ m) (mn : ↑m ≤ n) (hn : n ≤ ∞)
    (hp : PerOn univ g) (hs : ∀ x, Sliced (g x))
    (hc : TendsCOn (↑m + 22) atTop b g univ)
    (hb : ∀ᶠ i in atTop, PerOn univ (b i) ∧ ContDiff ℝ (n + 22) (b i) ∧
      ∀ x, Sliced (b i x))
    (mp : PerOn univ μ) (mc : ContDiff ℝ ∞ μ)
    (fix : ∀ x, μ x = 1 ∨ Coord.ricci g x = 0)
    (ha : 0 < a)
    (one : ∀ y, rad (y - c) < a → μ (tx 0 y) = 1) :
    ∃ p, TendsCOn m atTop p g strip ∧
      ∀ᶠ i in atTop, Solution n (b i) μ c a (p i) := by
  let levels : Levels := ⟨m, n, by exact_mod_cast hm, mn, hn⟩
  have period : ∀ᶠ i in late, ∀ x k, family b g i (x + latt4 k) = family b g i x :=
    ev.mpr ⟨fun _ => hp.add_latt4 trivial, hb.mono fun _ h _ => h.1.add_latt4 trivial⟩
  have fr : Frame levels (family b g) μ c a :=
    ⟨⟨hc, hb.mono (fun _ h => h.2.1), period⟩, ev.mpr ⟨hs, hb.mono fun _ h => h.2.2⟩,
      mc, mp, fix, ha, one⟩
  exact fr.solve

end Evolve
end

section

open _root_.Set _root_.Filter PDE Cyl EAlg
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Dummy extension -/

variable {E B K H U J : Set (V 4)} {g : Fabric} {f : ℕ → Fabric} {x : V 4} {n : ℕ∞ω}

theorem cutoff (h : IsClosed K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ φ : V 4 → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ x ∉ U, φ =ᶠ[𝓝 x] 0) ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ x ∈ W, φ x = 1 := by
  obtain ⟨φ, hc, -, h1, h0⟩ := exists_contDiff_cutoff_of_isClosed h ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hu)
  refine ⟨φ, hc, fun _ hx => h0.filter_mono (nhds_le_nhdsSet hx), ?_⟩
  obtain ⟨W, hw, kw, wu⟩ := mem_nhdsSet_iff_exists.mp (inter_mem (ho.mem_nhdsSet.mpr hu) h1)
  exact ⟨W, hw, kw, fun _ hx => (wu hx).1, fun _ hx => (wu hx).2⟩

theorem fade (h : IsClosed E) (ho : IsOpen U) (hu : E ⊆ U) (hg : Clear n g U) (hn : n ≤ ∞) :
    ∃ W, IsOpen W ∧ E ⊆ W ∧ W ⊆ U ∧
    ∃ d : Fabric, EqOn d g W ∧ ContDiff ℝ n d ∧ ∀ x, Sliced (met d x) := by
  obtain ⟨φ, hc, h0, W, hw, ew, wu, h1⟩ := cutoff h ho hu
  let p (x : V 4) := Tone.fade (φ x) (met g x)
  have far x (hx : x ∉ U) : p =ᶠ[𝓝 x] fun _ => eta 4 := by
    filter_upwards [h0 x hx] with y hy
    simp only [p, hy, Pi.zero_apply, Tone.fade_zero]
  have cd : ContDiff ℝ n p := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact (Tone.fade_contDiff.of_le hn).contDiffAt.comp x
        ((hc.of_le hn).contDiffAt.prodMk (mat.contDiff.contDiffAt.comp x (hg.cd x hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (far x hx)
  refine ⟨W, hw, ew, wu, ten ∘ p, fun x hx => ?_, ten.contDiff.comp cd, fun x => ?_⟩
  · simp only [Function.comp_apply, p, h1 x hx, Tone.fade_one, met, ten_mat]
  · have hs : Sliced (p x) := by
      by_cases hx : x ∈ U
      · exact Tone.fade_sliced _ (hg.sliced x hx)
      · rw [(far x hx).eq_of_nhds]
        exact sliced_eta _
    rwa [met, Function.comp_apply, mat_ten_of_isSymm hs.isSymm]

theorem improve {k : ℕ∞} (hn : n ≤ ∞)
    (h : IsClosed K) (ho : IsOpen J) (hu : K ⊆ J) (hg : ContDiff ℝ k g)
    (hc : TendsCOn k atTop f g J) (hd : ∀ i x, x ∈ J → ContDiffAt ℝ n (f i) x) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ J ∧
      ∃ b, (∀ i, EqOn (b i) (f i) W) ∧ TendsCOn k atTop b g univ ∧ ∀ i, ContDiff ℝ n (b i) := by
  obtain ⟨φ, hφ, h0, W, hw, kw, wj, h1⟩ := cutoff h ho hu
  obtain ⟨d, cd, tc, -⟩ := smoothApprox hg
  let b i x := d i x + φ x • (f i x - d i x)
  have out x (hx : x ∉ J) : ∀ᶠ y in 𝓝 x, ∀ i, b i y = d i y := by
    filter_upwards [h0 x hx] with y hy i
    simp [b, hy]
  refine ⟨W, hw, kw, wj, b, ?_, fun x _ => ?_, fun i => ?_⟩
  · intro i x hx
    simp [b, h1 x hx]
  · have a := tc x trivial
    by_cases hx : x ∈ J
    · simpa only [sub_self, smul_zero, add_zero] using a.add
        (((hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt).smul ((hc x hx).sub a))
    · exact a.congr ((tendsto_snd.eventually (out x hx)).mono fun _ e => (e _).symm) .rfl
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have a := ((cd i).of_le hn).contDiffAt (x := x)
    by_cases hx : x ∈ J
    · exact a.add ((hφ.of_le hn).contDiffAt.smul ((hd i x hx).sub a))
    · exact a.congr_of_eventuallyEq ((out x hx).mono fun _ e => e i)

/-- Matching on neighborhoods of E and its protected part respectively. -/
structure Dummy (low high : ℕ∞ω) (E K U J : Set (V 4))
    (g : Fabric) (f : ℕ → Fabric) (d : Fabric) (b : ℕ → Fabric) : Prop where
  tc : TendsCOn low atTop b d univ
  cd : ∀ i, ContDiff ℝ high (b i)
  dp : PerOn univ d
  bp : ∀ i, PerOn univ (b i)
  ds : ∀ x, Sliced (met d x)
  bs : ∀ᶠ i in atTop, ∀ x, Sliced (met (b i) x)
  ref : ∃ W, IsOpen W ∧ E ⊆ W ∧ W ⊆ U ∧ EqOn d g W
  patch : ∃ W, IsOpen W ∧ E ∩ K ⊆ W ∧ W ⊆ J ∧ ∀ i, EqOn (b i) (f i) W

open Metric

theorem bound (hx : x ∈ box) : x ∈ closedBall 0 0.01 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  cases i using Fin.cases with
  | zero => exact hx.1.le
  | succ i => exact (norm_le_pi_norm (sp x) i).trans ((norm_le_rad _).trans hx.2.le)

theorem slice_eventually (hc : TendsCOn n atTop f g univ) (hs : ∀ x, Sliced (met g x)) :
    ∀ᶠ i in atTop, ∀ x ∈ closedBall 0 1, Sliced (met (f i) x) := by
  refine (isCompact_closedBall _ _).eventually_all fun x _ => ?_
  exact ((mat.continuous.tendsto _).comp (hc x trivial).tendsto).eventually_sliced (hs x)
    (.of_forall fun _ => isSymm_mat _)

theorem dummy {k : ℕ∞} (hn : n ≤ ∞)
    (he : IsClosed E) (hk : IsClosed K) (hu : IsOpen U) (hj : IsOpen J)
    (eu : E ⊆ U) (ej : E ∩ K ⊆ J) (eb : E ⊆ box)
    (hg : Clear k g U) (hf : ∀ i, Clear n (f i) J) (hc : TendsCOn k atTop f g J) :
    ∃ d b, Dummy k n E K U J g f d b := by
  have hk' : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨W, hw, ew, wu, d, dw, cd, ds⟩ := fade he hu eu hg hk'
  have tc : TendsCOn k atTop f d (J ∩ W) := fun x hx =>
    (hc x hx.1).congr (.of_forall fun _ => rfl) (dw.symm.eventuallyEq_of_mem (hw.mem_nhds hx.2))
  obtain ⟨Y, hy, ey, yj, b, by', bt, cb⟩ := improve hn (he.inter hk) (hj.inter hw)
    (subset_inter ej (inter_subset_left.trans ew)) cd tc
    (fun i x hx => (hf i).cd x hx.1)
  -- Compose with a periodic extension of the identity on the box,
  -- so sliced is needed on just one compact set.
  obtain ⟨r, rp, cr, rb, re⟩ := exists_contDiff_periodic_local_id_ball4 0
    (show (0.01 : ℝ) < 1/2 by norm_num) zero_lt_one (by norm_num)
  refine ⟨d ∘ r, fun i => b i ∘ r, (fun x _ =>
    (cr.of_le hk').contDiffAt.tendsCAt.andThen (bt _ trivial)),
    fun i => (cb i).comp (cr.of_le hn), rp.comp _, fun _ => rp.comp _,
    fun _ => ds _, (slice_eventually bt ds).mono (fun _ hi x =>
      hi _ (ball_subset_closedBall (rb x))), ?_, ?_⟩
  · exact ⟨_, hw.inter open_box, subset_inter ew eb, inter_subset_left.trans wu, fun _ hx =>
      (congrArg d (re (bound hx.2))).trans (dw hx.1)⟩
  · exact ⟨_, hy.inter open_box, subset_inter ey (inter_subset_left.trans eb),
      fun _ hx => (yj hx.1).1, fun i _ hx => (congrArg _ (re (bound hx.2))).trans (by' i hx.1)⟩

/-! ## Where to retain dummy residuals

Our evolution will adjust the dummies on a fixed slab. We plan a
cutoff μ for the residuals. It must retain the dummy residuals
(μ = 1) at least on K to give agreement there; on E we want
the target residuals zero. This is feasible because the dummies
are already vacuum near the intersection. We only taper within
a vacuum region of the *limit*, so the change tends to zero.
-/

structure Plan (E K : Set (V 4)) (d : Fabric) (b : ℕ → Fabric)
    (μ : V 4 → ℝ) (c : V 3) (a : ℝ) : Prop where
  per : PerOn univ μ
  cd : ContDiff ℝ ∞ μ
  fix : ∀ x, μ x = 1 ∨ Coord.ricci (met d) x = 0
  pos : 0 < a
  disk : ∀ y, rad (y - c) < a → μ (tx 0 y) = 1
  retain : ∀ x ∈ K, μ x = 1
  launch : ∀ y, tx 0 y ∈ K → rad (y - c) < a
  target : ∀ i x, x ∈ E → ∀ᶠ z in 𝓝 x, μ z = 0 ∨ Coord.ricci (met (b i)) z = 0
  prepare : ∀ y, tx 0 y ∈ E → rad (y - c) < 0.2

theorem ric_reduce (hp : PerOn univ g) (x : V 4) :
    Coord.ricci (met g) (reduce4 x) = Coord.ricci (met g) x := by
  obtain ⟨k, hk⟩ := exists_reduce4 x
  have : (fun y => met g (y + latt4 k)) = met g :=
    funext fun _ => congrArg mat (hp.add_latt4 trivial k)
  rw [hk, ← Coord.ricci_comp_add_right, this]

variable {d : Fabric} {b : ℕ → Fabric}

theorem planning {W Y : Set (V 4)} (he : IsClosed E) (hk : IsCap K)
    (eb : E ⊆ box) (kb : K ⊆ box)
    (hw : IsOpen W) (hy : IsOpen Y) (ew : E ⊆ W) (ey : E ∩ K ⊆ Y)
    (hp : PerOn univ d)
    (ref : ∀ x ∈ W, Coord.ricci (met d) x = 0)
    (patch : ∀ i x, x ∈ Y → Coord.ricci (met (b i)) x = 0) :
    ∃ μ c a, Plan E K d b μ c a := by
  -- μ = 1 − χ (after periodizing).
  have sub : E \ Y ⊆ (W ∩ box) \ K := fun x hx =>
    ⟨⟨ew hx.1, eb hx.1⟩, fun hxk => hx.2 (ey ⟨hx.1, hxk⟩)⟩
  obtain ⟨χ, hc, h0, Z, hz, ez, -, h1⟩ :=
    cutoff (he.sdiff hy) ((hw.inter open_box).sdiff hk.compact.isClosed) sub
  have far x (hr : 0.01 ≤ rad (sp x)) : χ x = 0 :=
    (h0 x (fun hx => hr.not_gt hx.1.2.2)).eq_of_nhds
  have cd := contDiff_periodize4 hc (show (0.01 : ℝ) < 1/2 by norm_num)
    (fun x hr => far x (hr.le.trans (norm_le_rad _)))
  have same : EqOn (periodize4 χ) χ box := fun x hx =>
    periodize4_eq χ ((norm_le_rad _).trans_lt (hx.2.trans (by norm_num)))
  have zero x (hx : x ∈ K) : periodize4 χ =ᶠ[𝓝 x] 0 :=
    (same.eventuallyEq_of_mem (open_box.mem_nhds (kb hx))).trans (h0 x (fun h => h.2 hx))
  have out x (hr : rad (sp x) ∈ Icc 0.02 0.1) : periodize4 χ x = 0 :=
    (periodize4_eq χ (((norm_le_rad _).trans hr.2).trans_lt (by norm_num))).trans
      (far x (le_trans (by norm_num) hr.1))
  obtain ⟨c, a, ha, -, launch, disk, prep⟩ := hk.disks kb zero out
  refine ⟨fun x => 1 - periodize4 χ x, c, a, (perOn_periodize4 χ).comp (1 - ·),
    contDiff_const.sub cd, ?_, ha, fun y hr => sub_eq_self.mpr (disk y hr),
    fun x hx => sub_eq_self.mpr (zero x hx).eq_of_nhds,
    launch, ?_, fun y hy => prep y (eb hy)⟩
  · intro x
    by_cases hx : reduce4 x ∈ W
    · exact .inr ((ric_reduce hp x).symm.trans (ref _ hx))
    · exact .inl (sub_eq_self.mpr (h0 _ (fun h => hx h.1.1)).eq_of_nhds)
  · intro i x hx
    by_cases h : x ∈ Y
    · exact (hy.eventually_mem h).mono fun z h' => .inr (patch i z h')
    · filter_upwards [hz.eventually_mem (ez ⟨hx, h⟩), open_box.eventually_mem (eb hx)]
        with z hz hb
      exact .inl (sub_eq_zero.mpr ((same hb).trans (h1 z hz)).symm)

/-! ## Agreement and propagation -/

namespace Problem

open Evolve

variable {μ : V 4 → ℝ} {c : V 3} {a : ℝ}
variable {m : ℕ} (q : Problem m n B K H U J g f)
include q

theorem closed : IsClosed (B \ H) :=
  q.outer.compact.isClosed.sdiff q.hole

theorem k_sub : K ⊆ B := q.kb.trans interior_subset

theorem rim_in : frontier B ∪ frontier K ⊆ B \ H := by
  rintro x (hx|hx)
  · exact ⟨q.outer.compact.isClosed.frontier_subset hx, fun h =>
      hx.2 (q.kb (interior_subset (q.hk (subset_closure h))))⟩
  · exact ⟨q.k_sub (q.protectedCap.compact.isClosed.frontier_subset hx),
      fun h => hx.2 (q.hk (subset_closure h))⟩

theorem tempered {k : ℕ∞ω} {p : ℕ → Fabric} (hc : TendsCOn k atTop p g (B \ H)) :
    ∀ᶠ i in atTop, ∀ x ∈ frontier B ∪ frontier K, Tempered (p i) x :=
  evTemp (q.outer.rimCompact.union q.protectedCap.rimCompact)
    (fun _ hx => hx.elim q.outer.rim_ne q.protectedCap.rim_ne)
    (fun x hx => q.ref.sliced x (q.inU (q.rim_in hx)))
    q.temp (fun x hx => hc x (q.rim_in hx))

/-- At a late index. Pack the solution into a fabric. Boundary
tests for the dummy give agreement through K; those for the
solution then propagate vacuum in the shell. -/
theorem propagate [Ein.Evolution] [Ein.Reduction] [Ein.CauchyAPI] {p : V 4 → Mat 4 4} {i : ℕ}
    (hb : B ⊆ strip) (pl : Plan (B \ H) K d b μ c a)
    (hs : ∀ x, Sliced (met (b i) x))
    (sol : Solution n (met (b i)) μ c a p)
    (hd : ∀ x ∈ frontier K, Tempered (b i) x)
    (hv : ∀ x ∈ frontier B, Tempered (ten ∘ p) x) :
    Clear n (ten ∘ p) (B \ H) ∧ EqOn (ten ∘ p) (b i) K := by
  have hk := q.k_sub.trans hb
  have he : B \ H ⊆ strip := sdiff_subset.trans hb
  have agree := sol.agree hk pl.retain pl.launch
    (q.protectedCap.depends fun x hx => ⟨hs x, hd x hx⟩)
  let v : Fabric := ten ∘ p
  have eq : EqOn (met v) p strip :=
    fun _ hx => mat_ten_of_isSymm (sol.sliced _ hx).isSymm
  have sl x (hx : x ∈ strip) : Sliced (met v x) := (eq hx).symm ▸ sol.sliced x hx
  have dep := q.outer.depends_diff (g := v) q.hole (fun x hx =>
    ⟨sl x (he (q.rim_in (.inl hx))), hv x hx⟩)
  have vac := sol.vac he (pl.target i) pl.prepare
    (fun _ hx => agree.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (q.hk hx)))
    (dep.congr (eq.mono he))
  refine ⟨⟨fun x hx => ten.contDiff.contDiffAt.comp x
    (sol.cd.contDiffAt (open_strip.mem_nhds (he hx))), fun x hx => sl x (he hx),
    fun x hx => (Coord.ricci_congr (eq.eventuallyEq_of_mem (open_strip.mem_nhds (he hx)))).trans
      (vac x hx)⟩, fun x hx => mat_injective ?_⟩
  exact (eq (hk hx)).trans (agree hx).symm

theorem getPlan {low high : ℕ∞ω} (hb : B ⊆ box)
    (D : Dummy low high (B \ H) K U J g f d b) :
    ∃ μ c a, Plan (B \ H) K d b μ c a := by
  obtain ⟨W, hw, ew, wu, dw⟩ := D.ref
  obtain ⟨Y, hy, ey, yj, by'⟩ := D.patch
  refine planning q.closed q.protectedCap (sdiff_subset.trans hb) (q.k_sub.trans hb)
    hw hy ew ey D.dp ?_ ?_
  · intro x hx
    exact (Coord.ricci_congr ((hw.eventually_mem hx).mono fun _ hz =>
      congrArg mat (dw hz))).trans (q.ref.vac x (wu hx))
  · intro i x hx
    exact (Coord.ricci_congr ((hy.eventually_mem hx).mono fun _ hz =>
      congrArg mat (by' i hz))).trans ((q.replacement i).vac x (yj hx))

end Problem

/-! ## Assembly -/

variable [Ein.Reduction] [Ein.CauchyAPI] [Constraint.API] [Constraint.Residual.API]
  [Ein.Evolution] [Persist]

open Evolve

theorem Problem.solveSmall {m : ℕ} (q : Problem m n B K H U J g f)
    (hb : B ⊆ box) (D : Dummy (↑m + 64) (n + 64) (B \ H) K U J g f d b) :
    Solvable m n B K H g f := by
  obtain ⟨μ, c, a, pl⟩ := q.getPlan hb D
  have short (r : ℕ∞ω) : r + 22 ≤ r + 64 := add_le_add_right (by decide) r
  obtain ⟨p, tp, sol⟩ := extend (g := met d) (b := fun i => met (b i))
    q.hm q.mn q.hn (D.dp.comp mat) D.ds
    (fun x hx => ((D.tc x hx).of_le (short _)).andThen mat.contDiff.contDiffAt.tendsCAt)
    (D.bs.mono fun i hs => ⟨(D.bp i).comp mat, mat.contDiff.comp ((D.cd i).of_le (short _)), hs⟩)
    pl.per pl.cd pl.fix pl.pos pl.disk
  have sub : B ⊆ strip := fun _ hx =>
    abs_lt.mp ((hb hx).1.trans (by norm_num))
  have ref x (hx : x ∈ B \ H) : d =ᶠ[𝓝 x] g := by
    obtain ⟨_, hw, ew, -, dw⟩ := D.ref
    exact dw.eventuallyEq_of_mem (hw.mem_nhds (ew hx))
  have tb : TendsCOn (↑m + 64) atTop b g (B \ H) :=
    fun x hx => (D.tc x trivial).congr (.of_forall fun _ => rfl) (ref x hx)
  have tv : TendsCOn m atTop (fun i => ten ∘ p i) g (B \ H) := by
    intro x hx
    exact ((tp x (sub hx.1)).andThen ten.contDiff.contDiffAt.tendsCAt).congr
      (.of_forall fun _ => rfl) ((ref x hx).mono fun _ hz => (ten_mat _).trans hz)
  refine ⟨_, tv, ?_⟩
  filter_upwards [sol, D.bs, q.tempered tb, q.tempered tv] with i si hs inner outer
  obtain ⟨cl, eq⟩ := q.propagate sub pl hs si
    (fun x hx => inner x (.inr hx)) (fun x hx => outer x (.inl hx))
  obtain ⟨_, -, ey, -, by'⟩ := D.patch
  exact ⟨cl, fun _ hx => (eq hx.2).trans (by' i (ey hx))⟩

theorem small : SmallGraft := by
  intro m n B K H U J g f q hb
  have hn : n + 64 ≤ ∞ := (add_le_add_left q.hn _).trans (by decide)
  obtain ⟨d, b, D⟩ := dummy (k := (m : ℕ∞) + 64) hn q.closed q.protectedCap.compact.isClosed
    q.openU q.openJ q.inU q.inJ (sdiff_subset.trans hb) q.ref q.replacement q.convergence
  exact q.solveSmall hb D

public theorem providesSwap [CurvatureAPI] : SwapAPI := of_smallGraft small

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Rect.Graft.providesSwap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Graft
