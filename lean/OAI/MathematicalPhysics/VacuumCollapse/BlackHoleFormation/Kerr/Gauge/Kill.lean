module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.KillAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlExact

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Launched
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeBeltTube
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ConnectionOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearBasic
import Mathlib.Analysis.ODE.Gronwall

/-!
# Elimination of ancient gauge and parameter resonances

After ancient classification we have
`a = D h + A'(q)` with `q' = -v`.
Reading out at every beat, the driver therefore eliminates q.
Then after subtracting a Killing field from h we have readout of h
on a narrow shell. Transport in the thread direction resets h
to zero in one period.

In this file capital `T` is always the upper endpoint of the
ancient domain; we use `τ` for an individual tick.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Gauge
open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

open Ancient

namespace Kill
open SmoothBranching SmoothBranching.Extensions

variable {T b : ℝ} {z : V 4} {t τ : ℝ}

/-! ## Geometry and propagation -/

structure Range (b : ℝ) : Prop where
  lo : 1/2 < b
  hi : b ≤ 2/3

namespace Range

variable (r : Range b)
include r

lemma quarter : (1/4 : ℝ) ∈ Ioo 0 b :=
  ⟨by norm_num, (by norm_num : (1/4 : ℝ) < 1/2).trans r.lo⟩

lemma belt_mem {y : V 3} (ht : t < T) (hy : y ∈ belt 0.01) :
    tx t y ∈ dom T b := by
  obtain ⟨hl, hu⟩ := x_mem_of_belt hy t
  exact ⟨ht, lt_of_lt_of_le (by norm_num) hl, hu.trans_lt (lt_trans (by norm_num) r.lo)⟩

lemma anchor_mem (ht : t < T) : tx t Anchor.y0 ∈ dom T b :=
  ⟨ht, Anchor.x_y0 t ▸ r.quarter⟩

lemma lt (hz : z ∈ dom T b) : x z < 2 :=
  hz.2.2.trans (r.hi.trans_lt (by norm_num))

lemma band (hz : z ∈ dom T b) : x z ∈ Model.band :=
  ⟨lt_trans (by norm_num) hz.2.1, hz.2.2.trans (r.hi.trans_lt (by norm_num))⟩

lemma wide (hz : z ∈ dom T b) : x z ∈ Icc (-0.05) 0.8 :=
  ⟨le_trans (by norm_num) hz.2.1.le, hz.2.2.le.trans (r.hi.trans (by norm_num))⟩

lemma back (hz : z ∈ dom T b) {s : ℝ} (hs : s ≤ 0) :
    flow s z ∈ dom T b :=
  ⟨(add_le_of_nonpos_right hs).trans_lt hz.1,
    x_flow_mem (convex_Ioo ..) r.quarter (r.lt hz) hz.2 hs⟩

lemma transport_cont (hz : z ∈ dom T b) : ContinuousAt transport z := by
  have h : ContDiffAt ℝ ∞ transport z := ContDiffAt.neg (ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp (contDiffAt_X (r.lt hz)) i).smul
      (contDiffAt_pi.mp (Model.contDiffAt_K (r.band hz)) i))
  exact h.continuousAt

/-- A field parallel along threads vanishes if zero at the back of the thread. -/
lemma propagate (hz : z ∈ dom T b) (ht : τ ≤ z 0) {L : V 4 → TAlg →L[ℝ] TAlg}
    (hc : ∀ {z}, z ∈ dom T b → ContinuousAt L z) (f : V 4 → TAlg)
    (back : f (flow (τ - z 0) z) = 0)
    (par : ∀ w ∈ dom T b, w 0 ∈ Icc τ (z 0) →
      HasDerivAt (fun s => f (flow s w)) (L w (f w)) 0) :
    f z = 0 := by
  let F s := f (flow s z)
  let P s := L (flow s z)
  have hx := r.lt hz
  have hd (s : ℝ) (hs : s ∈ Icc (τ - z 0) 0) : HasDerivAt F (P s (F s)) s := by
    have hmem : flow s z 0 ∈ Icc τ (z 0) := ⟨sub_le_iff_le_add'.mp hs.1,
      add_le_of_nonpos_right hs.2⟩
    have hd0 := par _ (r.back hz hs.2) hmem
    have hd' : HasDerivAt (fun t => f (flow (t - s) (flow s z))) (P s (F s)) s := by
      simpa only [one_smul] using!
        hd0.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      dsimp only [F]
      rw [flow_flow _ hx (shift_lt hx hs.2), sub_add_cancel])
  have hc : ContinuousOn P (Icc (τ - z 0) 0) := fun _ hs =>
    ((hc (r.back hz hs.2)).comp (f := fun t => flow t z)
      (hasDerivAt_flow hx (shift_lt hx hs.2)).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hzero : F 0 = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun s => P s (F s)) (K := C)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (mem_Icc_of_Ico hs)).hasDerivWithinAt) back
      (fun s hs => ((P s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC s (mem_Icc_of_Ico hs)) (norm_nonneg _)))
      0 (right_mem_Icc.mpr (sub_nonpos.mpr ht))
  simpa only [F, flow_zero] using hzero

end Range

/-! ## Parameter elimination -/

structure State [Ctrl] (T b : ℝ) where
  a : V 4 → Frm TAlg
  v : ℝ → V 4
  q : ℝ → V 4
  h : V 4 → TAlg
  geo : Range b
  cd_a : ContDiffOn ℝ 2 a (dom T b)
  q' : ∀ t, t < T → HasDerivAt q (-v t) t
  gen : Generator T b h
  classified : ∀ z ∈ dom T b, ∀ i,
    a z i = connPd Model.K i h z + Model.derA z (q (z 0)) i
  drive : ∀ τ, IsTick τ → OnBeat (dom T b) a v τ

lemma connPd_slice {h : V 4 → TAlg} {t : ℝ} {y : V 3} (hd : DifferentiableAt ℝ h (tx t y))
    (i : Fin 3) :
    connPd spK i (fun y => h (tx t y)) y = connPd Model.K i.succ h (tx t y) := by
  have he : sp (tx 0 y) = sp (tx t y) := by rw [sp_tx, sp_tx]
  rw [connPd, connPd, spK, pd_tx_right hd, Model.K_eq_of_sp_eq he]

namespace State

variable [Ctrl] (s : State T b)

lemma cd_h (hz : z ∈ dom T b) : ContDiffAt ℝ 2 s.h z :=
  s.gen.cd.contDiffAt (isOpen_dom.mem_nhds hz)

lemma dh (hz : z ∈ dom T b) : DifferentiableAt ℝ s.h z :=
  (s.cd_h hz).differentiableAt (by norm_num)

lemma snap_cd (ht : t < T) (y) (hy : y ∈ belt 0.01) : ContDiffAt ℝ 2 (snapshot s.a t) y :=
  cd_snapshot (s.cd_a.contDiffAt (isOpen_dom.mem_nhds (s.geo.belt_mem ht hy)))

lemma slice_cd (ht : t < T) (y) (hy : y ∈ belt 0.01) :
    ContDiffAt ℝ 2 (fun y => s.h (tx t y)) y :=
  (s.cd_h (s.geo.belt_mem ht hy)).comp y (contDiffAt_const.tx contDiffAt_id)

lemma slice_stab (ht : t < T) (y) (hy : y ∈ belt 0.01) :
    (s.h (tx t y)).act (Model.I (tx 0 y)) = 0 := by
  have he : sp (tx 0 y) = sp (tx t y) := by rw [sp_tx, sp_tx]
  rw [Model.I_eq_of_sp_eq he]
  exact s.gen.stab _ (s.geo.belt_mem ht hy)

variable [CtrlExact]

lemma measured (ht : t < T) : Ctrl.measure (snapshot s.a t) = s.q t := by
  refine CtrlExact.measure_eq _ _ _ (s.snap_cd ht) (s.slice_cd ht) (s.slice_stab ht) ?_
  intro y hy i
  have hz := s.geo.belt_mem ht hy
  have he : sp (tx 0 y) = sp (tx t y) := by rw [sp_tx, sp_tx]
  rw [connPd_slice (s.dh hz), Model.derA_eq_of_sp_eq he, snapshot, s.classified _ hz, tx_zero]

lemma q_zero (ht : t < T) : s.q t = 0 := by
  refine ancient_zero ?_ ht
  intro τ hτ u hu hmem
  have hv := (s.drive τ hτ _ (s.geo.anchor_mem hu) hmem).1
  rw [tx_zero, s.measured (hmem.1.trans_lt hu)] at hv
  rw [smul_neg, ← hv]
  exact s.q' _ hu

lemma v_zero (t : ℝ) (ht : t < T) : s.v t = 0 := by
  obtain ⟨τ, hτ, hmem⟩ := exists_tick t
  have hv := (s.drive τ hτ _ (s.geo.anchor_mem ht) hmem).1
  have hp := hmem.1.trans_lt ht
  rwa [tx_zero, s.measured hp, s.q_zero hp, smul_zero] at hv

lemma pure_h (hz : z ∈ dom T b) (i : Fin 4) :
    s.a z i = connPd Model.K i s.h z := by
  rw [s.classified _ hz i, s.q_zero hz.1, map_zero, Pi.zero_apply, add_zero]

end State

/-! ## Gauge reset -/

/-- Transport cancellation for `g + (ramp-1) • λ`, along a single thread. -/
lemma cancel {g f : ℝ → TAlg} (P : TAlg →L[ℝ] TAlg) (t τ : ℝ)
    {g₀ f₀ : TAlg} (hg₀ : g 0 = g₀) (hf₀ : f 0 = f₀)
    (hg : HasDerivAt g (P g₀ + -bump (t - τ) • f₀) 0)
    (hf : HasDerivAt f (P f₀) 0) :
    HasDerivAt (fun u => g u + (ramp (t + u - τ) - 1) • f u)
      (P (g₀ + (ramp (t - τ) - 1) • f₀)) 0 := by
  subst g₀ f₀
  have hr : HasDerivAt (fun u => ramp (t + u - τ)) (bump (t - τ)) 0 := by
    simpa only [mul_one, add_zero] using!
      (ramp_hasDerivAt _).comp (0 : ℝ) (((hasDerivAt_id' 0).const_add t).sub_const τ)
  have hd := hg.add ((hr.sub_const 1).smul hf)
  rw [map_add, map_smul]
  -- reorder cancellation
  convert! hd using 1
  rw [add_zero, neg_smul]
  abel

namespace State

variable [Ctrl] (s : State T b)

/-- Another choice of gauge generator, producing the same a. -/
structure Pure (g : V 4 → TAlg) : Prop where
  diff {z : V 4} : z ∈ dom T b → DifferentiableAt ℝ g z
  eqn {z : V 4} : z ∈ dom T b → ∀ i, connPd Model.K i g z = s.a z i

/-- A time at which some gauge representative vanishes. -/
def Reset (t : ℝ) : Prop :=
  ∃ g, s.Pure g ∧ ∀ z ∈ dom T b, z 0 = t → g z = 0

lemma pure_deriv {g} (hp : s.Pure g) (hz : z ∈ dom T b)
    (hτ : IsTick τ) (ht : z 0 ∈ Icc τ (τ + 32)) :
    HasDerivAt (fun u => g (flow u z))
      (transport z (g z) + feed (z 0 - τ) z (snapshot s.a τ)) 0 := by
  rw [← (s.drive τ hτ _ hz ht).2]
  simp_rw [← hp.eqn hz]
  exact thread_deriv (s.geo.lt hz) (hp.diff hz)

/-- If a gauge representative vanishes on a slice, all spatial components vanish there. -/
lemma space_zero (hr : s.Reset t) (y) (hy : tx t y ∈ dom T b) (i : Fin 3) :
    s.a (tx t y) i.succ = 0 := by
  obtain ⟨g, hp, hzero⟩ := hr
  have he : (fun w => g (tx t w)) =ᶠ[𝓝 y] fun _ => 0 :=
    ((continuous_const.tx continuous_id).continuousAt.eventually
      (show ∀ᶠ z in 𝓝 (tx t y), z ∈ dom T b from isOpen_dom.mem_nhds hy)).mono
      fun _ hw => hzero _ hw rfl
  rw [← hp.eqn hy, ← connPd_slice (hp.diff hy), connPd_congr he, connPd_zero]

variable [CtrlExact]

/-- At any sample pick a gauge representative matching the primitive readout
throughout the core of the measurement belt. -/
lemma anchored (ht : t < T) :
    ∃ g, s.Pure g ∧ ∀ z, z 0 = t → |x z - 1/4| ≤ 0.002 →
      target (snapshot s.a t) (sp z) = g z := by
  obtain ⟨k, hk, he⟩ := CtrlExact.prim_eq _ _
    (s.snap_cd ht) (s.slice_cd ht) (s.slice_stab ht)
    (fun y hy i => by
      have hz := s.geo.belt_mem ht hy
      rw [connPd_slice (s.dh hz)]
      exact s.pure_h hz i.succ)
  have hd {z} (hz : z ∈ dom T b) : DifferentiableAt ℝ k z :=
    (hk.cd hz.2.1 (s.geo.band hz)).differentiableAt (by simp)
  refine ⟨s.h - k, ⟨fun hz => (s.dh hz).sub (hd hz), ?_⟩, ?_⟩
  · intro z hz i
    change connPd Model.K i (fun w => s.h w - k w) z = _
    rw [connPd_sub (s.dh hz) (hd hz), hk.par hz.2.1 (s.geo.band hz), sub_zero, s.pure_h hz]
  · rintro z rfl hx
    have hy : sp z ∈ belt 0.008 := hx.trans (by norm_num)
    rw [target, show 2 - rad (sp z) = x z from rfl, cutoff_one hx, one_smul, he _ hy,
      tx_sp, hk.stationary (sp_tx _ _), Pi.sub_apply]

variable [CtrlLow]

/-- A full period resets the gauge, since backward flow
arrives in the core. -/
lemma reset_end (hτ : IsTick τ) (ht : τ < T) : s.Reset (τ + 32) := by
  obtain ⟨g, hp, hanchor⟩ := s.anchored ht
  let f (w : V 4) := launched (w 0 - τ) w (snapshot s.a τ)
  let G w := g w + (ramp (w 0 - τ) - 1) • f w
  have hpar (w) (hw : w ∈ dom T b) (hb : w 0 ∈ Icc τ (τ + 32)) :
      HasDerivAt (fun u => G (flow u w)) (transport w (G w)) 0 := by
    have hd := s.pure_deriv hp hw hτ hb
    rw [feed_apply] at hd
    exact cancel (g := fun u => g (flow u w)) (f := fun u => f (flow u w))
      (transport w) (w 0) τ (congrArg g (flow_zero w)) (congrArg f (flow_zero w))
      hd (launched_deriv τ (s.geo.wide hw) _)
  have hb (w : V 4) (hw : w 0 = τ) (hx : |x w - 1/4| ≤ 0.002) : G w = 0 := by
    dsimp only [G, f]
    rw [hw, sub_self, ramp_zero zero_le_one, launched_zero, hanchor w hw hx,
      zero_sub, neg_one_smul, add_neg_cancel]
  refine ⟨g, hp, ?_⟩
  intro z hz he
  have ht' : τ ≤ z 0 := he ▸ le_add_of_nonneg_right (by norm_num)
  suffices h : G z = 0 by
    dsimp only [G] at h
    rwa [ramp_one (by linarith only [he]), sub_self, zero_smul, add_zero] at h
  refine s.geo.propagate hz ht' s.geo.transport_cont G ?_
    (fun w hw hh => hpar w hw ⟨hh.1, hh.2.trans he.le⟩)
  refine hb _ (by rw [flow_time, add_sub_cancel]) ?_
  rw [x_flow_of_nonpos (s.geo.lt hz) (sub_nonpos.mpr ht')]
  exact (shift_close
    ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans hz.2.1.le, (s.geo.lt hz).le⟩
    (by linarith only [he])).le.trans (by norm_num)

lemma reset_tick (hτ : IsTick τ) (ht : τ < T) : s.Reset τ :=
  sub_add_cancel τ 32 ▸ s.reset_end hτ.prev ((sub_le_self _ (by norm_num)).trans_lt ht)

/-- In particular, no driver term is now present. -/
lemma feed_zero (hτ : IsTick τ) (ht : τ < T) (r : ℝ) (z : V 4) :
    feed r z (snapshot s.a τ) = 0 := by
  have he : EqOn (snapshot s.a τ) 0 (belt 0.01) := fun y hy =>
    funext fun i => s.space_zero (s.reset_tick hτ ht) y (s.geo.belt_mem ht hy) i
  rw [feed_congr _ _ he, map_zero]

/-- Homogeneous transport after a reset now propagates the zero data. -/
lemma reset_all (ht : t < T) : s.Reset t := by
  obtain ⟨τ, hτ, hb⟩ := exists_tick t
  have ht' := hb.1.trans_lt ht
  obtain ⟨g, hp, hzero⟩ := s.reset_tick hτ ht'
  refine ⟨g, hp, ?_⟩
  rintro z hz rfl
  refine s.geo.propagate hz hb.1 s.geo.transport_cont g
    (hzero _ (s.geo.back hz (sub_nonpos.mpr hb.1)) (by rw [flow_time, add_sub_cancel])) ?_
  intro w hw hh
  have hd := s.pure_deriv hp hw hτ ⟨hh.1, hh.2.trans hb.2⟩
  rwa [s.feed_zero hτ ht', add_zero] at hd

lemma a_zero (hz : z ∈ dom T b) : s.a z = 0 := by
  have hs (i : Fin 3) : s.a z i.succ = 0 := by
    have he : tx (z 0) (sp z) ∈ dom T b := by rwa [tx_sp]
    have hh := s.space_zero (s.reset_all hz.1) _ he i
    rwa [tx_sp] at hh
  have ht : s.a z 0 = 0 := by
    obtain ⟨τ, hτ, hb⟩ := exists_tick (z 0)
    have hd := (s.drive τ hτ z hz hb).2
    rw [s.feed_zero hτ (hb.1.trans_lt hz.1), Fin.sum_univ_succ, X_zero, one_smul] at hd
    simpa only [hs, smul_zero, Finset.sum_const_zero, add_zero] using hd
  exact funext (Fin.cases ht hs)

end State
end Kill

public theorem killAPI [Ctrl] [CtrlLow] [CtrlExact] [Classify] : KillAPI where
  zero {T b a w v} lo hi eqn inner outer drive := by
    obtain ⟨q, hq, h, hg, hc⟩ := Classify.classify lo hi eqn inner outer
    let s : Kill.State T b :=
      ⟨a, v, q, h, ⟨lo, hi⟩, eqn.cd_a.of_le (by norm_num), hq, hg, hc, drive⟩
    have ha : ∀ z ∈ dom T b, a z = 0 := fun _ hz => s.a_zero hz
    have hw := Classify.zero hi eqn ha s.v_zero
    exact fun z hz => ⟨ha z hz, hw z hz, s.v_zero _ hz.1⟩

end Kerr.Gauge
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Gauge.killAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
