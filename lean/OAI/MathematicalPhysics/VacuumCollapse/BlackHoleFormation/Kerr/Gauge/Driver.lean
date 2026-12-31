module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Policy
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.FeedLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeBeltTube
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Regular
import Mathlib.Topology.NhdsSet

/-!
# Driver construction

The policy gives a delayed smooth feedback through admissible tubes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Gauge
open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

namespace Policy
open SmoothBranching

/-! ## Causality -/

variable {u : Tube} {T : ℝ} {f g : V 4 → Raw}

lemma past_good (hu : u.Good T) {t : ℝ} (ht : t ∈ Icc 0 (T-1/2)) :
    u.Good (T-1/2) :=
  hu.mono ⟨ht.1.trans ht.2, sub_le_self _ (by norm_num)⟩

section

variable (hu : u.Good T) (agree : EqOn f g (u.dom (T-1/2)))
include hu agree

lemma sample_causal {t : ℝ} (ht : t ∈ Icc 0 (T-1/2)) (p : V 4) :
    EqOn (sample f t p) (sample g t p) (belt 0.01) := by
  intro y hy
  funext i
  dsimp only [sample, snapshot]
  rw [agree ((past_good hu ht).belt_dom ht hy)]

variable [Ctrl] [CtrlLow] (p₀ : V 4)

lemma curve_causal {t : ℝ} (ht : t ∈ Icc 0 T) :
    curve p₀ f =ᶠ[𝓝 t] curve p₀ g := by
  refine interpolate_congr _ _ _ ht.1 ?_
  intro v hl hh
  funext p
  exact (CtrlLow.congr
    (sample_causal hu agree ⟨hl, hh.trans (sub_le_sub_right ht.2 _)⟩ p)).1

lemma kick_causal {z : V 4} (ht : z 0 ∈ Icc 0 T) :
    kick p₀ f =ᶠ[𝓝 z] kick p₀ g := by
  let i := current (z 0)
  have hi : z 0 ∈ Icc (tick i) (tick i + 32) := period_current ht.1
  rcases lt_or_ge (z 0 - 1/2) (tick i) with h|h
  · exact (kick_fresh _ _ i hi h).trans (kick_fresh _ _ i hi h).symm
  refine (kick_ev _ _ i hi).trans (EventuallyEq.trans ?_ (kick_ev _ _ i hi).symm)
  have hs : EqOn (snap p₀ f (tick i)) (snap p₀ g (tick i)) (belt 0.01) := by
    have ht' : tick i ∈ Icc 0 T := ⟨tick_nonneg _, hi.1.trans ht.2⟩
    rw [snap, snap, (curve_causal hu agree p₀ ht').self_of_nhds]
    exact sample_causal hu agree ⟨ht'.1, h.trans (sub_le_sub_right ht.2 _)⟩ _
  exact Eventually.of_forall fun _ => feed_congr _ _ hs

lemma drive_causal :
    drive p₀ f =ᶠ[𝓝ˢ (u.dom T)] drive p₀ g := by
  refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (curve_causal hu agree p₀ hz.1), kick_causal hu agree p₀ hz.1] with y hc hk
  rw [drive, drive, hc, hk]

end

/-! ## Background term -/

section
variable {z : V 4}

lemma background_cd (hz : x z ∈ Model.band) {q : V 4 → V 4}
    (hq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (fun y => background (q y) y) z := by
  have hpc := clip_cd.contDiffAt.comp z hq
  exact ((Model.contDiffAt_raw_joint (clip_small (q z)) hz).comp (f := fun y => (clip (q y), y))
    z (hpc.prodMk contDiffAt_id)).snd.fst

variable [Model.Solution]

lemma background_par (p : V 4) (hz : x z ∈ Model.band) (i : Fin 4) :
    pd i Model.I z + (background p z i).act (Model.I z) = 0 :=
  congrArg (fun r : Res => r.E i) (Model.Solution.unsplit (clip_small p) hz)

lemma background_par_X (p : V 4) (hz : x z ∈ Model.band) :
    fderiv ℝ Model.I z (X z) + (∑ i, X z i • background p z i).act (Model.I z) = 0 := by
  let L : TAlg →ₗ[ℝ] Tcr := (Lin.tAct₁ (Model.I z)).mk' _
  change _ + L _ = 0
  rw [fderiv_apply_eq_sum_pd, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : pd i Model.I z + L (background p z i) = 0 := background_par p hz i
  rw [map_smul, ← smul_add, h, smul_zero]

end

/-! ## Feedback smoothness and tractor compatibility -/

abbrev Wide (z : V 4) := x z ∈ Icc (-0.05) 0.8

lemma wide_near (hu : u.Good T) {z} (hz : z ∈ u.dom T) : ∀ᶠ y in 𝓝 z, Wide y :=
  continuous_x.continuousAt.eventually <| Icc_mem_nhds
    ((by norm_num : (-0.05:ℝ) < 0).trans (hu.x_pos hz))
    ((hz.2.2.trans hu.inner.2).trans_lt (by norm_num))

lemma Wide.band {z} (h : Wide z) : x z ∈ Model.band :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans_lt (by norm_num)⟩

lemma Wide.lt {z} (h : Wide z) : x z < 2 := h.2.trans_lt (by norm_num)

variable [Ctrl] [CtrlLow]

lemma feed_act (s : ℝ) {z : V 4} (h : Wide z) (α : Snapshot) :
    (feed s z α).act (Model.I z) = 0 := by
  rcases le_total s 0 with hs|hs
  · rw [feed_zero_time (.inl (hs.trans zero_le_one)), Lin.tAct₁_zero]
  have ht : (target α (sp (flow (-s) z))).act (Model.I (flow (-s) z)) = 0 := by
    rw [target, Lin.tAct₁_smul, CtrlLow.prim_act, smul_zero]
  rw [feed_apply, Lin.tAct₁_smul, launched, CtrlLow.carry_act hs h ht, smul_zero]

variable (p₀ : V 4)

lemma kick_compat (hu : u.Good T) (hf : Local.Smooth (u.dom (T - 1/2)) f)
    {z : V 4} (hz : z ∈ u.dom T) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (kick p₀ f) y ∧ (kick p₀ f y).act (Model.I y) = 0 := by
  let i := current (z 0)
  have hi : z 0 ∈ Icc (tick i) (tick i + 32) := period_current hz.1.1
  rcases lt_or_ge (z 0 - 1/2) (tick i) with h|h
  · filter_upwards [(kick_fresh p₀ f i hi h).eventuallyEq_nhds] with y he
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,
      (congrArg (fun a => TAlg.act a (Model.I y)) he.self_of_nhds).trans (Lin.tAct₁_zero _)⟩
  have ht : tick i ∈ Icc 0 (T - 1/2) :=
    ⟨tick_nonneg _, h.trans (sub_le_sub_right hz.1.2 _)⟩
  have hs : ∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ (snap p₀ f (tick i)) y := by
    intro y hy
    have hu' := past_good hu ht
    have hd := hu'.belt_dom ht hy
    have hc : ContDiffAt ℝ ∞ f (tx (tick i) y) := subset_of_mem_nhdsSet hf hd
    have hw := (wide_near hu' hd).self_of_nhds
    exact cd_snapshot (hc.snd.fst.sub (background_cd hw.band contDiffAt_const))
  filter_upwards [wide_near hu hz, (kick_ev p₀ f i hi).eventuallyEq_nhds] with y hw he
  refine ⟨(cd_feed _ hw.lt hs).congr_of_eventuallyEq he, ?_⟩
  rw [he.self_of_nhds, feed_act _ hw]

variable [Model.Solution]

lemma feedback (hu : u.Good T) :
    Local.Feedback Model.I (drive p₀) (1/2) u T where
  compatible f hf := by
    refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
    filter_upwards [wide_near hu hz, kick_compat p₀ hu hf hz] with y hw hk
    have hb := background_cd hw.band ((curve_cd p₀ f).contDiffAt.comp y
      (contDiff_apply ℝ ℝ 0).contDiffAt)
    constructor
    · refine ContDiffAt.add (ContDiffAt.sum fun i _ => ?_) hk.1
      exact (contDiffAt_pi.mp (contDiffAt_X hw.lt) i).smul (contDiffAt_pi.mp hb i)
    · rw [drive, Lin.tAct₁_add, hk.2, add_zero, background_par_X _ hw.band]
  causal _ _ _ _ agree := drive_causal hu (fun _ hz => subset_of_mem_nhdsSet agree hz) p₀

end Policy

open Policy

/-- Construct the requested device as the calendar policy. -/
public theorem driverAPI [Model.Solution] [Ctrl] [CtrlLow] : DriverAPI where
  existsDevice p₀ hp :=
    ⟨⟨drive p₀, curve p₀⟩, {
      feedback := fun _ _ => feedback p₀
      start := fun _ _ => curve_start _ _
      smooth := curve_cd _
      drive_start := fun _ _ => drive_start _ _ hp
      more := fun f _ _ hdrive hsmall i z hz ht =>
        play p₀ f i ht
          (hsmall _ ⟨tick_nonneg _, ht.1.trans hz.1.2⟩)
          (hsmall _ hz.1)
          (eventually_nhdsSet_iff_forall.mp hdrive z hz)
    }⟩

end Kerr.Gauge
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Gauge.driverAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
