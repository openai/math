module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Reef.SafetyLanding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.Sight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Reef

/-!
# Final shield

One more clearance condition for the off-red probes. Reuse that
such probes come from an interior sight. Thus they also have
clearance from the opposite red, as do nearby launches (by the
opposite sheet avoidance for interior sights).
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Rig

open Set Filter Cal SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl SmoothBranching.Geometry Branching.Rig.Flight SmoothBranching.Rig.Flight SmoothBranching.Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

@[expose] public def shield (_φ : Farm) (s : Shell) : Set (V 4) :=
  range (PRS.into true ∘ redAt s.rev)

variable {φ : Farm} {r : ℝ} {s : Shell} {x₀ z₀ : V 4} {p₀ v₀ : V 3}
    {x z w y : Hy (V 4)} {p : Hy (V 3)}

public lemma shield_mem : shield φ s ⊆ X := by
  rintro _ ⟨_, rfl⟩
  exact PRS.into_ne _ _

lemma backtrace {g : Met} (h : Via g X x₀ p₀ z₀ v₀)
    (hx : Near (𝓝 x₀) x) (hp : Near (𝓝 p₀) p) :
    ∃ (z : Hy (V 4)) (v : Hy (V 3)), Near (𝓝 z₀) z ∧ Near (𝓝 v₀) v ∧
      Ev (Via g X x p z v) := by
  obtain ⟨h, c, hc, he⟩ := h
  have hr := h.rev
  have hb := h.lives.back
  rw [he] at hr hb

  let e : Hy Phase := ray g (x 0) (sp x, c • p) (z₀ 0)
  have hs := (hx.apply 0).prodMk (((near_sp hx).prodMk
    ((Near.const c).smul hp)).prodMk (Near.const (z₀ 0)))
  have hd : Near (𝓝 (sp z₀, v₀)) e := by
    rw [← hb]
    exact hs.map hr.lives.cd1.continuousAt
  refine ⟨tx (z₀ 0) e.1, e.2, ?_, hd.snd, ?_⟩
  · simpa only [tx_sp] using near_tx (Near.const (z₀ 0)) hd.fst
  · simp only [Via, tx_zero, sp_tx, Prod.mk.eta]
    filter_upwards [hs (hr.eventually isOpen_X)] with _ h
    exact ⟨h.rev, c, hc, h.lives.back⟩

lemma toll_switch {ν : ℝ} (hn : 0 ≤ ν) (B : ℝ) (hb : 0 ≤ B)
    (hx₀ : x₀ ∈ X) (hx : Near (𝓝 x₀) x) (hz₀ : z₀ ∈ X) (hz : Near (𝓝 z₀) z)
    (q : Hy ℝ) :
    cost B ν z q ≲ toll ν x q := by
  let k (x z : V 4) := 1 + (|x 0 - z 0| + rad x) / rad z
  have kp {x z : V 4} : 0 < k x z :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
      (add_nonneg (abs_nonneg _) (rad_nonneg _)) (rad_nonneg _))
  have hk : Near (𝓝 (k x₀ z₀)) (k x z) :=
    (Near.const 1).add ((((hx.apply 0).sub (hz.apply 0)).abs.add (near_rad hx)).div
      (near_rad hz) (rad_pos_iff.mpr hz₀).ne')

  have hm : B * Real.exp (ν * Real.log (k x z)) ≲ 1 :=
    bounded ((Near.const B).mul ((Near.const ν).mul (hk.log kp.ne')).rexp)
  have he : Ev (cost B ν z q ≤ B * Real.exp (ν * Real.log (k x z)) * toll ν x q) := by
    filter_upwards [hx.open isOpen_X hx₀, hz.open isOpen_X hz₀] with _ hx hz
    have xp := rad_pos_iff.mpr hx
    have zp := rad_pos_iff.mpr hz
    rw [cost, toll, age, age, mul_assoc, ← Real.exp_add, ← mul_add,
      ← Real.log_mul kp.ne' (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hn)) hb
    have hh := abs_sub_le q (x 0) (z 0)
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right hh zp.le)).trans ?_
    unfold k
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  refine (smaller (.of_forall ?_) he).trans ?_
  · intro; unfold cost; positivity
  · simpa only [one_mul] using hm.mul (show toll ν x q ≲ toll ν x q from .refl _)

variable [SiteCore] [HeaderFace] [HeaderWorld]

lemma repeated (hs : Header φ r s) {w : V 4} (hw : w ∈ shield φ s) (i : ℤ) :
    repeatAt s i w ∈ shield φ s := by
  obtain ⟨t, rfl⟩ := hw
  change dy (i*s.p) (PRS.turn true (beacon s.rev t)) ∈ _
  rw [← PRS.turn_dy]
  change PRS.turn true (repeatAt s.rev i (beacon s.rev t)) ∈ _
  rw [beacon_shift hs.rev]
  exact ⟨_,rfl⟩

public lemma Source.shield_margin [BeamAPI] [Geo.SightAPI] [ChangeAPI] {R : Prop}
    (h : Source φ r s x₀ p₀ z₀ v₀)
    (hd : Drift φ r s x₀ p₀ R s x y p (rate φ.θ.S))
    (hw : Ev (w ∈ shield φ s)) (j : Hy ℤ) :
    rad y ≲ toll (rate φ.θ.S) x (y 0) * dist y (repeatAt s j w) := by
  have hs := hd.head
  obtain ⟨B, hb, hc⟩ := Geo.SightAPI.clear (b := false) (u := (z₀, v₀)) hs h.sight h.tube
  have hi : z₀ ∈ inside := inside_117 (h.tube.le.trans
    (hs.farm.rho_lt.le.trans (by norm_num)))
  have ht : Geo.toCart s.g false (z₀, v₀) = (ofI z₀, Real.exp (z₀ 0) • v₀) := by
    change (ofI z₀, (atlas .i).push s.i z₀ v₀) = _
    rw [(inside_at hs.porch.live hi).push_dilation (inside_dilation hi), Real.exp_neg, inv_inv]
  rw [ht] at hc
  obtain ⟨z, v, hz, hv, he⟩ := backtrace (show Via (met s.g) X x₀ p₀ (ofI z₀) _ from
    ⟨h.via.1.mono Sector.stage_subset, h.via.2⟩) hd.start hd.dir
  have him : Ev (rad y ≤ cost B (rate φ.θ.S) z (y 0) * dist y (repeatAt s j w)) := by
    filter_upwards [(hz.prodMk hv).mem hc, he, hd.hit, hw] with _ hc he hy hw
    have hp : (Geo.atQ s.g (z,v) (y 0)).1 = y := by

      change tx (y 0) (ray (met s.g) (z 0) (sp z, v) (y 0)).1 = y
      rw [(he.reach hy).pos, tx_sp]
    obtain ⟨t, hwt⟩ := repeated hs hw j
    rw [← hwt]
    have ha := hc.away (y 0) _ (red_gap hs.rev t).le
    rwa [hp] at ha
  exact (smaller (.of_forall (rad_nonneg _)) him).trans
    ((toll_switch hd.nonneg B (zero_le_one.trans hb) hd.scout.early.1 hd.start
      (ofI_ne _) hz (y 0)).mul (.refl _))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Reef
