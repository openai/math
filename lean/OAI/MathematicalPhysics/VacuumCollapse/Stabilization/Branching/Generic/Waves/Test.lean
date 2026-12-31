module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Certify
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Model
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Test

open scoped Names

open_stabilization_methods

/-!
# Background for probes on a station

For the wave-equation calculations (single probes or mixing): background
state and coefficients are smooth through the wedge, periodic. Their first
variations along voice winds are likewise smooth, linear and twisted.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg EAlg.Reduced Branching.Stab SmoothBranching.Stab Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

variable {θ : Turf}

structure Background (s : Show θ) (M : Mold) : Prop where
  /-- Good on the cap. -/
  good {x : V 4} (hx : x ∈ M.cap 2) : Reduced.Good (s.u.uncurry x)
  /-- The state is smooth through the wedge. -/
  smooth {x : V 4} (hx : x ∈ M.D s.view 2 2) : ContDiffAt ℝ ∞ (state s.toTake) x
  echo : Function.Periodic (state s.toTake) (tx s.P 0)

structure EchoVariation (s : Show θ) (M : Mold) (z : ℂ) (o : Cx (Song θ)) : Prop where
  smooth (w : ℂ) {x : V 4} (hx : x ∈ M.D s.view 2 2) :
    ContDiffAt ℝ ∞ (dstate s.toTake (o w)) x
  twist (w x) (k : ℤ) :
    dstate s.toTake (o w) (x + tx (k * s.P) 0) = dstate s.toTake (o (w * z ^ k)) x
  linear : IsLinearMap ℝ (fun w => dstate s.toTake (o w))

lemma l_eq (τ : Take θ) (x : V 4) : l τ x = Reduced.form.lin (state τ x) := rfl

variable {s : Show θ} {M : Mold} {z : ℂ} {o : Cx (Song θ)}

namespace Background

variable (b : Background s M)
include b

lemma good_state {x} (hx : x ∈ M.cap 2) :
    Reduced.Good (state s.toTake x).2.1.1 := by
  rw [state_eq]; exact b.good hx

lemma echo_shift (k : ℤ) :
    Function.Periodic (state s.toTake) (tx (k * s.P) 0) := by
  have eq := tx_smul s.P (0 : V 3) (k : ℝ)
  rw [smul_zero, Int.cast_smul_eq_zsmul] at eq
  rw [eq]
  exact b.echo.zsmul k

lemma smooth_l {x} (hx : x ∈ M.D s.view 2 2) :
    ContDiffAt ℝ ∞ (l s.toTake) x :=
  (lin_cd (b.good_state ((M.mem_D ..).mp hx).1)).comp x (b.smooth hx)

lemma echo_l (k : ℤ) :
    Function.Periodic (l s.toTake) (tx (k * s.P) 0) :=
  (b.echo_shift k).comp _

end Background

namespace EchoVariation

variable (v : EchoVariation s M z o)
include v

lemma smooth_dl (b : Background s M) (w : ℂ) {x} (hx : x ∈ M.D s.view 2 2) :
    ContDiffAt ℝ ∞ (dl s.toTake (o w)) x := by
  have cd := lin_cd (b.good_state ((M.mem_D ..).mp hx).1)
  exact ((cd.fderiv_right (by decide)).comp x (b.smooth hx)).clm_apply (v.smooth w hx)

lemma twist_dl (b : Background s M) (w x) (k : ℤ) :
    dl s.toTake (o w) (x + tx (k * s.P) 0) = dl s.toTake (o (w * z ^ k)) x := by
  rw [dl, dl, b.echo_shift k x, v.twist]

lemma linear_dl : IsLinearMap ℝ (fun w => dl s.toTake (o w)) := by
  constructor
  · intro u w; ext1 x; rw [dl, v.linear.map_add, Pi.add_apply, map_add]; rfl
  · intro r u; ext1 x; rw [dl, v.linear.map_smul, Pi.smul_apply, map_smul]; rfl

end EchoVariation

/-! ## Verification -/

variable {τ : Take θ}

lemma dstate_eq (τ : Take θ) (o : Song θ) (x : V 4) :
    dstate τ o x = ((τ.scene.denv τ.u o.u) (x 0) (sp x), o.u.j2 (x 0) (sp x)) := by
  unfold dstate Ground.j2 Ground.j1
  rw [tx_sp]
  rfl

section
variable [Cusp.Engine]

lemma echo_state (h : τ.Basic) : Function.Periodic (state τ) (tx τ.P 0) := by
  intro x
  unfold state Ground.uncurry
  rw [sp_add, sp_tx, add_zero]
  exact congrFun (h.studio.periodic.state Ha.orthodox h.period (x 0)) _

lemma shift_dstate (h : τ.Basic) (p : Song θ) (x : V 4) (k : ℤ) :
    dstate τ p (x + tx (k * τ.P) 0) = dstate τ (Song.shift τ.P k p) x := by
  rw [dstate_eq, dstate_eq, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero,
    Ha.j2_shift]
  unfold Ha.Scene.denv
  rw [h.studio.periodic.denv_shift, show (fun r => τ.u (r + k * τ.P)) = τ.u from
    funext (Ha.period_add _ h.period k)]
  rfl

end

lemma shift_wind [Tracks] {p : Cx Page} (hz : z ≠ 0) (ho : τ.Wind z p o)
    (k : ℤ) (w : ℂ) : Song.shift τ.P k (o w) = o (w * z ^ k) := by
  rw [← Cx.map_apply, Song.shift_echo hz ho.2.1, Cx.smul_apply]

lemma dstate_smul (r : ℝ) (p : Song θ) : dstate τ (r • p) = r • dstate τ p := by
  funext x
  rw [dstate_eq, Pi.smul_apply, dstate_eq]
  change (_, (r • p.u).j2 _ _) = _
  rw [Ha.j2_smul_at]
  unfold Ha.Scene.denv
  change (Ha.orthodox.denv _ _ (r • p.u) _ _, _) = _
  rw [Ha.Doctrine.denv_smul]
  rfl

section
variable [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI]

lemma background (h : Vocal s s.toTake M) : Background s M where
  good {x} hx := h.base_on.studio.good _ _ (h.built.inside _ (le_of_lt hx)).le
  echo := echo_state h.base_on.toBasic
  smooth {x} hx := by
    have hu := h.sounds.away.std_contDiffAt hx
    rw [funext (state_eq _)]
    refine ContDiffAt.prodMk ?_ (j2_cd hu (by decide))
    exact contDiffAt_infty.mpr (fun k => ev_const.mp (h.env x (.of_forall trivial) k).cd)

lemma smooth_dstate (h : Vocal s s.toTake M) {p : Song θ}
    {B : Budget} {A : Hy (ℝ → ℝ)} (hp : WInput B s.toTake M.lo p A)
    {x} (hx : x ∈ M.D s.view 2 2) :
    ContDiffAt ℝ ∞ (dstate s.toTake p) x :=
  ContDiffAt.prodMk (contDiffAt_infty.mpr
    (fun k => ev_const.mp (h.denv hp x (.of_forall trivial) k).cd))
      (j2_cd ((h.sounds_song hp).away.std_contDiffAt hx) (by decide))

end

variable [Cusp.Engine]

open Branching.Ha SmoothBranching.Ha in
lemma dstate_add (h : τ.Basic) {p q : Song θ}
    (hp : p.u.Class 2 univ) (hq : q.u.Class 2 univ) :
    dstate τ (p + q) = dstate τ p + dstate τ q := by
  have shape : Shape ⊤ τ.scene :=
    ⟨⟨h.studio.setup.smooth, h.studio.paint⟩, h.studio.timed, h.studio.setup.periodic.span_pos⟩
  have listen : orthodox.ListenOK τ.scene τ.u (τ.scene.region univ) := by
    refine ⟨Scene.oneNear _ (h.smooth.of_le (by
      have := largeS h.valid; unfold Turf.xt; omega)), ?_⟩
    intro x hx
    have small : rad (sp x) < 0.120 :=
      hx.1.elim (fun e => h.studio.setup.supp (.inl e)) (fun e => h.studio.recv e)
    exact C_cd contDiffAt_id (h.studio.good _ _ (small.le.trans (by norm_num)))
  have add := (listen.feed (shape.of_le le_top).smooth).denv_add shape Listens.univ
      (Scene.oneNear _ (hp.of_le (by decide)))
      (Scene.oneNear _ (hq.of_le (by decide)))
  funext x
  rw [dstate_eq, Pi.add_apply, dstate_eq, dstate_eq]
  exact Prod.ext (congrFun (add (mem_univ _)) _)
    (j2_add_at (hp _ (mem_univ _) _) (hq _ (mem_univ _) _))

variable [Tracks] [LawAPI]

lemma dstate_linear (h : τ.Basic) (ho : ∀ w, τ.Flows (o w)) :
    IsLinearMap ℝ (fun w => dstate τ (o w)) := by
  have hu (w) : (o w).u.Class 2 univ :=
    ((ho w).tune h).smooth.of_le (by have := largeS h.valid; unfold Turf.xt; omega)
  constructor
  · intro u w
    rw [map_add, dstate_add h (hu u) (hu w)]
  · intro r u
    rw [map_smul, dstate_smul]

variable [Gear.Climate] [RegularityAPI]

lemma echoVariation {c} (h : Vocal s s.toTake M) (hm : Packet.Music s M c) (i) :
    EchoVariation s M (c.voice i).z ((c.voice i).song s.toTake) := by
  have hz : (c.voice i).z ≠ 0 :=
    norm_pos_iff.mp (by rw [(hm.ok i).rate]; exact Real.exp_pos _)
  have hb := h.base_on.toBasic
  exact {
    smooth := fun w _ hx => smooth_dstate h (hm.input i w) hx
    twist := fun w x k => by rw [shift_dstate hb, shift_wind hz (hm.plays i)]
    linear := dstate_linear hb (fun w => ((hm.plays i).2.2 w).1)
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Test
