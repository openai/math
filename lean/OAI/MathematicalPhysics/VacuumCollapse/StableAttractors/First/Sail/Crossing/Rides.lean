module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Sticks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.RigAPI
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare

/-!
# Averaging on rays

Verifying the `Sails` criterion, using a rig to cancel errors on
very short segments (sticks). Crucially this also works along
bounded tangents.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing

set_option autoImplicit false

open scoped Dominance

open Set Cyl Ray FloatPath Sticks
open scoped Accelerate FastAdditive

namespace Valid

variable {g : Met} {l : Leg} {c : Corr} {r : ℝ}
variable (h : Valid g l) (hc : Corr.Regular 2 c)
include h hc

/-- Commuting time and variation. The source in the corrected
variational equation is precisely the derivative of `lag`. -/
lemma tangent_deriv {m : Met} (hm : Regular m) (w : Port) (hr : r ∈ l.J) :
    HasDerivAt (tangent g c l w)
      (lin m r (corrected g c l r) (tangent g c l w r) +
        fderiv ℝ (lag m g c) (r, route g l r) (0, vary g l w r)) r := by
  let p := (r, route g l r)
  let v : Port := (1, drhs g r p.2)
  let δ : Port := (0, vary g l w r)
  let F := Corr.act c
  have d := h.act_reg hc hr
  have d₂ := (d.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  -- Differentiate lag along δ. Variations of the full ray velocity
  -- and of the time + corrected position are respectively actual and corr.
  have actual := (Moves.const p δ (1 : ℝ)).pair
    (Moves.of_diff ((h.field hr).differentiableAt one_ne_zero))
  have corr := (Moves.id p δ).fst.pair (Moves.of_diff (d.differentiableAt (by decide)))
  have ne := disc_act (r := r) (h.route_mem hr) hc
  have dg := drhs_reg (k := 1) (hm _ (disc_mem (r := r) ne)) (disc_ne ne)
  have hl := ((Moves.of_diff d₂).clm_apply actual).sub
    (corr.trans (.of_diff (dg.differentiableAt one_ne_zero)))
  have hl' : fderiv ℝ (lag m g c) p δ =
      (fderiv ℝ F p (0, lin g r p.2 δ.2) +
        fderiv ℝ (fderiv ℝ F) p δ v) -
      lin m r (corrected g c l r) (tangent g c l w r) :=
    hl.velocity
  -- Now swap to get a time derivative of the variation.
  have sym : IsSymmSndFDerivAt ℝ F p := d.isSymmSndFDerivAt (by simp)
  rw [hl', add_sub_cancel, sym δ v]
  have dp : HasDerivAt (fun t => (t, route g l t)) v r :=
    (hasDerivAt_id r).prodMk (h.route_deriv hr)
  have dz : HasDerivAt (fun t => ((0 : ℝ), vary g l w t)) (0, lin g r p.2 δ.2) r :=
    (hasDerivAt_const r (0 : ℝ)).prodMk (h.vary_deriv w hr)
  exact (((Moves.of_deriv dp).trans (.of_diff d₂)).clm_apply (Moves.of_deriv dz)).to_deriv

end Valid

attribute [local instance] Run.curr

variable [Run]

/-! ## Turning short segments into rides

Bounded corrected variation implies bounded raw variation. The horizontal
velocity and the horizontal raw variation have bounded derivatives. Mean
value estimates give the shape required by `Ride` over `spanTime`. This
application is also why we chose a fixed-end variation in the path test:
it makes vertical lifting applicable at each time.
-/

lemma pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : ℋ E} {y : ℋ F} (hx : Bound x) (hy : Bound y) : Bound (x, y) := by
  dominance only [hx, hy]

variable [Cut] [Stage] [Cylinder] {c : ℋ Corr} {l : ℋ Leg}

namespace Along

def Small (l : ℋ Leg) (c : ℋ Corr) (w : ℋ Port) :=
  Ev (∀ r ∈ l.J, ‖tangent hull c l w r‖ ≤ 1)

def z (l : ℋ Leg) : ℋ (ℝ → Port) := fun r => (r, route hull l r)
def v (l : ℋ Leg) (w : ℋ Port) : ℋ (ℝ → Port) := fun r => (0, vary hull l w r)

lemma small_trivial : Small l c 0 := by
  unfold Small
  evt []
  intro r _
  have := tangent_smul (g := hull) (c := c) (l := l) (r := r) 0 0
  rw [zero_smul, zero_smul] at this
  simp [this]

variable {x r : ℋ ℝ} {w : ℋ Port}
variable (hc : Rig c) (h : Ev (Valid hull l))
include hc h

lemma point (hr : Ev (r ∈ l.J)) : RigAt c (z l r) :=
  hc.point
    (by evt [h, hr]; exact (h.route_mem hr).1)
    (by evt [h, hr]; exact (h.route_mem hr).2)

lemma var_bd (hw : Small l c w) (hr : Ev (r ∈ l.J)) : Bound (vary hull l w r) := by
  apply (point hc h hr).lift
  · evt [h, hr]
    exact h.vary_proj _ hr
  · apply Scale.Bd.of_le
    unfold Small at hw
    evt [hw, hr]
    rw [Real.rpow_zero]
    exact hw _ hr

lemma v_bd (hw : Small l c w) (hr : Ev (r ∈ l.J)) : Bound (v l w r) :=
  pair (bounded 0) (var_bd hc h hw hr)

variable (hx : Ev (Icc x (x + spanTime) ⊆ l.J))
include hx

lemma ride (hw : Small l c w) :
    ∃ r : Ride,
      Ev (∀ t, board (z l (stick x t)) = r.z t) ∧
      Ev (∀ t, board (v l w (stick x t)) = r.v t) := by
  suffices Passes x (route hull l) (fun r => drhs hull r (route hull l r)) (vary hull l w)
    from this.ride
  have sub {r : ℋ ℝ} (hr : Here x r) : Ev (r ∈ l.J) :=
    (Ev.and_iff.mpr ⟨hx, hr⟩).mono fun h => h.1 h.2
  refine ⟨?_, ?_, ?_, fun _ hr => var_bd hc h hw (sub hr), ?_⟩
  · evt [hx, h]
    exact fun _ hr => (h.route_mem (hx hr)).symm
  · intro r hr
    refine ⟨?_, (point hc h (sub hr)).speed⟩
    evt [h, sub hr] with h e
    exact h.route_deriv e
  · intro r hr
    have p := point hc h (sub hr)
    refine ⟨_, ?_, p.accel (pair (bounded 1) p.speed)⟩
    evt [h, sub hr] with h e
    have d : DifferentiableAt ℝ (fun p : Port => (drhs hull p.1 p.2).1) (z l r) :=
      ((h.field e).differentiableAt one_ne_zero).fst
    exact d.hasFDerivAt.comp_hasDerivAt r (f := z l)
      ((hasDerivAt_id r).prodMk (h.route_deriv e))
  · intro r hr
    refine ⟨_, ?_, (point hc h (sub hr)).accel (v_bd hc h hw (sub hr))⟩
    evt [h, sub hr] with h e
    have eq : fderiv ℝ (fun p : Port => (drhs hull p.1 p.2).1) (z l r) (v l w r) =
        (lin hull r (route hull l r) (vary hull l w r)).1 :=
      (Moves.of_diff ((h.field e).differentiableAt one_ne_zero)).fst.velocity
    rw [eq]
    exact (h.vary_deriv _ e).fst

end Along

open Crossing.Along

/-- Also used separately on the marked orbit, to extract high-curvature flashes. -/
public theorem valid_ride {x : ℋ ℝ} (h : Ev (Valid hull l))
    (hx : Ev (Icc x (x + spanTime) ⊆ l.J)) :
    ∃ r : Ride,
      Ev (∀ t, event (stick x t) (route hull l (stick x t)) = (r.z t).1) := by
  obtain ⟨c, hc⟩ := rig_exists
  obtain ⟨r, hr, -⟩ := ride hc h hx small_trivial
  refine ⟨r, ?_⟩
  evt [hr]
  exact fun t => congrArg Prod.fst (hr t)

/-! ## The tests -/

lemma base_regular : Ev (Regular base) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  have d := (base_sym (hx.mono fun h => (show rad _ ≤ 1 from h).trans (by norm_num))).uc
  have t := (base_temp hx).mem
  evt [d 2 le_top, t, base_symm] with d t s
  exact TemporalAt.of_symm d t (Filter.Eventually.of_forall s)

section
variable (hc : Rig c)
include hc

lemma corr2 : Ev (Corr.Regular 2 c) :=
  hc.regular.mono fun h => h.of_le (by
    exact_mod_cast show 2 ≤ 10 * Cut.M by have := Cut.hM; omega)

variable (h : Ev (Valid hull l)) (len : Ev (|l.b - l.a| ≤ bank))
include h len

lemma test : Ev (Test base hull c l bank⁻¹) := by
  simp only [test_iff, Ev.and_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine floats (e := fun r => rate hull r (route hull l r) - rate base r (route hull l r)) len ?_
      (fun _ hr => (point hc h hr).redshift) ?_
    · evt [h]
      intro r hr
      rw [add_sub_cancel]
      exact (h.log_deriv hr).hasDerivWithinAt
    · intro _ x hx
      obtain ⟨r, rz, rv⟩ := ride hc h hx small_trivial
      let := r
      exact (hc.ride rz rv).redshift
  · refine Ev.imp_iff.mpr fun hn => ?_
    refine floats (e := fun r => spin hull r (route hull l r) - spin base r (route hull l r)) len ?_
      (fun _ hr => (point hc h hr).spin (by evt [hr, hn]; exact hn _ hr)) ?_
    · evt [h, hn]
      intro r hr
      rw [add_sub_cancel]
      exact h.turn_deriv hn hr
    · intro _ x hx
      obtain ⟨r, rz, rv⟩ := ride hc h hx small_trivial
      let := r
      apply (hc.ride rz rv).spin
      evt [hn, hx]
      exact fun t => hn _ (hx (stick_mem x t))
  · refine Ev.forall_imp.mpr fun w hw => ?_
    refine floats (e := fun r => fderiv ℝ (lag base hull c) (z l r) (v l w r)) len ?_
      (fun _ hr => (point hc h hr).linear (v_bd hc h hw hr)) ?_
    · evt [corr2 hc, base_regular, h] with reg rg h
      exact fun _ hr => (h.tangent_deriv reg rg w hr).hasDerivWithinAt
    · intro _ x hx
      obtain ⟨r, rz, rv⟩ := ride hc h hx hw
      let := r
      exact (hc.ride rz rv).linear

end

omit [Cut] [Stage] [Cylinder] in
lemma tiny_dist {E : Type} [NormedAddCommGroup E] {x y : ℋ E}
    (h : Tiny (x - y)) : Ev (dist x y ≤ bank⁻¹) := by
  simp only [dist_eq_norm]
  dominance only [h, N_bank, Ev.all bank_pos]

/-- At high frequencies we pass the tests at bank tolerance. -/
public theorem sails (hc : Rig c) : Ev (Sails base hull c bank) := by
  simp only [sails_iff, Ev.and_iff]
  refine ⟨base_regular, corr2 hc, ?_, ?_, ?_⟩
  · exact Ev.forall_imp.mpr fun _ hx => tiny_dist (jump_tiny
      (hx.mono fun h => (show rad _ ≤ 1 from h).trans (by norm_num)))
  · refine Ev.forall_iff.mpr fun r => Ev.forall_imp.mpr fun z hz => ?_
    have pt : RigAt c (r, z) := hc.point (hz.mono fun h => h.1) (hz.mono fun h => h.2)
    simp only [sounding_iff, Ev.and_iff]
    refine ⟨tiny_dist pt.pos, tiny_dist pt.push, Ev.forall_imp.mpr fun v hv =>
      tiny_dist (pt.vertical ?_)⟩
    dominance only [hv, N_bank]
  · exact Ev.forall_imp.mpr fun _ h => Ev.imp_iff.mpr (test hc h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing
