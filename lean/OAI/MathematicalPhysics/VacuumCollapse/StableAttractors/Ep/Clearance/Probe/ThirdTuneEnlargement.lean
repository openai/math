module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe.ThirdTuneEmulsion

/-!
# Grid shooting

We finish the probe geometry by verifying the strategy behind
`Request`. First use any probe cast as a nominal reference, trace
the central ray to launch and perturb there by the grid step
(`draw`); then trace this to the detector. This desired direction is
close enough that in fact we asked for it in seating the detector,
and the seat is closer to it by one additional power of the cluster
size. Trace this comparison back to launch and take the scaling
quotient. Both comparisons are stable in comoving coordinates; and
the switch from nominal to actual does not affect these scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe

set_option autoImplicit false

noncomputable section
open scoped Dominance

open Ray Wedge Kit Gauge Set Target PhotoRay
open scoped Accelerate

local infix:50 " ≲ " => ordinary.Dom
open Ep renaming gateTime → u
open Target renaming launch → t₀

local notation "ε" => cluster ^ 2
local notation "ε'" => cluster ^ 3

variable [Epoch]

lemma small : Cv ε 0 := by simpa using cluster_cv.pow 2
lemma finer : ε' ≲ ε := by dominance only [cluster_cv.dom]

lemma step_gap : ¬ cluster ≲ ε := by
  intro h
  exact cv_zero_iff.mp cluster_cv (by dominance only [h, cluster_mag])

namespace Rack
open scoped EvRW VDom

variable (p : Rack) (P : ℋ Fifth.Probe)
include p

/-! ## Coarse comparison and central path

The fallback in `Request` gives a first bound: whatever the
request turned out to be, the nominal probe is seated within
the coarse tolerance of the central seed.

Trace back to launch; we can perturb the probe cast in this
tolerance (`perturb`, `back`, used later also on the return
trip and with the finer tolerance). Thus the central path
is well controlled.
-/

lemma seating : (film P).z - probeRequest P ≲ ε' := by
  obtain ⟨_, _, g⟩ := p.seated.specs
  have h : Ev (dist (film P).z (probeRequest P) ≤ ε') := g.mono fun a => a.request P
  vdom [h]

lemma reference_seed : ordinary.Mates ε Target.seed (film P).z := by
  have r : probeRequest P - Target.seed ≲ ε := (probe_request p.flat_room.tube.fan P).2
  exact .of_left (by dominance only) (by vdom [p.seating P, finer, r]) small.dom

section

variable [Ladder] {P} {s t : ℋ ℝ} {Y : ℋ (Phase 3)}

lemma perturb (hs : Framed P s) (ht : Framed P t) {r : ℋ ℝ} (hr : r ≲ ε)
    (hy : Y - phase P s ≲ r) :
    Ev (Flows (refFilm u) 0 s t Y) ∧ ordinary.Mates r (refPath u s Y t) (phase P t) := by
  have hs' : ¬ cluster ≲ r := fun h => step_gap (h.trans hr)
  obtain ⟨a, b⟩ := (p.strip hs ht).continue_strip p.toBooth hs' cluster_cv hy
  exact ⟨a.flows, .of_right (p.phase_window ht).top
    (by vdom [b, p.restart P s t]) (hr.trans small.dom)⟩

lemma back {r : ℋ ℝ} (hr : r ≲ ε)
    (hy : ordinary.Mates r Y (film P).z)
    {Z : ℋ (Phase 3)} (hz : Ev (refPath u u (model.read u u Y) t₀ = Z)) :
    ordinary.Mates r Z (phase P t₀) := by
  have gap : model.read u u Y - phase P u ≲ r := by
    simp only [phase_gate]
    exact (p.self_pair.read u hy).diff
  evrw [← hz]
  exact (p.perturb (p.gate_frame P) (p.launch_frame P) hr gap).2

variable (P)

lemma central : ordinary.Mates ε Target.sample (phase P t₀) := by
  apply p.back .refl (p.reference_seed P)
  have h : Ev (freq Target.seed = 1) := Ev.all fun {_} => p.flat_room.tube.fan
  exact (p.sample_solve h t₀).mono fun b => b.2.symm

end

/-! ## Test screen

The test variables (`testInv`) amount to a fixed dilation
followed by a projection (`screen`, ignoring momentum
scale). From launch comoving variables this takes the
form "send then screen": the dilation factor to use is
`ratio` (includes launch depth). For the actual ray this
identification is `test_launch`.

In the central launch patch, taking screen coordinates
and making shifts in them both have bounded cost.
-/

variable {y z : ℋ (Phase 3)} {r : ℋ ℝ}

section
omit p

lemma test_eq [Cur] (v : Phase 3) :
    testInv v = screen (dilPhase rates (K.val ^ j) v) := by
  unfold testInv screen
  apply congrArg₂ Fin.append
  · funext i
    simp only [dilPhase, dil_apply, prism_wt, Real.rpow_mul K.pos.le]
  · funext i
    simp only [dilPhase, dil_first]
    rw [dil_apply, Real.inv_rpow (Real.rpow_pos_of_pos K.pos j).le, ← Real.rpow_mul K.pos.le,
      ← prism_wt, prismP, Real.rpow_sub K.pos]
    rw [← mul_neg, div_mul_eq_div_div, div_inv_eq_mul]
    congr 1
    ring

lemma screen_dil {a d : ℝ} (ha : 0 < a) (v : Phase 3) :
    screen (dilPhase rates d (Ray.dil a v)) = screen (dilPhase rates d v) := by
  unfold screen
  apply congrArg (Fin.append _)
  funext i
  simp only [dilPhase, Ray.dil, dil_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg,
    mul_div_mul_left _ _ ha.ne']

omit [Epoch] in
lemma screen_shift (a : ℝ) (v : Phase 3) (w : X 5) (h : v.2 0 < 0) :
    screen (v + a • Target.shift v w) = screen v + a • w := by
  funext i
  induction i using Fin.addCases (m := 3) (n := 2) with
  | left i => simp [screen, Target.shift]
  | right i =>
    simp only [screen, Target.shift, Fin.append_right, Prod.snd_add, Prod.smul_mk,
      Pi.add_apply, Pi.smul_apply, X.cons_succ, X.cons_zero, smul_eq_mul, mul_zero, add_zero]
    rw [add_div, mul_left_comm a, mul_div_cancel_left₀ _ (neg_ne_zero.mpr h.ne)]

omit [Epoch] in
lemma screen_pair (h : ordinary.Mates r y z) (hy : Patch ordinary y) (hz : Patch ordinary z) :
    ordinary.Mates r (Target.screen y) (Target.screen z) := by
  apply Mates.tuple
  intro i
  induction i using Fin.addCases (m := 3) (n := 2) with
  | left i =>
    simp only [screen, Fin.append_left]
    exact h.fst.coord _
  | right i =>
    simp only [screen, Fin.append_right]
    exact (h.snd.coord _).div (h.snd.coord 0).neg (by vdom! [hy.lo]) (by vdom! [hz.lo])

lemma grid_bd : P.grid ≲ 1 := by
  apply Dom.pi
  intro i
  have h : Ev (P.grid i ∈ Icc 0 1) := Ev.all fun {_} => P.grid_mem i
  vdom [h]

lemma shift_bd (hy : y ≲ 1) : Target.shift y P.grid ≲ 1 := by
  have b := grid_bd P
  unfold Target.shift
  apply Dom.prodMk
  · exact .pi fun _ => b.coord _
  · apply Dom.pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [X.cons_zero]; dominance only
    | succ i =>
      simp only [X.cons_succ]
      vdom! [b, hy]

lemma patch_near (h : Patch ordinary z) (g : y - z ≲ ε) : Patch ordinary y :=
  h.near (by vdom [g, cv_zero_iff.mp small])

lemma dilPhase_pack (d : ℝ) (v : Phase 3) : dilPhase rates d v = pack d 1 v := by
  simp [pack_apply, Ray.dil]

end

/-! ## Drawing the grid -/

lemma send_pair (h : ordinary.Mates r y z) : ordinary.Mates r (Target.send y) (Target.send z) := by
  simp only [send, dilPhase_pack]
  obtain ⟨a, b, d⟩ := p.ratio_values
  exact (Mates.refl (p.pack_bound a b d)).apply h

lemma send_patch (h : Patch ordinary y) : Patch ordinary (Target.send y) := by
  obtain ⟨a, b, _⟩ := p.ratio_values
  have e : Ev ((Target.send y).2 0 = ratio⁻¹ * y.2 0) := Ev.all fun {_} => dil_first ..
  have t := p.send_pair (r := 1) (.refl h.top)
  exact ⟨t.left, by vdom [e, a, h.neg], by dominance only [e, a, b, h.lo]⟩

variable [Ladder]

lemma sample_patch : Patch ordinary Target.sample :=
  patch_near (p.phase_window (p.launch_frame default)).toPatch (p.central default).diff

lemma center_bd : probeCenter ≲ 1 := by
  have h := p.send_patch p.sample_patch
  exact (screen_pair (r := 1) (.refl h.top) h h).left

lemma draw_close : draw P - phase P t₀ ≲ ε := by
  obtain ⟨a, b, d⟩ := p.ratio_values
  have h := shift_bd P (p.send_patch p.sample_patch).top
  have s : pack ratio⁻¹ 1 ≲ 1 := by
    simpa using p.unpack_bound a b d (.all one_pos)
  unfold draw
  simp only [add_sub_right_comm, dilPhase_pack]
  exact (p.central P).diff.add ((Dom.refl.smul (s.clm_apply h)).trans (by dominance only))

lemma spot :
    Ev (screen (Target.send (draw P)) = probeCenter + ε • P.grid) := by
  evt [(p.send_patch p.sample_patch).neg, p.ratio_values.1] with n pos
  have e (z : Phase 3) : pack ratio 1 (pack ratio⁻¹ 1 z) = z := by
    simpa using pack_pair pos one_pos z
  rw [draw, send, dilPhase_pack, map_add, map_smul, dilPhase_pack, e, ← dilPhase_pack]
  exact screen_shift _ _ _ n

/-! ## Sending the request

The ray from the desired launch phase reaches
the detector time near the seed (coarse scale). Thus
the request is approved, so we know seating matches the
desired direction at the finer scale. Return to launch;
here pass to the actual path which matches the nominal
even at that scale (`ride_same`).
-/

lemma desire_flow :
    Ev (Flows (refFilm u) 0 t₀ u (draw P) ∧
      desire P = model.emit u u (refPath u t₀ (draw P) u)) ∧
    ordinary.Mates ε (desire P) (film P).z := by
  obtain ⟨f, h⟩ := p.perturb (p.launch_frame P) (p.gate_frame P) .refl (p.draw_close P)
  have e : Ev (desire P = model.emit u u (refPath u t₀ (draw P) u)) := by
    evt [p.moving u] with m
    unfold refPath
    rw [← m]
    rfl
  refine ⟨f.and e, (p.self_pair.emit_own p.toDesk u h).congr (e.mono fun a => a.symm) ?_⟩
  evt [p.model_charted] with g
  rw [phase_gate, g.emit_read]

lemma desire_loud : Audible (desire P) :=
  audible small (p.desire_flow P).2 (p.pitch_nominal P).lo

lemma approved : Target.OK := by
  intro P
  have v := p.desire_loud P
  refine ⟨v.pos.mono (fun h => freq_dir (freq_pos.mp h)), ?_⟩
  have h := dir_pair (p.desire_flow P).2 v (p.pitch_nominal P).lo
  have e := (p.unit_phase P).mono fun w => dir_of_freq w
  vdom [h.diff, e, (p.reference_seed P).diff]

lemma honored : ordinary.Mates ε' (dir (desire P)) (film P).z := by
  have h := p.seating P
  simp only [probeRequest, ite_eq_left p.approved] at h
  exact .of_right (p.reference_seed P).right (by vdom [h]) (finer.trans small.dom)

/-- Draw with momentum rescaled so the desire has frequency one. -/
abbrev wanted [Cur] (P : Fifth.Probe) := Ray.dil (freq (desire P))⁻¹ (draw P)

lemma wants :
    Ev (refPath u u (model.read u u (dir (desire P))) t₀ = wanted P) := by
  evt [(p.desire_flow P).1, (p.desire_loud P).pos, p.model_charted] with a pos h
  have e : model.read u u (desire P) = refPath u t₀ (draw P) u := by rw [a.2, h.read_emit]
  unfold dir
  rw [model.read_dil, e]
  unfold refPath
  rw [a.1.symm.flow_dil (inv_pos.mpr pos), a.1.flow_symm]

lemma close_wanted : ordinary.Mates ε' (ride P t₀) (wanted P) := by
  have nominal := p.back finer (p.honored P) (p.wants P)
  refine Mates.trans ?_ nominal.symm
  exact .of_right nominal.right
    (by dominance only [p.ride_same (p.launch_frame P), cluster_mag])
    (finer.trans small.dom)

lemma point_error :
    screen (Target.send (ride P t₀)) - (probeCenter + ε • P.grid) ≲ ε' := by
  have h := p.close_wanted P
  have a := (p.ride_window (p.launch_frame P)).toPatch
  have b := patch_near a (h.symm.diff.trans finer)
  have e : Ev (screen (Target.send (wanted P)) = probeCenter + ε • P.grid) := by
    evt [p.spot P, (p.desire_loud P).pos] with w g
    rw [send, wanted, screen_dil (inv_pos.mpr g)]
    exact w
  evrw [← e]
  exact (screen_pair (p.send_pair h) (p.send_patch a) (p.send_patch b)).diff

/-! ## Reading off grid coordinates -/

lemma test_launch : Ev (testInv (probeRay P 0) = screen (Target.send (ride P t₀))) := by
  evt [p.full_pos P, D_pos u t₀] with g dp
  have e := ray_eq P t₀
  rw [sub_self] at e
  rw [test_eq, e, pack_apply, screen_dil g]
  exact congrArg screen (dilPhase_mul _ (Real.rpow_pos_of_pos K.pos j) dp _).symm

/-- The samples resolve the prescribed grid about the
center after magnification. -/
lemma grid_placement : Cv (ε⁻¹ • (testInv (probeRay P 0) - probeCenter) - P.grid) 0 := by
  have e : Ev (ε⁻¹ • (testInv (probeRay P 0) - probeCenter) - P.grid =
      ε⁻¹ • (screen (Target.send (ride P t₀)) - (probeCenter + ε • P.grid))) := by
    evt [p.test_launch P] with w
    rw [w, ← sub_sub, smul_sub ε⁻¹ (_ - _), inv_smul_smul₀ (pow_ne_zero 2 cluster_pos.ne')]
  apply cv_zero_iff.mpr
  dominance only [e, p.point_error P, cv_zero_iff.mp cluster_cv, cluster_mag]

end Rack

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe
