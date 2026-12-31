module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream.RaysTours
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream

open scoped Names

open_stabilization_methods

/-!
# Amplitudes on the ray atlas

Finish the along-ray analysis: the inhomogeneous and homogeneous
amplitude integrations. Includes trigonometric-sample bookkeeping
to solve transport-equation data, and prescription on the incoming seam.

Decompose in fast-angle modes, using finite sampling and the scalar
amplitude solver on each sample. For a forced wave we interpolate the
angle derivative, so we only need regularity of source samples, not of
primitives; in the incoming case read the seam amplitude by differentiating
in the angle before taking the sample.

For edge estimates even without an equation, use the amplitude of each
sample of a broadcast. On shrinking the room for the overlap, all activity
there lies in a compact thick collar. Thus joint higher derivatives of all
orders are internally bounded, as well as tame at every standard order.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar.Stream

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Port Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped SmoothBranching.FastInstances.Normed

variable {β : Budget}

/-! ## Individual real amplitudes

Solve at the level of the amplitude transport operator `op`. The wave
operator uses this on a circle derivative; the wave problem then reduces to
finitely many problems in this section by trigonometric interpolation. -/

namespace Room

variable (R : Room)

section Linear
namespace Valid

variable {R} (G : R.Valid)
include G

variable {z : V 4} {v w : MeanFn}

theorem op_add (hz : punct R.d z) (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) :
    R.op (v + w) z = R.op v z + R.op w z := by
  obtain ⟨u, r, h, rfl⟩ := G.exists_step hz
  rw [h.amp_iff (hv.add hw)]
  simp only [Pi.add_apply, smul_add, Matrix.mulVec_add]
  rw [add_add_add_comm]
  exact (h.amp_deriv hv).fun_add (h.amp_deriv hw)

theorem op_smul (hz : punct R.d z) (hv : DifferentiableAt ℝ v z) (c : ℝ) :
    R.op (c • v) z = c • R.op v z := by
  obtain ⟨u, r, h, rfl⟩ := G.exists_step hz
  rw [h.amp_iff (hv.const_smul c)]
  simp only [Pi.smul_apply, smul_comm _ c, Matrix.mulVec_smul _ c, ← smul_add]
  exact (h.amp_deriv hv).fun_const_smul c

theorem op_zero (hz : punct R.d z) : R.op 0 z = 0 := by
  simpa only [zero_smul] using G.op_smul (v := 0) hz (differentiableAt_const _) 0

theorem op_sum {ι : Type} (hz : punct R.d z) {s : Finset ι} {a : ι → MeanFn}
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (a j) z) :
    R.op (∑ j ∈ s, a j) z = ∑ j ∈ s, R.op (a j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, G.op_zero hz]
  | @insert j s hj ih =>
    have ha' := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, G.op_add hz
      (ha j (Finset.mem_insert_self ..)) (.sum ha'), ih ha']

end Valid
end Linear

abbrev Model := VisitPt → Ten ℝ

def render (b : Model) (z : V 4) :=
  (rz z)⁻¹ • (R.liftM (R.boarding z) *ᵥ b (R.boarding z))

theorem Step.render_eq {R : Room} {u : SkyPt} {r : ℝ} (h : R.Step u r) (b : Model) :
    R.render b (R.localPt (u, r)) =
      r⁻¹ • (R.liftM (u, r) *ᵥ b (u, r)) := by
  rw [render, h.left_inv, h.rz_eq]

theorem render_zero {b : Model} {z : V 4} (h : b (R.boarding z) = 0) : R.render b z = 0 := by
  rw [render, h, Matrix.mulVec_zero, smul_zero]

/-- Homogeneous solution. -/
def send (y : SkyPt → Ten ℝ) : MeanFn := R.render (fun q => y q.1)

def pitch (g : MeanFn) (q : VisitPt) :=
  (R.liftM q)⁻¹ *ᵥ (R.delay q • q.2 ^ 2 • g (R.localPt q))

/-- Retarded along increasing radius for either side. -/
def anchored (b : Model) (g : MeanFn) : Prop :=
  ∀ u r, R.Step u r → (∀ t ∈ Ioc 0 r, g (R.localPt (u, t)) = 0) → b (u, r) = 0

variable {R}
theorem Valid.send_dark (G : R.Valid) {y : SkyPt → Ten ℝ} {P : ℝ → Prop}
    (hs : R.side = .out) (hp : Past P) (hy : ∀ u, Dome R.d u → P u.1 → y u = 0) :
    R.darkAmp P (R.send y) := by
  intro z hz h
  obtain ⟨u, r, hr, rfl⟩ := G.exists_step hz
  rw [send, hr.render_eq]
  simp only [hy u hr.dome (hp _ _ (hr.launch_out hs) h), Matrix.mulVec_zero, smul_zero]

theorem Valid.anchor_dark (G : R.Valid) {b : Model} {g : MeanFn} {P : ℝ → Prop}
    (hs : R.side = .out) (h : R.anchored b g) (hp : Past P) (hg : R.darkAmp P g) :
    R.darkAmp P (R.render b) := by
  intro z hz hP
  obtain ⟨u, r, hr, rfl⟩ := G.exists_step hz
  refine R.render_zero ?_
  rw [hr.left_inv]
  exact h u r hr fun t ht => hg _ (hr.down_step ht).punct
    (hp _ _ (hr.time_out hs ⟨ht.1.le, ht.2⟩) hP)

variable (R)

def particular (g : MeanFn) := R.render (PolyLog.singularPart (R.pitch g))

end Room

open Room

namespace Hotel

variable (H : Hotel)

abbrev active (z : Hy (V 4)) := H.p.Active H.side z

def Beams (v : Hy MeanFn) : Prop :=
  ∀ z : Hy (V 4), Ev (punct H.d z) → ¬H.active z → Ev (v z = 0)

structure Amp (β : Budget) (v : Hy MeanFn) : Prop where
  axis : Axis β H.d (fun z => rz z • v z)
  beams : H.Beams v
  vertex : Ev (∀ z, Polar.diamond H.d z → rz z = 0 → v z = 0)

namespace Amp

variable {H} {v w : Hy MeanFn}

theorem interior (h : H.Amp β v) : Interior β H.d v :=
  .unscale h.axis

theorem add (hv : H.Amp β v) (hw : H.Amp β w) :
    H.Amp β (v + w) where
  axis := by
    simp only [Pi.add_apply, smul_add]
    exact H.to_axis ((H.raywise hv.axis).add (H.raywise hw.axis))
  beams z hz ha := by
    filter_upwards [hv.beams z hz ha, hw.beams z hz ha] with i hv hw
    rw [Pi.add_apply, hv, hw, add_zero]
  vertex := by
    filter_upwards [hv.vertex, hw.vertex] with i hv hw z hz hr
    rw [Pi.add_apply, hv z hz hr, hw z hz hr, add_zero]

theorem smul (h : H.Amp β v) {c : Hy ℝ} (hc : ‖c‖ ≲[β] 1) :
    H.Amp β (c • v) where
  axis := by
    refine H.realize ((H.raywise h.axis).smul_tame
      (a := fun _ => c) (fun _ _ => .const hc)) ?_
    apply Ev.of_forall
    intro i u r h
    exact smul_comm _ c _
  beams z hz ha := by
    filter_upwards [h.beams z hz ha] with i h
    rw [Pi.smul_apply, h, smul_zero]
  vertex := by
    filter_upwards [h.vertex] with i h z hz hr
    rw [Pi.smul_apply, h z hz hr, smul_zero]

theorem zero : H.Amp β 0 where
  axis := by
    simp only [Pi.zero_apply, smul_zero]
    exact H.to_axis (.of_tame (.const 0))
  beams _ _ _ := .of_forall rfl
  vertex := .of_forall (fun _ _ _ => rfl)

theorem sum {ι : Type} {s : Finset ι} {a : Hy (ι → MeanFn)}
    (ha : ∀ j ∈ s, H.Amp β (a j)) :
    H.Amp β (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert _ _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha _ (Finset.mem_insert_self ..)).add (ih fun _ h => ha _ (Finset.mem_insert_of_mem h))

end Amp

/-! ## Radial transport solution -/

variable {b : Hy Model} {g : Hy MeanFn}

/-- Assemble amplitude regularity. -/
theorem render_amp (hb : PolyLog β H.win b) (hs : H.Beams (H.R.render b)) :
    H.Amp β (H.R.render b) where
  axis := by
    refine H.realize (hb.bilinear_tame mulVecB H.lift.1) ?_
    apply Ev.of_forall
    intro i u r h
    rw [h.render_eq, h.rz_eq, smul_inv_smul₀ h.pos.ne']
    rfl
  beams := hs
  vertex := by
    apply Ev.of_forall
    intro i z _ hr
    rw [render, hr, inv_zero, zero_smul]

def Moves (v g : Hy MeanFn) := Ev (∀ z, punct H.d z → H.R.op v z = g z)

theorem render_moves (h : H.Amp β (H.R.render b))
    (hd : Ev (∀ u r, H.R.Step u r → HasDerivAt (fun t => b (u, t))
      ((H.R.liftM (u, r))⁻¹ *ᵥ (r • H.R.delay (u, r) • g (H.R.localPt (u, r)))) r)) :
    H.Moves (H.R.render b) g := by
  filter_upwards [h.interior.smooth, hd, H.valid] with i h hd G z hz
  obtain ⟨u, r, hr, rfl⟩ := G.exists_step hz
  refine hr.amp_from ((h _ hz).differentiableAt (by simp))
    (fun t => b (u, t)) (fun t ht => ?_) (hd u r hr)
  rw [ht.render_eq, smul_inv_smul₀ ht.pos.ne']

structure Icon (β : Budget) (y : Hy (SkyPt → Ten ℝ)) : Prop where
  tame : DomeTame β H.d y
  support (u : Hy SkyPt) : Ev (Dome H.d u) → ¬H.p.Spotted u → Ev (y u = 0)

variable {y : Hy (SkyPt → Ten ℝ)}

theorem Icon.amp {H : Hotel} (h : H.Icon β y) : H.Amp β (H.R.send y) := by
  refine H.render_amp (.of_tame (H.dome_tame h.tame)) ?_
  intro z hz ha
  have hu : Ev (Dome H.d (H.R.f.origin H.R.side z)) :=
    (H.valid.and hz).mono fun h => (h.1.boarding_step h.2).dome
  exact (h.support _ hu ha).mono fun e => H.R.render_zero e

theorem Icon.moves {H : Hotel} (h : H.Icon β y) : H.Moves (H.R.send y) 0 := by
  refine H.render_moves (b := fun q => y q.1) h.amp ?_
  apply Ev.of_forall
  intro i u r _
  simp only [Pi.zero_apply, smul_zero, Matrix.mulVec_zero]
  exact hasDerivAt_const _ _

theorem Icon.face {H : Hotel} (h : H.Icon β y) :
    H.Through β (fun z => H.R.send y z - (rz z)⁻¹ • y (sight H.R.side z)) := by
  have ht : Tame β H.R.trips (fun q => H.R.liftM q *ᵥ y q.1 - y (H.R.look q)) := by
    have h := (H.lift.1.bilinear mulVecB (H.dome_tame h.tame)).sub (H.look_tame h.tame)
    exact h
  refine H.divide ht ?_
  apply Ev.of_forall
  intro i u r h
  rw [smul_sub, send, h.render_eq, h.rz_eq, h.sight_eq, smul_inv_smul₀ h.pos.ne',
    smul_inv_smul₀ h.pos.ne', H.R.lift_zero, Matrix.one_mulVec, h.look_zero h.dome]
  exact ⟨rfl, sub_self _⟩

structure Load (β : Budget) (g : Hy MeanFn) : Prop where
  axis : Axis β H.d (fun z => rz z ^ 2 • g z)
  beams : H.Beams g

theorem pitch_poly (h : H.Load β g) : PolyLog β H.win (H.R.pitch g) := by
  refine (((H.raywise h.axis).smul_tame H.delay.budget).bilinear_tame
    mulVecB H.lift.2).congr ?_
  apply Ev.of_forall
  intro i q hq hr
  have he : rz (H.R.localPt q) = q.2 := Trip.rz_eq hq
  dsimp only
  rw [he]
  rfl

theorem anchor_beams (hg : H.Beams g) (h : Ev (H.R.anchored b g)) :
    H.Beams (H.R.render b) := by
  intro z hz ha
  have hq : Ev (H.R.Step (H.R.f.origin H.R.side z) (rz z)) :=
    (H.valid.and hz).mono fun h => h.1.boarding_step h.2
  have he : Ev (∀ t ∈ Ioc 0 (rz z), g (H.R.localPt (H.R.f.origin H.R.side z, t)) = 0) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hr : Ev (H.R.Step (H.R.f.origin H.R.side z) t) := by
      filter_upwards [hq, ht] with i hq ht using hq.down_step ht
    exact hg _ (hr.mono fun hr => hr.punct)
      (fun hn => ha (Pier.Spotted.congr hn (hr.mono fun hr => hr.origin_eq)))
  filter_upwards [h, hq, he] with i h hq he using H.R.render_zero (h _ _ hq he)

theorem particular (hg : H.Load β g) :
    let v : Hy MeanFn := H.R.particular g
    H.Amp β v ∧ H.Moves v g ∧
      (H.side = .out → Ev (∀ P, Past P → H.R.darkAmp P g → H.R.darkAmp P v)) := by
  let b : Hy Model := PolyLog.singularPart (H.R.pitch g)
  obtain ⟨hb, db⟩ := (H.pitch_poly hg).singular
  have ha : Ev (H.R.anchored b g) := by
    filter_upwards [db] with i h u r hr he
    refine (h u r hr.toTrip hr.pos).2 fun t ht => ?_
    rw [pitch, he t ht, smul_zero, smul_zero, Matrix.mulVec_zero]
  have hv := H.render_amp hb (H.anchor_beams hg.beams ha)
  refine ⟨hv, H.render_moves hv ?_, fun hs => (H.valid.and ha).mono fun h _ =>
    h.1.anchor_dark hs h.2⟩
  filter_upwards [db] with i h u r hr
  have hd := (h u r hr.toTrip hr.pos).1
  rw [pitch, ← Matrix.mulVec_smul, smul_comm (H.R.delay _) (_ ^ 2), smul_smul,
    sq, inv_mul_cancel_left₀ hr.pos.ne'] at hd
  exact hd

end Hotel

/-! ## Incoming amplitude value prescribed on seam -/

namespace Jetty

variable (q : Inlet) (s : Half) (d : ℝ)

def entry (l : Label) := q.c.toChart (q.seam s l)

/-- Transfer data from the seam to the vertex. -/
def undo (a : Label → Ten ℝ) (l : Label) :=
  ((room q s d).liftM (domePoint l, gate q s l))⁻¹ *ᵥ (gate q s l • a l)

def fit (a : Label → Ten ℝ) := Mark.extend q (undo q s d a)

def prescribed (g : MeanFn) (a : Label → Ten ℝ) :=
  let R := room q s d
  let v := R.particular g
  v + R.send (fit q s d (fun l => a l - v (entry q s l)))

namespace Gate

variable {q s d} {l : Label} (h : Gate q s d l)
include h

lemma entry_eq : entry q s l = (room q s d).localPt (domePoint l, gate q s l) := by
  rw [entry, h.seam]; exact h.step.back

lemma punct : Polar.punct d (entry q s l) := h.entry_eq ▸ h.step.punct

lemma time (hs : s = .back) : entry q s l 0 = -2 * q.c.L := by
  subst s
  have a : -1 * entry q .back l 0 = 2 * q.c.L := h.entry_eq ▸ h.elapsed
  rwa [neg_mul, one_mul, neg_eq_iff_eq_neg, ← neg_mul] at a

end Gate

end Jetty

namespace Dock

open Jetty

variable (B : Dock)

abbrev entrance : Hy (Label → V 4) := entry B.q B.side
abbrev liftData : Hy ((Label → Ten ℝ) → SkyPt → Ten ℝ) := fit B.q B.side B.d

lemma entr : Ev (∀ l ∈ B.q.labels, punct B.d (B.entrance l)) := by
  filter_upwards [B.g.core, B.g.range B.hd] with i g d l hl using (gate_ok g _ d hl).punct

variable {v : Hy MeanFn}

theorem ink (h : B.H.Amp β v) :
    Mark.Ink B.h β (fun l => v (B.entrance l)) where
  tame := B.section_tame h.interior
  support l hl := by
    have n := hl.mono fun h => h.2
    have e := B.gates (hl.mono fun h => h.1)
    have a : B.H.active (B.entrance l) := by
      by_contra ha
      exact ev_not.mp n (h.beams _ (e.mono fun h => h.punct) ha)
    exact (B.g.spotted_domePoint l).mp (Pier.Spotted.congr a (e.mono fun h => h.onSeam.eq))

theorem spokeLabel (h : B.H.Amp β v) :
    Ev (∀ u r, B.R.Step u r → v (B.R.localPt (u, r)) ≠ 0 →
      ∃ l ∈ B.q.labels, u = domePoint l) := by
  refine ev_forall.mpr fun u => ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_imp.mpr fun hn => ?_
  have a : B.H.active (B.R.localPt (u, r)) := by
    by_contra ha
    exact ev_not.mp hn (h.beams _ (hr.mono fun h => h.punct) ha)
  obtain ⟨l, hl, he⟩ := (B.g.spotted_iff (hr.mono fun h => h.dome.2)).mp
    (Pier.Spotted.congr a (hr.mono fun h => h.origin_eq))
  filter_upwards [he, hl.mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 16))]
    with i he hl using ⟨l, hl, he⟩

theorem dark (h : B.H.Amp β v) (hs : B.side = .back) :
    Ev (∀ P, Past P → P (-2 * B.h.L) → B.R.darkAmp P (B.R.op v) →
      (∀ l ∈ B.q.labels, v (B.entrance l) = 0) → B.R.darkAmp P v) := by
  filter_upwards [h.interior.smooth, B.spokeLabel h, B.g.core, B.g.range B.hd, B.H.valid,
    B.g.pier.eqL] with i hc h g d G e P hp hP hf he
  apply B.R.back_dark G (fun _ hz => (hc _ hz).differentiableAt (by simp)) hp hf
  intro u r hr hn
  obtain ⟨l, hl, rfl⟩ := h u r hr hn
  have a : Gate B.q B.side B.d l := gate_ok g _ d hl
  have p : P (entry B.q B.side l 0) := by
    rw [a.time hs, show B.q.c.L = B.h.L from e]; exact hP
  exact ⟨_, a.step, a.entry_eq ▸ p, a.entry_eq ▸ he l hl⟩

variable {a : Hy (Label → Ten ℝ)}

theorem undo_ink (ha : Mark.Ink B.h β a) :
    Mark.Ink B.h β (undo B.q B.side B.d a) := by
  constructor
  · have hm : Tame β B.q.labels (fun l => (B.R.liftM (domePoint l, B.stop l))⁻¹) :=
      fun _ hl => (((B.dome hl).prodMk (B.gate_tame hl)).mono_budget β.base_le).comp_left
        (B.H.lift.2 _ (B.visit hl))
    have hg : Tame β B.q.labels B.stop := fun _ hl => (B.gate_tame hl).mono_budget β.base_le
    exact hm.bilinear mulVecB (hg.smul ha.tame)
  · intro l hl
    refine ha.support l (hl.mono fun hl => ⟨hl.1, fun h => hl.2 ?_⟩)
    rw [undo, h, smul_zero, Matrix.mulVec_zero]

theorem fit (w : 1 ≲[β] B.q.spread) (ha : Mark.Ink B.h β a) :
    B.H.Icon β (B.liftData a) ∧
      Ev (∀ l ∈ B.q.labels, B.R.send (B.liftData a) (B.entrance l) = a l) := by
  have h := B.undo_ink ha
  refine ⟨⟨h.ext_tame B.g w, ?_⟩, ?_⟩
  · intro u hu hn
    by_contra he
    exact hn (h.spot B.g (hu.mono fun hu => hu.2) (ev_not.mpr he))
  · filter_upwards [h.all_labels B.g, B.g.core, B.g.range B.hd] with i h g d l hl
    have k : Gate B.q B.side B.d l := gate_ok g _ d hl
    change (room B.q B.side B.d).send (Mark.extend B.h.q _) (entry B.q B.side l) = _
    rw [k.entry_eq, send, k.step.render_eq, h l hl, undo,
      mv_inv k.step.lift_det, inv_smul_smul₀ k.step.pos.ne']

private theorem ink_sub {b : Hy (Label → Ten ℝ)} (ha : Mark.Ink B.h β a)
    (hb : Mark.Ink B.h β b) : Mark.Ink B.h β (fun l => a l - b l) := by
  refine ⟨ha.tame.sub hb.tame, ?_⟩
  intro l hl
  by_cases h : Ev (a l = 0)
  · refine hb.support l ?_
    filter_upwards [hl, h] with i hl h using ⟨hl.1, fun h' =>
      hl.2 (by rw [h, h', sub_self])⟩
  · exact ha.support l ((hl.mono fun h => h.1).and (ev_not.mpr h))

theorem prescribe (w : 1 ≲[β] B.q.spread)
    {g : Hy MeanFn} (hg : B.H.Load β g) (ha : Mark.Ink B.h β a) :
    let v : Hy MeanFn := prescribed B.q B.side B.d g a
    B.H.Amp β v ∧ B.H.Moves v g ∧ Ev (∀ l ∈ B.q.labels, v (B.entrance l) = a l) := by
  obtain ⟨hv, hm, _⟩ := B.H.particular hg
  obtain ⟨hy, he⟩ := B.fit w (B.ink_sub ha (B.ink hv))
  let y : Hy (SkyPt → Ten ℝ) := B.liftData (fun l => a l - B.R.particular g (B.entrance l))
  let v : Hy MeanFn := B.H.R.particular g + B.H.R.send y
  refine ⟨hv.add hy.amp, show B.H.Moves v g from ?_,
    show Ev (∀ l ∈ B.q.labels, v (B.entrance l) = a l) from ?_⟩
  · filter_upwards [hm, hy.moves, hv.interior.smooth, hy.amp.interior.smooth, B.H.valid]
      with i hv hy h h' G z hz
    dsimp only [v, y]
    rw [G.op_add hz ((h z hz).differentiableAt (by simp))
      ((h' z hz).differentiableAt (by simp)), hv z hz, hy z hz, Pi.zero_apply, add_zero]
  · filter_upwards [he] with i h l hl
    dsimp only [v, y]
    rw [Pi.add_apply, h l hl, add_sub_cancel]

end Dock

/-! ## Waves via real trigonometric samples -/

variable {m n : ℕ}

theorem joint {p : Pier} {s : Half} {d : ℝ}
    {w : Hy WaveFn} (h : p.Broadcast s β d n w) :
    Ev (∀ z : V 4 × ℝ, punct d z.1 → ContDiffAt ℝ ∞ w z) := by
  obtain ⟨m, hm⟩ := h.musical
  have hc : Ev (∀ θ z, punct d z → ContDiffAt ℝ ∞ (fun x => w (x, θ)) z) :=
    ev_forall.mpr fun θ => (Interior.unscale (h.axis θ)).smooth
  filter_upwards [hm, hc] with k hm hc p hp
  exact Trig.contDiffAt_apply (u := fun x θ => w (x.1, θ))
    ((continuous_fst.continuousAt.eventually ((punct_open d).eventually_mem hp)).mono
      fun x hx => (hm _ hx).trig)
    (fun t => (hc t _ hp).comp p contDiffAt_fst) contDiffAt_snd

namespace Room

variable (R : Room)

def floor := {x | punct R.d (R.f.toChart x)} ∩ R.f.diamond R.d
abbrev WE := R.f.waveE

def Clear (w : WaveFn) := ∀ z : V 4 × ℝ, z.1 ∈ R.floor → ContDiffAt ℝ ∞ (R.WE w) z

namespace Valid

variable {R} (G : R.Valid)
include G

theorem cd_in {x : V 4} (h : x ∈ R.f.diamond R.d) :
    ContDiffAt ℝ ∞ R.f.toChart x :=
  G.g.toChart_cd (R.f.diamond_mono G.top h)

theorem chart_floor {z : V 4} (hz : punct R.d z) : R.chart z ∈ R.floor :=
  ⟨show punct R.d (R.f.toChart _) from by
    rwa [G.g.left_inv (dia_mono G.top hz.1)], z, hz.1, rfl⟩

theorem floor_open : IsOpen R.floor := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem ?_
    ((G.g.diamond_open G.top).mem_nhds hx.2)
  exact (G.cd_in hx.2).continuousAt ((punct_open R.d).mem_nhds hx.1)

variable {z : V 4} {θ : ℝ} {w : WaveFn}

theorem wave_eq (hw : R.Clear w) (hz : punct R.d z)
    {a : MeanFn} (he : ∀ y, punct R.d y → HasDerivAt (fun t => w (y, t)) (a y) θ) :
    R.f.waveOp R.side w z θ = R.op a z := by
  let p := (R.chart z, θ)
  have hp := G.chart_floor hz
  have h := (cd_dTheta (hw p hp) (m := ∞) (by simp)).differentiableAt (by simp)
  refine (Jetty.wave_transport _ _ h).trans (congrArg _ (j1_congr ?_))
  filter_upwards [G.floor_open.eventually_mem hp] with x hx
  exact (dTheta_slice ((hw (x, θ) hx).differentiableAt (by simp))).unique (he _ hx.1)

theorem op_congr (hz : punct R.d z) {a b : MeanFn}
    (h : ∀ y, punct R.d y → a y = b y) : R.op a z = R.op b z := by
  rw [op, op, j1_congr (g := R.eu b) ?_]
  filter_upwards [G.floor_open.eventually_mem (G.chart_floor hz)] with x hx using h _ hx.1

end Valid

/-! ## Synthesis -/

abbrev Notes (m : ℕ) := Trig.Index m → MeanFn
abbrev Songs (m : ℕ) := Trig.Index m → ℝ → ℝ

def sing (c : Songs m) (v : Notes m) (p : V 4 × ℝ) :=
  ∑ j, c j p.2 • v j p.1

theorem lower {v : Notes m} {P : ℝ → Prop} (c : Songs m)
    (h : ∀ j, R.darkAmp P (v j)) : darkWave R.d P (sing c v) :=
  fun z hz hp _ => Finset.sum_eq_zero fun j _ => by rw [h j z hz hp, smul_zero]

abbrev beam := R.f.stream R.side

theorem beam_send (b : Screen) (z : V 4) (θ : ℝ) :
    R.beam b (z, θ) = R.send (fun u => b (u, θ)) z := Cove.stream_apply

end Room

namespace Hotel

variable (H : Hotel)

abbrev Air (β : Budget) (n : ℕ) := H.p.Broadcast H.side β H.d n

theorem clear {w : Hy WaveFn} (h : H.Air β n w) : Ev (H.R.Clear w) := by
  filter_upwards [joint h, H.valid] with k h G p hp
  exact (h (H.R.f.toChart p.1, p.2) hp.1).comp p (f := fun x => (H.R.f.toChart x.1, x.2))
    (((G.cd_in hp.2).comp p contDiffAt_fst).prodMk contDiffAt_snd)

theorem ev_all {ι : Type*} [Finite ι] {p : Hy (ι → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) := eventually_all.mpr h

open scoped Real

theorem shift_exists (θ : ℝ) : ∃ k : ℤ, θ + k • (2 * π) ∈ Icc 0 (2 * π) := by
  obtain ⟨k, h, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * π) θ 0
  rw [zero_add] at h
  exact ⟨k, Ico_subset_Icc_self h⟩

theorem wt_bound {f : ℝ → ℝ} (hf : Trig m f) (θ : Hy ℝ) : ‖f θ‖ ≲[β] 1 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const ‖C‖)
  apply Ev.of_forall
  intro i
  obtain ⟨k, hk⟩ := shift_exists θ
  rw [← hf.periodic.zsmul k θ]
  exact (hC _ hk).trans (le_abs_self C)

structure Choir (β : Budget) (n : ℕ) (c : Songs m) (v : Hy (Notes m)) (w : Hy WaveFn) :
    Prop where
  voice (j) : Musical m n (c j)
  amp (j) : H.Amp β (v j)
  together : Ev (∀ z, Polar.diamond H.d z → ∀ θ, w (z, θ) = sing c v (z, θ))

namespace Choir

variable {H} {c : Songs m} {v : Hy (Notes m)} {w : Hy WaveFn}
  (h : H.Choir β n c v w)
include h

theorem air : H.Air β n w where
  musical := by
    refine ⟨m, ?_⟩
    filter_upwards [h.together] with i e z hz
    refine (show Musical m n (fun θ => sing c v (z, θ)) from
      Musical.sum fun j _ => (h.voice j).smul_const (v j z)).congr fun θ => (e z hz.1 θ).symm
  axis θ := by
    have ha : H.Amp β (∑ j, c j θ • v j) :=
      .sum fun j _ => (h.amp j).smul (wt_bound (h.voice j).trig θ)
    refine H.realize (H.raywise ha.axis) ?_
    filter_upwards [h.together] with i e u r hr
    rw [e _ hr.punct.1, Finset.sum_apply]
    rfl
  support z hz hn := by
    have h' : Ev (∀ j, v j z = 0) := ev_all fun j => (h.amp j).beams z hz hn
    filter_upwards [h.together, hz, h'] with i e hz h' θ
    rw [e z hz.1]
    exact Finset.sum_eq_zero fun j _ => by rw [h', smul_zero]
  vertex := by
    have h' : Ev (∀ j z, Polar.diamond H.d z → rz z = 0 → v j z = 0) :=
      ev_all fun j => (h.amp j).vertex
    filter_upwards [h.together, h'] with i e h' z hz hr θ
    rw [e z hz]
    exact Finset.sum_eq_zero fun j _ => by rw [h' j z hz hr, smul_zero]

theorem linear {g : Hy (Notes m)} (hg : ∀ j, H.Moves (v j) (g j)) :
    Ev (∀ z, punct H.d z → ∀ b : Trig.Index m → ℝ,
      H.R.op (∑ j, b j • v j) z = ∑ j, b j • g j z) := by
  have h' : Ev (∀ j z, punct H.d z → DifferentiableAt ℝ (v j) z ∧ H.R.op (v j) z = g j z) := by
    refine ev_all fun j => ?_
    filter_upwards [(h.amp j).interior.smooth, hg j] with i h hm z hz
    exact ⟨(h z hz).differentiableAt (by simp), hm z hz⟩
  filter_upwards [h', H.valid] with i h G z hz b
  rw [G.op_sum hz (fun j _ => (h j z hz).1.const_smul (b j))]
  exact Finset.sum_congr rfl fun j _ => by rw [G.op_smul hz (h j z hz).1, (h j z hz).2]

theorem strong {g : Hy (Notes m)} (hg : ∀ j, H.Moves (v j) (g j)) :
    Ev (∀ z, punct H.d z → ∀ θ, H.R.op (fun x => w (x, θ)) z = sing c g (z, θ)) := by
  filter_upwards [h.together, h.linear hg, H.valid] with i e h G z hz θ
  refine Eq.trans (G.op_congr hz ?_) (h z hz (fun j => c j θ))
  intro y hy
  rw [e y hy.1, Finset.sum_apply]
  rfl

theorem plays {g : Hy (Notes m)} (hg : ∀ j, H.Moves (v j) (g j)) {b : Songs m}
    (hb : ∀ j θ, HasDerivAt (c j) (b j θ) θ) :
    Ev (∀ z, punct H.d z → ∀ θ,
      H.p.c.waveOp H.side w z θ = sing b g (z, θ)) := by
  filter_upwards [h.together, h.linear hg, H.clear h.air, H.valid] with i e h hc G z hz θ
  refine Eq.trans (G.wave_eq hc hz ?_) (h z hz (fun j => b j θ))
  intro y hy
  simp only [e y hy.1, Finset.sum_apply]
  exact HasDerivAt.fun_sum fun j _ => (hb j θ).smul_const (v j y)

end Choir

/-! ## The homogeneous solution -/

section

variable {b : Hy Screen}

theorem icon (h : H.p.ScreenOK β H.d n b) (θ : ℝ) :
    H.Icon β (fun u => b (u, θ)) :=
  ⟨h.tame θ, fun u hu hn => (h.support u hu hn).mono fun e => e θ⟩

theorem gap (h : H.p.ScreenOK β H.d n b) (θ : Hy ℝ) :
    H.Through β (fun z => H.R.beam b (z, θ) - (rz z)⁻¹ • b (sight H.R.side z, θ)) := by
  obtain ⟨m, hm⟩ := h.musical
  let y : Hy (SkyPt → Ten ℝ) := fun u =>
    ∑ j : Trig.Index m, Trig.wt j θ • b (u, Trig.node j)
  have e : Ev (∀ u, Dome H.d u → y u = b (u, θ)) :=
    hm.mono fun hm u hu => (hm u hu).trig.reconstruct θ
  have hy : H.Icon β y := by
    constructor
    · intro u hu
      refine JAt.sum fun j _ => ?_
      simpa only [one_mul] using
        (JAt.const (wt_bound (Trig.trig_wt j) θ)).smul (h.tame (Trig.node j) _ hu)
    · intro u hu hn
      filter_upwards [e, hu, h.support u hu hn] with i e hu h using (e _ hu).trans (h θ)
  obtain ⟨v, hv, he⟩ := hy.face
  refine ⟨v, hv, ?_⟩
  filter_upwards [he, e] with i h e u r hr
  rw [← h u r hr, beam, Cove.stream_apply, hr.origin_eq, hr.rz_eq, send, hr.render_eq, hr.sight_eq]
  rw [e _ hr.dome, e _ hr.look_dome]
  rfl

theorem gap_est (h : H.p.ScreenOK β H.d n b) (z : Hy (V 4)) (θ : Hy ℝ)
    (hz : Ev (punct H.d z)) :
    ‖rz z • H.R.beam b (z, θ) - b (sight H.R.side z, θ)‖ ≲[β] rz z := by
  have h' := ((H.gap h θ).bound hz).mul (.refl (rz z))
  simp only [one_mul] at h'
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) h'
  filter_upwards [hz] with i hz
  rw [mul_comm]
  apply le_of_eq
  calc
    _ = ‖rz z • (H.R.beam b (z, θ) - (rz z)⁻¹ • b (sight H.R.side z, θ))‖ := by
      rw [smul_sub, smul_inv_smul₀ hz.2.ne']
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hz.2.le]

theorem face_limit (h : H.p.ScreenOK β H.d n b) :
    Ev (∀ t, |t| < H.d → ∀ v : V 3, rad v = 1 → ∀ θ,
      Tendsto (fun r => r • H.R.beam b (tx t (r • v), θ)) (𝓝[>] (0 : ℝ))
        (𝓝 (b ((t, H.R.side.sign • v), θ)))) := by
  obtain ⟨C, _, _, hC⟩ := β.uniform (fun p : V 4 × ℝ => punct H.d p.1)
    (fun p => ‖rz p.1 • H.R.beam b p - b (sight H.R.side p.1, p.2)‖)
    (fun p => rz p.1) (fun p => H.gap_est h p.1 p.2)
  filter_upwards [hC] with i h t ht v hv θ
  have hlim : Tendsto (fun r => C * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [mul_zero] using h.const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (H.d - |t|) / 2 by linarith)] with r hr
  obtain ⟨hr, hr'⟩ := hr
  have he : rz (tx t (r • v)) = r := by
    rw [rz, sp_tx, rad_smul, hv, mul_one, abs_of_pos hr]
  have hp : punct H.d (tx t (r • v)) :=
    ⟨by rw [Polar.diamond, tx_zero, he]; linarith, he.symm ▸ hr⟩
  rw [dist_eq_norm]
  simpa only [abs_norm, he, abs_of_pos hr, sight, sp_tx, dir_smul hr, dir_eq hv, tx_zero]
    using h (tx t (r • v), θ) hp

theorem homogeneous (h : H.p.ScreenOK β H.d n b) :
    H.p.Streams H.side β H.d n b (H.R.beam b) := by
  obtain ⟨m, hm⟩ := h.musical
  let v : Hy (Notes m) := fun j => H.R.send (fun u => b (u, Trig.node j))
  have hc : H.Choir β n (Musical.wt n) v (H.R.beam b) := by
    refine ⟨Musical.musical_wt n, fun j => (H.icon h _).amp, ?_⟩
    filter_upwards [hm, H.valid] with i h G z hz θ
    have hu : Musical m n (fun t => H.R.beam b (z, t)) := by
      rcases (show 0 ≤ rz z from rad_nonneg _).eq_or_lt with hr|hr
      · simp only [beam, Cove.stream_apply, ← hr, inv_zero, zero_smul]
        exact .zero
      exact Cove.stream_music (h _ (G.g.origin_dome G.top ⟨hz, hr⟩))
    simpa only [sing, v, beam_send] using (hu.reconstruct θ).symm
  have hg : ∀ j, H.Moves (v j) 0 := fun _ => (H.icon h _).moves
  have h0 (c : Songs m) (p) : sing c 0 p = 0 := by simp [sing]
  refine ⟨hc.air, ?_, ?_, fun θ => (H.gap h θ).axis, H.face_limit h, H.gap_est h, ?_⟩
  · filter_upwards [hc.plays (g := 0) (b := fun j => deriv (Musical.wt n j))
      hg (fun j t => ((hc.voice j).trig.differentiable t).hasDerivAt)] with i h z hz θ
    exact (h z hz θ).trans (h0 _ _)
  · filter_upwards [hc.strong (g := 0) hg] with i h z hz _ θ
    exact (h z hz θ).trans (h0 _ _)
  · intro hs
    filter_upwards [H.valid] with i G P hp hb z hz hz' θ
    rw [beam_send]
    exact G.send_dark hs hp (fun u hu hu' => hb u hu hu' θ) z hz hz'

end

/-! ## Forced solutions -/

def anti (m n : ℕ) : Songs m := fun j => (Musical.musical_wt n j).exists_antideriv.choose

theorem anti_song (j : Trig.Index m) : Musical m n (anti m n j) :=
  (Musical.musical_wt n j).exists_antideriv.choose_spec.1

theorem anti_deriv (j : Trig.Index m) (θ : ℝ) :
    HasDerivAt (anti m n j) (Musical.wt n j θ) θ :=
  (Musical.musical_wt n j).exists_antideriv.choose_spec.2 _

theorem anti_eq {g : ℝ → Ten ℝ} (hg : Musical m n g) (θ : ℝ) :
    ∑ j : Trig.Index m, anti m n j θ • deriv g (Trig.node j) = g θ := by
  let h t := ∑ j : Trig.Index m, anti m n j t • deriv g (Trig.node j) - g t
  have hm : Musical m n h :=
    (Musical.sum fun j _ => (anti_song j).smul_const _).sub hg
  have hd (t) : deriv h t = 0 := by
    have he : HasDerivAt (fun s =>
        ∑ j : Trig.Index m, anti m n j s • deriv g (Trig.node j)) (deriv g t) t := by
      conv => arg 2; rw [← hg.deriv.reconstruct t]
      exact HasDerivAt.fun_sum fun j _ => (anti_deriv j t).smul_const _
    exact (he.sub (hg.trig.differentiable t).hasDerivAt).deriv.trans (sub_self _)
  have e : h = fun _ => h θ :=
    funext fun _ => is_const_of_deriv_eq_zero hm.trig.differentiable hd _ _
  have hz := hm.mean
  rw [e, circleMean_const] at hz
  exact sub_eq_zero.mp hz

def notes (m : ℕ) (w : WaveFn) : Notes m := fun j z => w (z, Trig.node j)

abbrev Source (β : Budget) (n : ℕ) := H.p.Signal H.side β H.d n

variable {f : Hy WaveFn}

abbrev Plays (w f : Hy WaveFn) :=
  Ev (∀ z, punct H.d z → ∀ θ, H.p.c.waveOp H.side w z θ = f (z, θ))

theorem load (h : H.Source β n f) (j : Trig.Index m) : H.Load β (notes m f j) :=
  ⟨h.axis _, fun z hz hn => (h.support z hz hn).mono fun h => h _⟩

theorem play {v : Hy (Notes m)}
    (hm : Ev (∀ z, punct H.d z → Musical m n (fun θ => f (z, θ))))
    (hv : ∀ j, H.Amp β (v j))
    (he : ∀ j, H.Moves (v j) (notes m f j))
    {w : Hy WaveFn} (hw : Ev (w = sing (anti m n) v)) :
    H.Air β n w ∧ H.Plays w f := by
  have hc : H.Choir β n (anti m n) v w :=
    ⟨anti_song, hv, hw.mono fun h _ _ _ => congrFun h _⟩
  refine ⟨hc.air, ?_⟩
  filter_upwards [hc.plays he anti_deriv, hm] with i h hm z hz θ
  exact (h z hz θ).trans ((hm z hz).reconstruct θ)

def Force (d : ℝ) (n : ℕ) (f : WaveFn) : Set ℕ :=
  {m | ∀ z, punct d z → Musical m n (fun θ => f (z, θ))}

/-- Choose the number of samples internally. It is standard by the
external cutoff witness; thus we can run the amplitude analysis
at each of finitely many ordinary nodes. -/
lemma cutoff (s : Hy (Set ℕ)) (h : ∃ m, Ev (m ∈ s)) :
    ∃ m, Ev (m ∈ s) ∧ Ev (sInf s = m) := by
  obtain ⟨k, hk⟩ := h
  have some : ∃ m, Ev (sInf s = m) := by
    by_contra! hn
    have a : Ev (∀ j : Fin (k + 1), sInf s ≠ j.val) := ev_all fun j => ev_not.mpr (hn _)
    obtain ⟨_, hk, a⟩ := (hk.and a).exists
    exact a ⟨_, Nat.lt_succ_of_le (Nat.sInf_le hk)⟩ rfl
  obtain ⟨m, hm⟩ := some
  exact ⟨m, (hk.and hm).mono fun h => h.2 ▸ Nat.sInf_mem ⟨_, h.1⟩, hm⟩

def playOut (R : Room) (n : ℕ) (f : WaveFn) :=
  let m := sInf (Force R.d n f)
  sing (anti m n) fun j => R.particular (notes m f j)

theorem outgoing (hs : H.side = .out) (hf : H.Source β n f) :
    let w : Hy WaveFn := playOut H.R n f
    H.Air β n w ∧ H.Plays w f ∧
      Ev (∀ P, Past P → darkWave H.d P f → darkWave H.d P w) := by
  intro w
  obtain ⟨m, hm, eq⟩ := cutoff (Force H.R.d n f) hf.musical
  let a : Hy (Notes m) := fun j => H.R.particular (notes m f j)
  have hw : Ev (w = sing (anti m n) a) := eq.mono fun e => by
    dsimp only [w, playOut]
    rw [e]
  have p := fun j : Trig.Index m => H.particular (H.load hf j)
  obtain ⟨reg, hp⟩ := H.play (v := a) hm (fun j => (p j).1) (fun j => (p j).2.1) hw
  refine ⟨reg, hp, ?_⟩
  have h : Ev (∀ j P, Past P → H.R.darkAmp P (notes m f j) → H.R.darkAmp P (a j)) :=
    ev_all fun j => (p j).2.2 hs
  filter_upwards [h, hw] with i h e P hp hf
  rw [e]
  exact H.R.lower _ fun j => h j P hp fun z hz h => hf z hz h _

lemma sends : Sends Cove.send := by
  unfold Cove.send
  refine @Classical.epsilon_spec _ Sends ⟨fun c d => playOut ⟨c, .out, d⟩, ?_⟩
  intro p β d n G hd f hf
  exact outgoing ⟨p, .out, d, G, hd⟩ rfl hf

end Hotel

namespace Dock

open Hotel

def readNote (g : SeamData) (θ : ℝ) (l : Label) :=
  deriv (fun t => g (l, t)) θ

variable (B : Dock) {g : Hy SeamData} {f : Hy WaveFn}

theorem read_zero {g : SeamData} {l : Label} (h : ∀ θ, g (l, θ) = 0) (θ) :
    readNote g θ l = 0 := by simp [readNote, h]

theorem note_ink (h : B.h.Record β n g) (θ : ℝ) :
    Mark.Ink B.h β (readNote g θ) := by
  constructor
  · intro l hl
    have ht := h.tame l θ hl
    have hd : TameAt β (fun x => fderiv ℝ g x (0, 1)) (l, θ) := by
      simpa only [one_mul] using! ht.fderiv.clm_apply (.const (.const ‖((0 : Label), (1 : ℝ))‖))
    refine ((((B.label hl).mono_budget β.base_le).prodMk (.const (.const ‖θ‖))).comp_left hd).congr ?_
    filter_upwards [ht.sm_if trivial] with i h
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      ((h.of_le (m := 1) (by simp)).eventually (by simp))] with l hl
    exact ((hl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ l).prodMk (hasDerivAt_id _))).deriv
  · intro l hl
    refine h.support _ (hl.mono fun h => h.1) (hl.mono fun h => ?_)
    by_contra! e
    exact h.2 (read_zero e θ)

def Both (q : Inlet) (d : ℝ) (n : ℕ) (f : WaveFn) (g : SeamData) :=
  Force d n f ∩ {m | ∀ l ∈ q.labels, Musical m n (fun θ => g (l, θ))}

def playIn (s : Half) (q : Inlet) (d : ℝ) (n : ℕ) (f : WaveFn) (g : SeamData) :=
  let m := sInf (Both q d n f g)
  sing (anti m n) fun j =>
    Jetty.prescribed q s d (notes m f j) (readNote g (Trig.node j))

def Silent (q : Inlet) (g : SeamData) := ∀ l ∈ q.labels, ∀ θ, g (l, θ) = 0

theorem incoming (hs : B.side = .back)
    (hf : B.H.Source β n f) (hg : B.h.Record β n g) (spread : 1 ≲[β] B.q.spread) :
    let w : Hy WaveFn := playIn B.side B.q B.d n f g
    B.H.Air β n w ∧ B.H.Plays w f ∧
      Ev (∀ l ∈ B.q.labels, ∀ θ, w (B.entrance l, θ) = g (l, θ)) ∧
      Ev (∀ P, Past P → P (-2 * B.h.L) → darkWave B.d P f → Silent B.q g → darkWave B.d P w) := by
  intro w
  obtain ⟨m, hm, eq⟩ := cutoff (Both B.q B.d n f g) (by
    obtain ⟨k, hk⟩ := hf.musical
    obtain ⟨t, ht⟩ := hg.musical
    exact ⟨max k t, (hk.and ht).mono fun h =>
      ⟨fun z hz => (h.1 z hz).mono (le_max_left ..),
       fun l hl => (h.2 l hl).mono (le_max_right ..)⟩⟩)
  let a : Hy (Notes m) := fun j => Jetty.prescribed B.q B.side B.d (notes m f j)
    (readNote g (Trig.node j))
  have hw : Ev (w = sing (anti m n) a) := eq.mono fun e => by
    dsimp only [w, playIn]
    rw [e]
  have p := fun j : Trig.Index m =>
    B.prescribe spread (B.H.load hf j) (B.note_ink hg (Trig.node j))
  obtain ⟨reg, hp⟩ := B.H.play (v := a) (hm.mono fun h => h.1) (fun j => (p j).1)
    (fun j => (p j).2.1) hw
  refine ⟨reg, hp, ?_, ?_⟩
  · have h : Ev (∀ j l, l ∈ B.q.labels →
        a j (B.entrance l) = readNote g (Trig.node j) l) := ev_all fun j => (p j).2.2
    filter_upwards [h, hm, hw] with i h hm e l hl θ
    simp only [e, sing, fun j => h j l hl]
    exact anti_eq (hm.2 l hl) θ
  · have h : Ev (∀ j P, Past P → P (-2 * B.h.L) → darkWave B.d P f → Silent B.q g →
        B.R.darkAmp P (a j)) := by
      refine ev_all fun j => ?_
      filter_upwards [B.dark (p j).1 hs, (p j).2.1, (p j).2.2] with i h he hd P hp hp' hf hg
      exact h P hp hp' (fun z hz h => (he z hz).trans (hf z hz h _))
        (fun l hl => (hd l hl).trans (read_zero (hg l hl) _))
    filter_upwards [h, hw] with i h e P hp hp' hf hg
    rw [e]
    exact B.R.lower _ fun j => h j P hp hp' hf hg

lemma receives : Receives Inlet.receive := by
  unfold Inlet.receive
  refine @Classical.epsilon_spec _ Receives ⟨playIn .back, ?_⟩
  intro h β d n G hd f hf g hg spread
  exact incoming ⟨h, .back, d, G, hd⟩ rfl hf hg spread

/-! ## Transfer of bounds -/

section

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transfer {U C : Hy (Set X)}
    {f : Hy (X → E)} (ht : Fenced β C f)
    (h : Ev (∀ x ∈ U, f =ᶠ[𝓝 x] 0 ∨
      (ContDiffAt ℝ ∞ f x ∧ ∃ y ∈ C, ∀ k, jnorm k f x = jnorm k f y))) :
    Fenced β U f where
  smooth := h.mono fun h x hx => (h x hx).elim (fun e => contDiffAt_const.congr_of_eventuallyEq e) And.left
  bounded := by
    filter_upwards [ht.bounded, h] with i ht h k
    obtain ⟨M, hM⟩ := ht k
    refine ⟨max M 0, fun x hx => ?_⟩
    rcases h x hx with e | ⟨_, y, hy, he⟩
    · rw [jnorm_congr e, jnorm_zero_fun]
      exact le_max_right _ _
    · rw [he]
      exact (hM y hy).trans (le_max_left ..)
  jet x hx k := by
    rcases ev_or.mp (h.mp (hx.mono fun hx h => h x hx)) with e|h
    · exact JetAt.zero.congr e
    · obtain ⟨sm, h⟩ := ev_and.mp h
      obtain ⟨y, hy⟩ := ev_exists.mp h
      have ht := ht.tame y (hy.mono fun hy => hy.1)
      have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
      exact ⟨sm.mono fun h => h.of_le hk, .trans
        (.of_le (.of_forall (jnorm_nonneg _ _ _)) (hy.mono fun h => (h.2 k).le)) (ht.jet k).bound⟩

theorem translate {f : X → E} {x a : X} (h : f =ᶠ[𝓝 x] fun y => f (y + a))
    (k : ℕ) : jnorm k f x = jnorm k f (x + a) := by
  rw [jnorm_congr h]
  simp only [jnorm, jnormWithin, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right]

end

open scoped Real
variable {T : ℝ}

def stripe (T : ℝ) : Hy (Set (V 4 × ℝ)) := B.thick T ×ˢ Icc 0 (2 * π)

theorem thick_floor (T : ℝ) : Ev (B.thick T ⊆ B.R.floor) :=
  (B.thick_prop T).mono fun h _ hx => ⟨(h _ hx).2.2, (h _ hx).1⟩

lemma thick_bound {x : Hy (V 4)} (hx : Ev (x ∈ B.thick T)) : ‖x‖ ≲[β] 1 := by
  obtain ⟨z, hz⟩ := ev_exists.mp hx
  have a := (B.g.pier.chart (hz.mono fun h => dia_mono B.hd.2.le h.1.2)).mono_budget β.base_le
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (hz.mono fun h => le_of_eq (congrArg _ h.2.symm))) a.val

theorem floor_music (h : B.H.Air β n f) :
    ∃ m, Ev (∀ x ∈ B.R.floor, Musical m n (fun θ => B.R.WE f (x, θ))) :=
  let ⟨_, hm⟩ := h.musical
  ⟨_, hm.mono fun h _ hx => h _ hx.1⟩

theorem stripe_tame (ht : T < B.d) (h : B.H.Air β n f) :
    Fenced β (B.stripe T) (B.R.WE f) := by
  obtain ⟨m, hm⟩ := B.floor_music h
  refine Fenced.compact ?_ ((B.compact_thick ht).mono fun h => h.prod isCompact_Icc)
  intro p hp
  have hy : TameAt .base id p.2 :=
    .of_compact isCompact_Icc (fun _ _ => contDiffAt_id) (hp.mono fun h => h.2)
  have k := tame_pair (B.thick_bound (hp.mono fun h => h.1)) hy.val
  have hx := k.fst.mono_budget β.base_le
  have hw (j : Trig.Index m) : TameAt β (fun x : V 4 × ℝ => Trig.wt j x.2) p :=
    (tame_map k.snd (Trig.trig_wt j).contDiff).mono_budget β.base_le
  have ht' (θ : ℝ) : TameAt β (fun x => B.R.WE f (x.1, θ)) p :=
    hx.comp_left (B.thick_tame T (Interior.unscale (h.axis θ)) p.1 (hp.mono fun h => h.1))
  have hs : TameAt β
      (fun x => ∑ j : Trig.Index m, Trig.wt j x.2 • B.R.WE f (x.1, Trig.node j)) p := by
    refine JAt.sum fun j _ => ?_
    simpa only [one_mul] using (hw j).smul (ht' (Trig.node j))
  refine hs.congr ?_
  filter_upwards [hm, hp, B.H.valid, B.thick_floor T] with i h hp G e
  filter_upwards [continuous_fst.continuousAt.eventually
    (G.floor_open.eventually_mem (e hp.1))] with x hx
  exact ((h _ hx).trig.reconstruct _).symm

theorem edge_support (ht : T < B.d) (h : B.H.Air β n f)
    (p : Hy (V 4 × ℝ)) (hp : Ev (p.1 ∈ B.q.overlap T)) (hn : Ev (B.R.WE f p ≠ 0)) :
    ∃ l : Hy Label, Near (𝓝 0) (B.q.size l) ∧ Ev (B.q.On B.side l p.1) := by
  have hx : Ev (p.1 ∈ B.q.c.diamond B.d) :=
    hp.mono fun h => B.q.c.diamond_mono ht.le h.1
  have hz : Ev (punct B.d (B.q.c.toChart p.1)) := by
    filter_upwards [hx, hn, h.vertex, B.H.valid] with i hx hn h G
    have hz := G.g.toChart_mem G.top hx
    exact ⟨hz, lt_of_le_of_ne (rad_nonneg _) fun e => hn (h _ hz e.symm _)⟩
  have ha : B.H.active (B.q.c.toChart p.1) := by
    by_contra hn'
    exact ev_not.mp hn ((h.support _ hz hn').mono fun h => h _)
  obtain ⟨l, hl, he⟩ := (B.g.active_iff _ ((B.H.valid.and hz).mono fun h =>
    ⟨dia_mono h.1.top h.2.1, h.2.2⟩)).mp ha
  refine ⟨l, hl, ?_⟩
  filter_upwards [he, hx, B.H.valid] with i he hx G
  exact (G.g.right_inv (B.q.c.diamond_mono G.top hx)) ▸ he

theorem edge (ht : T < B.d) (h : B.H.Air β n f) :
    B.h.WaveAt T n β B.side (B.R.WE f) := by
  have hopen : Ev (IsOpen (B.q.overlap T \ B.thick T)) := by
    filter_upwards [B.g.core, B.H.valid, B.compact_thick ht] with i g G hc
    exact (g.overlap_open (ht.le.trans G.top)).sdiff hc.isClosed
  have off : Ev (∀ p, p.1 ∈ B.q.overlap T \ B.thick T → B.R.WE f p = 0) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    by_contra hn
    obtain ⟨_, _, he⟩ := B.edge_support ht h p (hp.mono fun h => h.1) (ev_not.mpr hn)
    obtain ⟨_, a, hp, he⟩ := ((B.thick_of_on ht.le).and (hp.and he)).exists
    exact hp.2 (a _ hp.1 _ he)
  obtain ⟨m, hm⟩ := B.floor_music h
  refine ⟨transfer (B.stripe_tame ht h) ?_, ⟨m, ?_⟩, B.edge_support ht h⟩
  · filter_upwards [B.H.clear h, off, hm, hopen, B.thick_floor T, B.H.valid]
      with i hc off h hopen e G p hp
    by_cases hx : p.1 ∈ B.thick T
    · have hx' := e hx
      obtain ⟨k, hk⟩ := shift_exists p.2
      refine Or.inr ⟨hc _ hx', p + (0, k • (2 * π)), ⟨by simpa using hx, hk⟩, translate ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually (G.floor_open.eventually_mem hx')]
        with x hx'
      rw [Prod.mk_add_mk, add_zero]
      exact ((h _ hx').trig.periodic.zsmul k x.2).symm
    · left
      filter_upwards [continuous_fst.continuousAt.eventually (hopen.eventually_mem ⟨hp, hx⟩)]
        with x hx using off x hx
  · filter_upwards [off, hm, B.thick_floor T] with i off h e x hx
    by_cases ht' : x ∈ B.thick T
    · exact h _ (e ht')
    · exact Musical.zero.congr fun θ => (off (x, θ) ⟨hx, ht'⟩).symm

end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Stream
