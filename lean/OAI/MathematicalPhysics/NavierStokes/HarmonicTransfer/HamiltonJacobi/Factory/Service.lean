module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DataEstimatesForDetunedLanes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Dynamics

/-!
# Detuned response on packets

From a nominal narrow solver validating trials in all worlds, get actual solutions
and shifts in each world, and density with desired continuity residual.
Also estimate their startup costs.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section

namespace HamiltonJacobi.Factory

variable [AxisymmetricTransport]
variable {b : Block} {i : Strip} {C : ℝ}

omit [AxisymmetricTransport] in
theorem tagged {x} (h : BaseQ x) (hn : ‖x‖ ≤ C) : Tagged x C :=
  (h.pale hn (w := .narrow)).bound

variable [BedEst]

theorem bed_m_cont [BedLaneLaw] {v} {u} (h : VMacro v u)
    (hs : VSilent (u - axial (AxisymmetricTransport.u b i))) :
      Good v (cont u (AxisymmetricTransport.m b i)) := by
  have du := (h.sub bed_vel_macro).good hs
  have m : RMacro v (AxisymmetricTransport.m b i) := base_macro _ (BedEst.base_m b i)
  rw [← sub_zero (cont ..), ← AxisymmetricTransport.zero_cont b i]
  exact du.cont_diff m

variable [BedLaneLaw] [Challenge] [Vacuum] [ElasticDrive.Reference]

variable {o : Post → PacketPerturbation} {p : Post} {w : World}

theorem respond [SceneRule] [Post.TargetLaw]
    (h : Open b i o C) (hp : p ∈ Post.box b i) (w : World) :
    Response b i o C p w := by
  have d := Post.TargetLaw.fields h.track_ne p hp
  have a := (h.trial p hp w).bump
  have ev := a.goodV.silent.add (h.early p hp).vel
  have es := a.goodδ.silent.add (h.early p hp).shift
  rw [sub_add_sub_cancel] at ev es
  refine ⟨a, ⟨ev, es⟩, ?_⟩
  exact a.toNice.fill ((d.markM.good w).sub (bed_m_cont a.toNice.vm ev))

namespace Response

local notation "oA" => actual b i o p w
local notation "mA" => density b i o p w

variable (r : Response b i o C p w) (d : Post.Targets p b i)
include r

omit [BedLaneLaw] [ElasticDrive.Reference] in
theorem macro_density : RMacro w.width mA := by
  rw [← sub_add_cancel mA (AxisymmetricTransport.m b i)]
  exact r.fill.good.rm.add (base_macro _ (BedEst.base_m b i))

include d

theorem source : Good w.width (p.targetFM w - cont (oA).v (AxisymmetricTransport.m b i)) :=
  (d.markM.good w).sub (bed_m_cont r.bump.toNice.vm r.early.vel)

omit [BedLaneLaw] in
theorem start : VSilent ((oA).k - AxisymmetricTransport.k b i) := by
  have n := r.bump.near
  have y : Silent ((oA).Y - AxisymmetricTransport.Y b i) := by
    change Silent (p.targetY b i w - _)
    rw [Post.targetY, add_sub_cancel_left]
    exact d.area.silent w
  have h := earlyV.mp ((n.early (AxisymmetricTransport.Y_near b i) y).mom (earlyV.mpr r.early.vel))
  change VSilent (mom (oA).Y (vel (oA).Y (oA).k) - _) at h
  rw [n.mom_vel] at h
  exact h

open Post

/-- Startup cost for momentum. Toll estimate needs the area and force inputs,
plus early bed momentum (independent of any post marks). -/
theorem tag_velocity (hC : C ≤ loud) : VTagged (oA).v (loud ^ 10) := by
  have bk : VTagged (AxisymmetricTransport.k b i) loud := by
    have nk : ‖AxisymmetricTransport.k b i‖ ≤ loud := by
      rw [← sub_add_cancel (AxisymmetricTransport.k b i) (axial (AxisymmetricTransport.u b i))]
      have hb : ‖axial (AxisymmetricTransport.u b i)‖ ≤
        ‖P‖ := by unfold axial; spend2 [AxisymmetricTransport.norm_u b i]
      spend2 [AxisymmetricTransport.norm_k_sub b i, hb]
    exact ⟨tagged (AxisymmetricTransport.base_k_fst b i) ((norm_fst_le _).trans nk),
      tagged (by rw [AxisymmetricTransport.k_snd]; exact .zero) ((norm_snd_le _).trans nk)⟩
  have Y : Tagged (p.targetY b i w) loud := by
    have u : Fits _ loud := d.area.mono (by tfast)
    refine (tagged (BedEst.base_Y b i) ?_).add_same (u.bound.all w)
    rw [← norm_two_Q]
    exact (AxisymmetricTransport.Y_near b i).g_le.trans (by cost_le)
  have bp := BedEst.base_p b i
  have G : VTagged (gpred (AxisymmetricTransport.p b i)) loud := by
    constructor
    · rw [gpred_fst, bp.sole.gz_eq]
      exact tagged bp (by cost_le [BedEst.norm_p b i])
    · rw [gpred_snd, bp.sole.da_eq]
      exact tagged .zero (by spend2)
  have tg : VTagged (oA).res loud := by
    rw [r.bump.force]
    have f : VFits _ loud := d.forces.mono (by tfast)
    exact ⟨G.1.neg.add_same (f.1.bound.all w), G.2.neg.add_same (f.2.bound.all w)⟩
  exact (Toll.momentum (by cost_le) r.bump.near rfl r.bump.toNice.charted
    r.bump.curl_small (r.bump.size.trans hC) Y tg (r.start d) bk).2

private theorem pale_aux (hC : C ≤ loud)
    {r₀} (h₀ : ‖AxisymmetricTransport.m b i‖ ≤ r₀) (hr : Real.exp (-2.5e33) ≤ r₀) :
    Pale w.width mA ((loud ^ 10) ^ 6 * r₀) := by
  have n := r.macro_density
  refine ⟨?_, n.macro, n.real⟩
  refine Toll.twist .density (by cost_le) r.bump.toNice.charted (r.tag_velocity d hC)
    r.fill.good.silent (tagged (BedEst.base_m b i) h₀) ?_
  rw [Twist.op, r.fill.eqn]
  exact (d.markM.bound.all w).mono ⟨hr, hr, hr⟩

theorem pale_density (hC : C ≤ loud) :
    Pale w.width mA laneRadius :=
  (r.pale_aux d hC (BedEst.norm_m b i) (by cost_le)).mono (by cost_le)

theorem pale_thin [BedDustLaw] (hC : C ≤ loud) (ha : awake b i = false) :
    Pale w.width mA thinRadius :=
  (r.pale_aux d hC ((BedDustLaw.thin b i ha).trans (by cost_le)) le_rfl).mono (by cost_le)

end Response

variable [SceneRule] [Post.TargetLaw]

theorem Open.discs (h : Open b i o C) (w : World) {p : 𝓡 → Post} (d : Disc p)
    (hp : ∀ x, ‖x‖ < 1 → p x ∈ Post.box b i) :
    PacketPerturbation.Arc w.width (fun x => actual b i o (p x) w) ∧
    Disc (fun x => density b i o (p x) w) := by
  have r := fun x hx => respond h (hp x hx) w
  have a := Post.TargetLaw.arc h.track_ne d hp w
  have u := (h.arc w d hp).bump
    ((Disc.const _).add a.area) ((Disc.const _).add a.forces) (fun x hx => h.trial _ (hp x hx) w)
  exact ⟨u, u.fill (Disc.const _) a.fm (fun x hx => (r x hx).bump.toNice)
    (fun x hx => (r x hx).source (Post.TargetLaw.fields h.track_ne _ (hp x hx)))⟩

end HamiltonJacobi.Factory
end

/-!
## Packet transport inverse for the served lanes

The solution has a saddle (retarded scalar inverse), even when one
forgets the original inputs and just has the velocity along the service.
To get analyticity in this strong form, reconstruct material coordinates
from velocity, using their matching to the bed.
-/

section

namespace HamiltonJacobi.Factory

variable [AxisymmetricTransport]
open Post

section
variable (b : Block) (i : Strip) (v : V)

/- Same change formula as `PacketPerturbation.relocate`, here between a pair
of velocities which needn't be close. -/

def offset :=
  mv (Jac (axial (AxisymmetricTransport.shift b i))) (axial (AxisymmetricTransport.u b i) - v)

/-- Recalled shift. -/
def shift :=
  axial (AxisymmetricTransport.shift b i) + retV v (offset b i v)

def jacDet :=
  det (Jac (shift b i v))

/-- Retarded scalar transport and its spin-twisted companion.
The determinant intertwines the two. -/
def ride (spin : Bool) (f : Qpkt) : Qpkt :=
  if spin then Ring.inverse (jacDet b i v) * ret v (jacDet b i v * f) else ret v f

structure Mounted (w : Width) : Prop where
  vm : VMacro w v
  chart : Charted v
  onto : Onto w v
  material : Material v (shift b i v)
  sh : VMacro w (shift b i v)
  near : NearId (Jac (shift b i v))
  off : VGood w (offset b i v)
  tag : VTagged v (loud ^ 10)

end

variable {b : Block} {i : Strip} {v : V} {w : Width}

namespace Mounted
variable (h : Mounted b i v w)
include h

theorem ar : RMacro w (jacDet b i v) := h.sh.jac.det

theorem small : ‖jacDet b i v - 1‖ < 1 := h.near.det_near

theorem spec (spin : Bool) {f} (hf : Good w f) :
    Good w (ride b i v spin f) ∧
      (if spin then turnOp v (ride b i v spin f) else along v (ride b i v spin f)) = f := by
  cases spin
  · exact h.chart.ret_spec h.onto hf
  rw [ride, ite_eq_left rfl, ite_eq_left rfl]
  have r := h.chart.ret_spec h.onto (h.ar.mul_good hf)
  refine ⟨(h.ar.inverse h.small).mul_good r.1, ?_⟩
  have u := near_unit h.small
  apply u.mul_right_inj.mp
  unfold jacDet at u ⊢
  rw [← h.material.along_det_mul, Ring.mul_inverse_cancel_left _ _ u]
  exact r.2

theorem bounds (spin : Bool) {f r} (hf : Good w f) (tf : Tagged f r) :
    Tagged (ride b i v spin f) (saddleRadius * r) := by
  have hn := (norm_nonneg _).trans tf.norm_const
  have ⟨g, eq⟩ := h.spec spin hf
  have z : Tagged 0 r := WOver.zero.mono (Cost.const_nonneg hn)
  have le : (loud ^ 10) ^ 6 * r ≤ saddleRadius * r := by cost_le [hn]
  apply WOver.mono _ (show Cost.const ((loud ^ 10) ^ 6 * r) ≤ _ from ⟨le, le, le⟩)
  have s : Silent (ride b i v spin f - 0) := g.silent.sub .zero
  rw [← eq] at tf
  split at tf
  · exact Toll.twist .spin (by cost_le) h.chart h.tag s z tf
  · exact Toll.twist .plain (by cost_le) h.chart h.tag s z tf

end Mounted

theorem disc_ride (spin : Bool) {v : 𝓡 → V} {f : 𝓡 → Qpkt}
    (h : ∀ x, ‖x‖ < 1 → Mounted b i (v x) w)
    (g : ∀ x, ‖x‖ < 1 → Good w (f x))
    (dv : Disc v) (df : Disc f) (s : Stable w v) :
    Disc (fun x => ride b i (v x) spin (f x)) := by
  have c := fun x hx => (h x hx).chart
  have o := fun x hx => (h x hx).onto
  cases spin
  · exact s.ret c o g df
  have a : Disc (fun x => offset b i (v x)) :=
    Asymptotic.Disc.mv (Asymptotic.Disc.Jac (Disc.const _)) (Disc.sub (Disc.const _) dv)
  have ar : Disc (fun x => jacDet b i (v x)) :=
    Asymptotic.Disc.det_pair (Asymptotic.Disc.Jac
      (Disc.add (Disc.const _) (s.retV c o (fun x hx => (h x hx).off) a)))
  exact Disc.mul (Disc.inverse ar (fun x hx => (h x hx).small))
    (s.ret c o (fun x hx => (h x hx).ar.mul_good (g x hx)) (Disc.mul ar df))

/-- Recall is exact: for these velocities, the shift is pinned by
comparison to the bed. This point is important because we need
analytic dependence in terms of the velocity, not just the post! -/
theorem recall {δ} (hc : Charted v) (h : Material v δ)
    (hs : VSilent (δ - axial (AxisymmetricTransport.shift b i)))
    (hg : Material (axial (AxisymmetricTransport.u b i)) (axial (AxisymmetricTransport.shift b i))) :
    shift b i v = δ := by
  have e : valong v (δ - axial (AxisymmetricTransport.shift b i)) = offset b i v :=
    (hg.change ..).mp (by rw [add_sub_cancel]; exact h)
  rw [shift, ← e, ← eq_sub_iff_add_eq']
  exact Prod.ext (hc.left hs.1) (hc.left hs.2)

variable [Vacuum] [Challenge] [BedEst] [BedLaneLaw] [ElasticDrive.Reference]
variable {o : Post → PacketPerturbation} {C : ℝ} {p : Post}

theorem Response.mounted {w} (h : Response b i o C p w)
    (d : Targets p b i) (hC : C ≤ loud) :
    Mounted b i (actual b i o p w).v w.width := by
  have n := h.bump.toNice
  have e := recall n.charted n.material h.early.shift (AxisymmetricTransport.shift_material b i)
  have g := (n.vm.sub bed_vel_macro).good h.early.vel
  exact
    { vm := n.vm
      chart := n.charted
      onto := n.onto
      material := e.symm ▸ n.material
      sh := e.symm ▸ n.δm
      near := e.symm ▸ n.close
      off := bed_shift_macro.jac.mv_good (by rw [← neg_sub]; exact g.neg)
      tag := h.tag_velocity d hC }

variable [SceneRule] [Post.TargetLaw]

theorem Open.stable (h : Open b i o C) {w : World} (hw : w.width = .wide)
    {v : 𝓡 → V} (dv : Disc v)
    (hv : ∀ x, ‖x‖ < 1 → ∃ p ∈ Post.box b i, v x = (actual b i o p w).v) :
    Stable w.width v := by
  have goal := World.goal_wide hw
  obtain ⟨u, hc, ho, ha⟩ := h.anchor goal
  rw [hw]
  refine ho.stable hc dv (fun x hx => ?_)
  obtain ⟨p, hp, e⟩ := hv x hx
  rw [e]
  have r := (respond h hp w).bump
  apply ha p hp
  · rw [← hw]
    exact r.toNice.vm
  · exact r.diffV.trans (by cost_le [r.big])

end HamiltonJacobi.Factory
end

/-!
## The strip factory

Assemble physical lanes from a nominal solver; in particular transport
within each served field for inputs in the class required by the strip.
-/

section

namespace HamiltonJacobi.Factory

open Post

def readVelocity (l : Motion) := (deckQ.recover l.u, deckQ.recover l.v)

private theorem read_velocity {w} {v} (h : VMacro w v) (m) :
    readVelocity (Restore.motion v m) = v :=
  Prod.ext (read_play h.1) (read_play h.2)

section
variable {t : Track} {w : Width}

variable [AxisymmetricTransport] {b : Block} {i : Strip}

def back (b : Block) (i : Strip) (spin : Bool) (x : Motion × PhysQ) :=
  playQ (ride b i (readVelocity x.1) spin (deckQ.recover x.2))

theorem Mounted.back_spec {v} (h : Mounted b i v w)
    (ht : t ≠ .compact) (m spin) {r f} (hf : f ∈ Ticket w t r) :
    let l := Restore.motion v m
    (l.op spin (back b i spin (l, f)) = f) ∧
      back b i spin (l, f) ∈ Ticket w t (saddleRadius * r) := by
  obtain ⟨g, tf, e⟩ := ticket ht hf
  obtain ⟨good, eq⟩ := h.spec spin g
  have p : Pale w _ _ := ⟨h.bounds spin g tf, good.macro, good.real⟩
  simp only [back, read_velocity h.vm, Restore.op, eq, e, true_and]
  exact ⟨p.fit_detuned ht, good.silent.playQ⟩

end

open Ride.Kit (playQ_mul playQ_two playQ_sub)

private theorem stitch {x : V} {f} (h : VSilent (x - (f, 0))) :
    TrigonometricField.Silent (playQ x.1 - playQ f) ∧ TrigonometricField.Silent (playQ x.2) := by
  rw [← playQ_sub]
  exact ⟨h.1.playQ, (h.angular rfl).playQ⟩

private theorem jac_grad {x} (h : ‖grad x‖ < 1) :
    ‖TrigonometricField.dz (playQ x)‖ < 1 ∧ ‖Motion.da (playQ x)‖ < 1 := by
  rw [← playQ_dz, ← Restore.da]
  exact ⟨(deckQ.norm_play_le _).trans_lt (lt_of_le_of_lt (norm_fst_le (grad x)) h),
         (deckQ.norm_play_le _).trans_lt (lt_of_le_of_lt (norm_snd_le (grad x)) h)⟩

private theorem Y_small {x} (h : Near x) :
    ‖2 * playQ x - 1‖ ≤ Real.exp (-0.1) := by
  have a := deckQ.norm_play_le (2 * x - 1)
  change ‖playQ (2 * x - 1)‖ ≤ _ at a
  have e : playQ 1 = 1 := deckQ.play_one
  rw [playQ_sub, playQ_mul, playQ_two, e] at a
  apply a.trans
  unfold Near at h
  cost_le [h]

variable [Challenge] [AxisymmetricTransport] [Vacuum]
variable {b : Block} {i : Strip} {o : Post → PacketPerturbation} {C : ℝ}

variable [ElasticDrive.Reference]

private theorem stitch_lane [Birth] {p : Post} {w : World} {v k δ m}
    (ht : track b i ≠ .compact) (d : Targets p b i)
    (hn : Near (p.targetY b i w)) (hv : vel (p.targetY b i w) k = v)
    (force : resid (p.targetY b i w) k = p.targetG b i w)
    (density : cont v m = p.targetFM w)
    (mat : Material v δ) (near : NearId (Jac δ))
    (sv : VSilent (v - (AxisymmetricTransport.u b i, 0)))
      (sd : VSilent (δ - (AxisymmetricTransport.shift b i, 0)))
    (sm : Silent (m - AxisymmetricTransport.m b i))
    (vm : VMacro w.width v) (vt : VTagged v (loud ^ 10))
    (mp : Pale w.width m laneRadius)
    (thin : awake b i = false → Pale w.width m thinRadius) :
    p.Weld b i w (Restore.motion v m) where
  res := by
    simp only [← d.playY, Restore.res v m hn hv, force, density,
      d.playM, d.playZ, d.playA]
    rw [add_right_comm _ (p.scratch w).fz, add_right_comm _ (p.scratch w).fa,
      neg_add_cancel, neg_add_cancel, zero_add, zero_add]
  collar _ _ _ := rfl
  far _ _ _ := rfl
  sil_u := (stitch sv).1
  sil_v := (stitch sv).2
  sil_w := TrigonometricField.Silent.zero
  sil_m := by
    have hi : ¬ (b = .core ∧ i = .rc) := by rintro ⟨rfl, rfl⟩; exact ht rfl
    rw [Scene.inject, ite_eq_right hi, add_zero, Restore.mass, ← playQ_sub]
    exact sm.playQ
  u := (Pale.fit_detuned ⟨vt.1, vm.1.macro, vm.1.real⟩ ht).mono (by cost_le)
  v := (Pale.fit_detuned ⟨vt.2, vm.2.macro, vm.2.real⟩ ht).mono (by cost_le)
  w_fit := TrackFit.zero.mono (Real.exp_pos _).le
  m := mp.fit_detuned ht
  thin ha := (thin ha).fit_detuned ht
  detuned _ := by
    rw [NearId, Jac, add_sub_cancel_left, Prod.norm_def, max_lt_iff] at near
    have ⟨z₁, a₁⟩ := jac_grad near.1
    have ⟨z₂, a₂⟩ := jac_grad near.2
    rw [← d.playY]
    refine ⟨rfl, Y_small hn, playQ δ.1, playQ δ.2, ?_, ?_, z₁, z₂, a₁, a₂, stitch sd⟩
    · rw [Restore.D, mat.fst, map_neg, Restore.u]
    · rw [Restore.D, mat.snd, map_neg, Restore.ang]

variable [SceneRule] [BedEst] [BedLaneLaw] [Post.TargetLaw]

namespace Open
variable (h : Open b i o C)
include h

theorem rig : RigOn (serve b i o) (Post.box b i) := by
  intro p d hp
  apply Disc.pi
  intro w
  have m := h.discs w d hp
  exact Restore.disc m.1.v m.2

theorem weld [Birth] [BedDustLaw] {p} (hp : p ∈ Post.box b i) (w : World) :
    p.Weld b i w (serve b i o p w) :=
  have r := respond h hp w
  have d := TargetLaw.fields h.track_ne p hp
  have n := r.bump.toNice
  stitch_lane h.track_ne d n.near rfl r.bump.force r.fill.eqn n.material n.jac
    r.early.vel r.early.shift r.fill.good.silent n.vm
    (r.tag_velocity d h.ceiling) (r.pale_density d h.ceiling) (r.pale_thin d h.ceiling)

theorem saddle [Birth] [BedDustLaw] (w : World) :
    Saddle w.width (track b i) ((fun p => serve b i o p w) '' Post.box b i) := by
  -- Pointwise inverse, with the boarded packet shift reconstructed.
  have mounted := fun p hp =>
    (respond h (p := p) hp w).mounted (TargetLaw.fields h.track_ne _ hp) h.ceiling
  intro spin
  refine ⟨back b i spin, fun r => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ f hf
    exact (mounted p hp).back_spec h.track_ne (density b i o p w) spin hf
  intro hw x dx hx
  -- Now analyticity in input motion. We can recover a disc of velocity
  -- packets; these velocities all have the anchored transport property.
  -- This validates `disc_ride` which uses that property to recover shifts.
  have dv : Disc (fun z => readVelocity (x z).1) := by
    have f z (hz : ‖z‖ < 1) :
        TrackFit w.width (track b i) (x z).1.u laneRadius ∧
        TrackFit w.width (track b i) (x z).1.v laneRadius := by
      obtain ⟨p, hp, e⟩ := (hx z hz).1
      rw [← e]
      exact ⟨(h.weld hp w).u, (h.weld hp w).v⟩
    exact (recover_disc h.track_ne (fun z hz => (f z hz).1) dx.fst.fst.fst).prodMk
      (recover_disc h.track_ne (fun z hz => (f z hz).2) dx.fst.fst.snd)
  have avail : ∀ z, ‖z‖ < 1 →
      ∃ p ∈ Post.box b i, readVelocity (x z).1 = (actual b i o p w).v := by
    intro z hz
    obtain ⟨p, hp, e⟩ := (hx z hz).1
    exact ⟨p, hp, by simp only [← e, serve, read_velocity (mounted p hp).vm]⟩
  have mount z (hz : ‖z‖ < 1) : Mounted b i (readVelocity (x z).1) w.width := by
    obtain ⟨p, hp, e⟩ := avail z hz
    rw [e]
    exact mounted p hp
  have df := recover_disc h.track_ne (fun z hz => (hx z hz).2.1) dx.snd
  have g := disc_ride spin mount (fun z hz => (ticket h.track_ne (hx z hz).2).1)
    dv df (h.stable hw dv avail)
  exact g.cmap playQ

end Open

theorem proof [Birth] [BedDustLaw] :
    Law where
  service h := ⟨h.rig, fun _ => h.weld, h.saddle⟩
  response h _ := respond h

end HamiltonJacobi.Factory
end

end HarmonicTransfer

namespace HarmonicTransfer.HamiltonJacobi.Factory

theorem wire : WStep (BedEst BedLaneLaw Post.TargetLaw
    Birth BedDustLaw) (: Law) := by
  filter_upwards with p
  intros
  exact proof

end HarmonicTransfer.HamiltonJacobi.Factory

end

end OAI.MathematicalPhysics.NavierStokes
