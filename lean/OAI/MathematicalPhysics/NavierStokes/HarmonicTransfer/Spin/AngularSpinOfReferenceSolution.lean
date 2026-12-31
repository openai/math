module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.Core
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.SectionDataInPhaseGauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrialLink
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.PacketReadout
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Iterate

/-!
# Angular spin of the reference solution
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

/-!
## Applying the spin theorem on the core

We invoke:

* the resonance certificate from the tuned pressure construction,
* the exact pressure closure of the reference solution,
* the frozen approximations to pressure mismatch and angular momentum.

When applying these, we can restrict their quadratic terms to the leading
waves using weighted estimates.
-/

section

open Packet Label ElasticDrive Frozen ResonanceTuning

variable [Scale]

variable {t : 𝓡} {l : Label}

private lemma hush_err (hl : charge l ≠ 0) :
    (rampWeight t).eval l * Frozen.err ≤ hush t := by
  rw [Wt.charged _ hl, rampWeight_val, hush, amp, As]
  trop

variable [Data] [Sizes]

private lemma kick_tail {p p' : Skt} {M M' : ℝ} (hp : Fee p M) (hp' : Fee p' M')
    (ht : t ∈ timeTile.dom) (hl : charge l ≠ 0)
    (h : Real.exp (10 * Ex.b) * ‖K‖ ^ 2 * (M * M') ≤ Frozen.err) :
    QAt (spinKick p p') t l (hush t) := by
  intro z y hy q hq
  apply le_trans _ (hush_err hl)
  refine (Sizes.spinKick_at ht (pair_fee hp hp' ht l) z y hy q hq).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Wt.nonneg_eval ..)

/-- Dropping the subleading pressure from the quadratic angular kick
is cheap, even with the charge ramp factored out. -/
private lemma drop {p pa : Skt} (hp : Fee p (‖D‖ * ‖A‖))
    (ha : Fee (p - pa) small) (ht : t ∈ timeTile.dom)
    (hl : charge l ≠ 0) :
    QAt (spinKick p p - spinKick pa pa) t l (hush t) := by
  have hb := active_fee hp ha
  rw [← sub_add_sub_cancel _ (spinKick p pa), ← map_sub,
    ← sub_apply, ← map_sub]
  intro z y hy q hq
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (kick_tail hp ha ht hl (by unfold small; trop) z y hy q hq)
    (kick_tail ha hb ht hl (by unfold small; trop) z y hy q hq))

variable [Capacity] [Binding.Data]

variable [Elastic] [DirectMap] [Vacuum] [BoreAfter]
  [Base] [GratingSpectrum] [Ride.Solver] [Frozen.Match] [Twist]

/-- Thus we come within `hush` of the two frozen equations. -/
private theorem played {r : State} (hc : r.Core false .narrow) (he : r.mismatch = 0)
    {pa : Skt} (hw : Wave r.Pk (kp r.gr) pa) :
    Played r.Pk (kp r.gr) pa (r.spin .spin) := by
  have hz : r.psi = 0 := by rw [← norm_eq_zero, ← BoreAfter.norm hc, he, norm_zero]
  have hd := hc.trial.input
  refine ⟨⟨hw, hd.Pk.macro, hd.kp, ?_⟩, ?_⟩
  · intro t ht l hl hb z
    have h := fair (Match.active hc hw.close) l ht z
    rw [hz, zero_sub, Pack.neg_apply, TrigonometricField.neg_apply, norm_neg,
      Pack.add_apply, Pack.add_apply, Pack.smul_apply, hb, smul_zero, add_zero] at h
    exact h.trans (hush_err hl)
  · intro t ht l hl y hy q hq hq'
    have hk : isK l := by by_contra h; exact hl (charge_eq_zero h)
    have h := Twist.approx hc (((t, edge), y), q) ⟨⟨⟨ht, trivial⟩, hy⟩, hq⟩
      ⟨(norm_cpowN _).le, hq'⟩ l
    classical
    rw [kp_apply, ite_eq_left hk, Cost.eval_const] at h
    have d := drop hd.pk_le hw.close ht hl edge y hy q hq
    have e : torque r.Pk - twist r.Pk pa = spinKick r.Pk r.Pk - spinKick pa pa :=
      add_sub_add_left_eq_sub ..
    rw [← sub_add_sub_cancel _ (torque r.Pk), e]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.trans (hush_err hl)) d)

end

/-!
## Building the spin law

We identify the streams in the reference solution with those in the
post-core propagation argument. There is a small convention issue:
the dynamics works with a *static reference*, i.e., its
slope couplings omit derivatives of the reference radius.
Thus in applying the surface calculus we actually hold that reference
radius axially constant. This is harmless: the references only differ
far beyond the support of the velocity perturbations and slope couplings.

Finally, restricted to the support of the corresponding densities,
the received core signal and the propagation theorem give precisely
the exit profiles needed on each bank.
-/

open ElasticDrive

section Install
open Ride Packet Compact

variable [Scale]

private abbrev areaSize := Real.exp (-0.4295)

private lemma vel {f} (h : VelBounds f) : ‖f‖ ≤ Boat.coarse :=
  h.norm.trans (by trop)

private lemma area {f} (h : AreaBounds f) : ‖f‖ ≤ areaSize := by
  have g := WOver.norm (w := pWeight)
    (fun x hx _ => h.bound _ x hx (mem_zPatch_self _))
  exact g.trans (by trop)

private lemma early {f} (h : VelBounds f) {x} (hx : x ∈ qSlab.dom) (hu : x ∈ undamped) :
    ‖ev x f‖ ≤ Boat.leftCost * zGain (Frame.z x) := by
  rcases z_trichotomy (norm_nonneg mid) (Frame.z x) with hl | hz | hr
  · exact (h.up _ (hl.mono (by trop)) x hx (mem_zPatch_self _)).norm_ev.trans
      (by trop [zGain_pos (Frame.z x)])
  · exact ((norm_ev_le ..).trans (vel h)).trans (by unfold zGain zSpan; trop [hz])
  · exact False.elim (hu hr)

private def near : Set Coord := Column {z | ‖z‖ < ‖L0‖}
private def far : Set Coord := Column {z | ‖emissionTimescale‖ < ‖z‖}

private lemma far_open : IsOpen far := isOpen_lt continuous_const Frame.z.continuous.norm

/-- In products supported in the near zone we can interchange factors
that agree there. -/
private lemma exchange {U : Set Coord} {f g h : Qpkt} (hfg : Agree (near ∩ U) f g)
    (hh : Agree far h 0) : Agree U (f * h) (g * h) := by
  apply Agree.of_ev
  intro x hx hu
  rw [map_mul, map_mul]
  by_cases hn : ‖Frame.z x‖ < ‖L0‖
  · rw [hfg.ev_eq hx ⟨hn, hu⟩]
  rw [hh.ev_eq hx ((show ‖emissionTimescale‖ < ‖L0‖ by trop).trans_le (le_of_not_gt hn)),
      map_zero, mul_zero, mul_zero]

variable [ElasticDrive.Base] [GratingSpectrum] [Vacuum] [Solver]

/-- At a single bank. This bundles some regularity and the inputs
that will let us use the ideal surface dynamics. -/
private structure Launch (s : State) (b : Bank) : Prop where
  good : Ride.Good false .narrow (majorant b) (s.kit b) (s.run false b)
  regular : s.Regular b
  face : BoreBounds.Face false .narrow s b
  real : (s.run false b).All ElasticDrive.IsReal

/-- This uses the axially constant reference radius. -/
private def boat (s : State) (b : Bank) : Boat where
  b := (s.run false b).du
  v := (s.run false b).dv
  Y := liftQ (Base.axisRef b) + (s.kit b).dY
  P := liftQ (s.p b)

namespace Launch

variable (s : State) (b : Bank)

local notation "k" => s.kit b
local notation "r" => s.run false b
local notation "w" => boat s b

omit [Solver] in
private lemma free : Free k := (s.drive b).free _

private lemma u : (k).u r = speed + (w).b := (free ..).u_eq _
private lemma v : (k).v r = (w).v := (free ..).v_eq _

private lemma D (f) : (k).D r f = (w).move f + (w).drift * dq f := by
  rw [Kit.D, u, v, add_mul, ← add_assoc]; rfl

private lemma radius : (w).Y = liftQ (Base.axisRef b) + (k).dY := rfl

private lemma dryD (f) : Agree undamped ((k).D r f) ((w).move f) := by
  rw [D]
  have h : Agree undamped (w).drift 0 :=
    ((k).w_left r).mono fun _ hx => lt_of_not_ge fun hz =>
      hx ((show ZRight ‖mid‖ Bw from ⟨by trop, cpowN_pos _⟩).of_le hz)
  simpa using (Agree.refl undamped ((w).move f)).add (h.mul_right (dq f))

private lemma short {s b} (h : Launch s b) : Agree far (s.kit b).dY 0 := by
  intro i x hx hf
  change liftQ (s.dY b) i x = 0
  rw [liftQ_apply _ _ hx]
  exact h.regular.dY_short _ _ hx.1 hf

variable [Challenge] [KPop] [DPop] [BaseLaw]

private lemma dt_Y : dt (w).Y = dt (k).dY := by
  rw [radius, map_add, ← vert_liftQ.dt, BaseLaw.axisRef_dt, map_zero, zero_add]

private lemma dz_Y : dz (w).Y = dz (k).dY := by
  rw [radius, map_add, ← vert_liftQ.dz, BaseLaw.axisRef_dz, map_zero, zero_add]

private lemma da_Y : da (w).Y = da (k).dY := by
  rw [radius, map_add, ← vert_liftQ.da, Sole.da_eq (BaseLaw.axisRef_base _).only,
    map_zero, zero_add]

/-- Material derivative of the area coordinate agrees (slopes agree,
and no speed derivative). -/
private lemma H : (k).H r = (w).H := by
  have d : dq (k).dY = 0 := dq_liftQ _
  rw [Kit.H, D, (free ..).Z_eq, d, mul_zero, add_zero]
  rw [Boat.H, Boat.move_def, Boat.move_def,
    travel_apply, travel_apply, dt_Y, dz_Y, da_Y]

private lemma same_Y : Agree near (k).Y (w).Y := by
  rw [Kit.Y, radius]
  refine Agree.add ?_ (.refl _ _)
  intro i x hx h
  change liftQ (Base.Yref b) i x = liftQ _ i x
  rw [liftQ_apply _ _ hx, liftQ_apply _ _ hx]
  by_cases hi : i = 0
  · subst i
    exact BaseLaw.Yref_axisRef _ hx.1 h
  rw [(BaseLaw.Yref_base b).only i hi, (BaseLaw.axisRef_base b).only i hi]

variable {s b} (h : Launch s b)
include h

private lemma close : ‖2 * (w).Y - 1‖ ≤ Boat.coarse := by
  have hm := (vert_liftQ.norm _).trans (BaseLaw.axisRef_close b)
  rw [map_sub, two_mul, map_add, liftQ_one] at hm
  rw [radius, mul_add, add_sub_right_comm, two_mul, two_mul]
  trop [hm, area h.good.ready.area]

private lemma unit : IsUnit (2 * (w).Y) :=
  near_unit (h.close.trans_lt (by trop))

/-- This is why we can transport with the `Boat` instead of
the original fields: they have exactly the same spin. -/
private lemma spin : (k).s r = (w).s := by
  rw [Kit.s, Boat.s, v]
  have g := exchange (U := Set.univ)
    (((same_Y s b).mul_left 2).mono Set.inter_subset_left) h.regular.run_short.dv
  exact Pack.ext fun i => TrigonometricField.ext fun x hx => g i x hx trivial

private lemma angular :
    (k).D r (w).s + (k).rr r * da (w).Y = -da (w).P := by
  rw [← h.spin, da_Y, ← (free ..).Z_eq]
  exact h.good.azimuthal rfl

/-- Radial acceleration coefficient agrees before damping in the near zone.
Elsewhere it will be multiplied by zero anyway. -/
private lemma rr : Agree (near ∩ undamped) ((k).rr r) (w).rr := by
  have inv := ((same_Y s b).mul_left 2).inverse
    (near_unit h.good.ready.near) h.unit
  rw [Kit.rr, H, v]
  refine Agree.sub (Agree.sub ?_ ?_) (.refl _ _)
  · exact (inv.mono Set.inter_subset_left).mul ((dryD s b _).mono Set.inter_subset_right)
  · exact ((inv.mono Set.inter_subset_left).mul_right _).pow _

/-- Fit the pre-damping surface equations. -/
private lemma pulls : (w).Pulls undamped := by
  refine ⟨h.unit, ?_, ?_⟩
  · have mov : (w).move ((k).u r) = (w).move (w).b := by
      rw [u, map_add]
      simp [Boat.move_def, travel_apply, dt_speed, dz_speed, da_speed]
    have e : (k).D r ((k).u r) + (k).rr r * dz (k).Z = -gz (w).P :=
      h.good.horizontal rfl
    rw [← e, ← mov, dz_Y, (free ..).Z_eq]
    refine ((dryD s b _).add (exchange h.rr ?_)).symm
    simpa using h.short.dz far_open
  · rw [← h.angular, da_Y]
    refine ((dryD s b _).add (exchange h.rr ?_)).symm
    simpa using h.short.da

/-- Ready for the phase transfer — combining these dynamical identities
with the needed bounds and structure of the reference solution. -/
private lemma route : (w).Route where
  toPulls := h.pulls
  quiet_z := by
    rw [Boat.kz, dz_Y]
    exact h.good.silent.du.add (h.good.ready.dY_silent.dz.mul_left _)
  quiet_a := by
    rw [Boat.ka, Boat.s, da_Y]
    exact (h.good.silent.dv.mul_left _).add (h.good.ready.dY_silent.da.mul_left _)
  small hx hu := max_le (early h.good.du hx hu) (early h.good.dv hx hu)
  angular_full := ⟨(k).rr r, by rw [← D, h.angular]⟩
  comp_b := h.good.sym.du
  comp_v := h.good.sym.dv
  comp_Y :=
    (BaseLaw.axisRef_macro _).compactLift.add h.good.ready.sym.dY
  macro_Y :=
    (vert_liftQ.isMacro (BaseLaw.axisRef_macro _)).add (vert_liftQ.isMacro h.face.dY.good.macro)
  macro_P := vert_liftQ.isMacro h.face.p.good.macro
  real := by
    have vreal : star (w).v = (w).v := h.real.dv
    have yreal : star (k).dY = (k).dY := (vert_liftQ.good h.face.dY.good).real
    rw [Boat.s, star_mul', vreal, star_mul', star_ofNat,
      radius, star_add, yreal, ← vert_liftQ.star, (BaseLaw.axisRef_base _).real]
  small_b := vel h.good.du
  small_v := vel h.good.dv
  close := h.close
  small_t := by rw [dt_Y]; exact (dt_bound _).trans (by trop [area h.good.ready.area])
  small_z := by rw [dz_Y]; exact (dz_bound _).trans (by trop [area h.good.ready.area])
  small_a := by rw [da_Y]; exact (da_bound _).trans ((area h.good.ready.area).trans (by trop))

end Launch

open BroadInversion.Ray

variable [Elastic] [Capacity] [KPop] [DPop] [Challenge] [BaseLaw] [KBands]
  [ActiveLaw] [SolverLaw] [GrateGood] [KPopBounds] [DPopBounds] [BankPopBounds]

/-- Occupancy implies the band condition from the background population.
So `spin_exit` and `core_exit` will apply. -/
private lemma staffed {s : State} (h : s.Trial false .narrow) (hp : Programmed .narrow s.gr)
    {b} {x} (hx : x ∈ frameRange)
    (he : exit ((s.kit b).m (s.run false b)) x ≠ 0) : n0 b x.q ≠ 0 := by
  let m := (s.kit b).m (s.run false b)
  intro h0
  apply he
  have hx' := point_mem hx
  have hm := (EquippedProof.relative h hp b).m endZ x.q _ hx'.1 ⟨ZNear.refl _ _, QNear.refl _⟩
  have hl : Packet.lift m (point x) = 0 := by
    apply norm_le_zero_iff.mp
    refine norm_lift_apply_le hx' (fun i => ?_)
    have := hm i
    rw [Cost.eval_const, h0, norm_zero, mul_zero] at this
    exact this
  change cre (Packet.lift m (point x)) = 0
  rw [hl, map_zero]

end Install

open Frozen ResonanceTuning

public theorem buildLaw :
    WStep (WaveLaw ExactLaw BoreAfter Twist Frozen.Match Moves Sizes Frozen.Model Formula Tail
      Dispersion.Exact Binding.Frequency Binding.Law Coupling.Theory
      ReferenceLaw ActiveLaw ActiveCore ElasticLaw BoreLaw BaseLaw
      Rectification.TunedLaw Ride.SolverLaw GrateGood KPopBounds BankPopBounds KBands DPopBounds
      Dispersion.Law)
      (: Law) := by
  filter_upwards
  intros
  constructor
  intro b x ht hy hq he
  have hx : x ∈ frameRange := ⟨⟨⟨ht, hy⟩, hq⟩, trivial⟩
  have tune := Rectification.TunedLaw.tuned (nominal_mem_box .narrow)
  rw [← ReferenceLaw.input] at tune
  have h := ReferenceLaw.core.trial
  have hp := staffed h tune.programmed hx he
  have launch : Launch origin b := {
    good := ActiveLaw.good h b
    regular := ActiveCore.regular ReferenceLaw.core ReferenceLaw.feed b
    face := h.bore.face b
    real := ActiveLaw.real h b
  }
  have hs : origin.spin b = (boat origin b).s := launch.spin
  have rate := launch.regular.spin_rate
  rw [hs] at rate ⊢
  cases b with
  | core => exact launch.route.core_exit rate hx hp
  | spin =>
    obtain ⟨pa, hw⟩ := WaveLaw.cert.mp (tune.shining rfl)
    have hg := (played ReferenceLaw.core ExactLaw.exact hw).sound
    rw [hs] at hg
    exact (launch.route.broadcast rate hg).spin_exit hx hp

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
