module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Compare.Passage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Iterate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Frozen.Compare

open Analysis.AsymptoticField
open Set hiding center
open Packet Compact
open scoped FastCol FastPack

variable [Scale]

open ElasticDrive Leg
open Ride (Kit Run Solver)
open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub, map_zero → lzero
open ElasticDrive.BoreBounds (aim)

/-! ## Estimates on both legs -/

lemma covered (l : Leg) (μ) : l.range ⊆ Column (active μ) :=
  fun _ hx => front_active μ (Leg.not_right hx.2.1 (by tfast))

lemma majorant_here (b) {l : Leg} {x} (hx : x ∈ l.range) :
    majorant b x.2 = peak :=
  ite_eq_left hx.2.2

lemma upstream {x} (hx : x ∈ past.door) : ZLeft ‖B‖ (Frame.z x) := by
  rw [hx.1]
  exact ⟨by rw [norm_neg]; tfast, past.enter.2⟩

variable {w : Width} {f : Qpkt}

lemma velocity_runs (hs : CompactSym w f) (h : Ride.VelBounds f) : Runs w f where
  compact := hs
  cost x hx _ :=
    (h.bound _ x hx (mem_zPatch_self x)).mono (by cost_le)
  pre x hx hr := by
    have hl : ZLeft edge (Frame.z x) := hr.2.1
    exact (h.pre _ (hl.mono (by tfast)) x hx (mem_zPatch_self x)).mono (by cost_le)

lemma velocity_entrance (h : Ride.VelBounds f) : Entrance past f (.const tiny) :=
  fun x hx hr => (h.up _ (upstream hr) x hx (mem_zPatch_self x)).mono
    (by cost_le [zGain_pos (Frame.z x), zGain_le (Frame.z x)])

lemma mass_runs {b} (h : Ride.MassBounds (majorant b) f) (l) :
    Pays l f (.const density) := by
  intro x hx hr
  have hf := h.core _ _ (not_right hr.2.1 (by tfast)) x hx (mem_qPatch_self x)
  rw [majorant_here b hr] at hf
  exact hf.mono (by cost_le)

lemma mass_entrance {b} (h : Ride.MassBounds (majorant b) f) :
    Entrance past f (.const tiny) := by
  intro x hx hr
  have hf := h.up _ _ (upstream hr) x hx (mem_qPatch_self x)
  rw [majorant_here b (past.door_subset hr)] at hf
  exact hf.mono (by cost_le)

lemma undamped (l : Leg) : l.range ⊆ Column (Iio Bw) := by
  intro x hx
  rcases Leg.reach_end hx.2.1 with h | h
  · exact h.trans (cpowN_pos _)
  · exact col_lt (cpowN_pos _).le (h.trans_lt (by tfast))

lemma drift_free (l : Leg) (x : Kit Qpkt) (r : Run Qpkt) :
    Agree l.range (x.w r) 0 :=
  (x.w_left r).mono (undamped l)

lemma equilibrium_agree [Challenge] [ElasticDrive.Base] [DPop] [KPop]
    [BaseLaw] [DPopBounds] [KPopBounds] (b) (l : Leg) :
    Agree l.range (Base.m b) (pop b) := by
  intro i y hy hr
  obtain rfl | hi := eq_or_ne i 0
  · have hd : popD y.2 = 0 := by
      by_contra hn
      exact (show ‖K‖⁻¹ < 1 by tfast).not_ge
        ((one_le_gap hr.2.2).trans (DPopBounds.short _ hn))
    have hk : n0 b y.2 = popK b y.2 := by cases b <;> simp [n0, hd]
    rw [BaseLaw.m_apply_center b hy ((hr.1.trans l.short).trans_lt (by tfast)), hk]
    exact ((popFits b).profile.value hy).symm
  · rw [(BaseLaw.m_base b).only i hi, pop, speedPkt_sole _ _ hi]

variable {g h : Qpkt}

lemma move {l : Leg} (he : Agree l.range (f + g) 0) :
    Agree l.range f (-g) := by
  simpa only [add_sub_cancel_right, zero_sub] using he.sub (.refl _ g)

lemma move_error {x : Scene} {p} {l : Leg} {c}
    (he : Agree l.range (travel f + x.adv f + g + h) 0)
    (hg : Pays l g c) (hp : Pays l (h - p) c) :
    Pays l (x.error f p) c := by
  apply via (move (g := g + (h - p)) ?_) (hg.add_same hp).neg
  rw [Scene.error, ← add_assoc _ _ p, ← add_sub_assoc, ← add_sub_assoc,
    add_right_comm _ p, add_sub_cancel_right, ← add_assoc]
  exact he

/-! ## Grating -/

variable [Elastic] [GratingSpectrum]

section
variable [GrateGood] {s : State} {μ : Bool} (hs : s.Trial μ w)
include hs

lemma injection_compact (b) : CompactSym w (injection s b) := by
  cases b
  · exact (GrateGood.compile hs.input.gr.toGrateShape).inject.compact
  · exact CompactSym.zero

/-- No plate grating contributes here, by detuning. -/
lemma truncated (l : Leg) (b) :
    Agree l.range (injection s b) (feed (forcing s b)) := by
  cases b
  case spin => rw [injection, forcing, lzero]
  case core =>
    intro i y hy hr
    rw [injection, forcing]
    by_cases hi : Label.isD i
    · rw [GrateGood.feed_zero (kp s.gr) i (by rw [kp_apply, ite_eq_right hi.not_isK]),
        TrigonometricField.zero_apply]
      by_contra hn
      have d := injection_detune hs .core hy hn
      exact plate_off w hy.2 hr.2.2 hi (d.le.trans w.zMax_le)
    have e : (s.gr - kp s.gr) i = 0 := by
      rw [Pack.sub_apply, kp_apply, sub_eq_zero]
      split
      · rfl
      next hk =>
        by_contra hn
        obtain him | rfl | rfl := hs.input.gr.modes i hn
        · exact hk him
        · exact hi Label.isD_plate
        · exact hi (by simp)
    have h := GrateGood.feed_zero _ _ e
    rw [lsub, Pack.sub_apply, sub_eq_zero] at h
    rw [h]

lemma compiled (b) : Compilation w (forcing s b) :=
  compilation (forcing_sharp hs b).macro (forcing_sharp hs b).proj

lemma frost_cost (b) : Clocked (frost (forcing s b)) density := by
  have h : Clocked (frost (forcing s b)) (‖B‖ * (inputSize / ‖K‖)) := by
    apply Clocked.via_fiber
    intro r i z
    exact (compiled hs b).frost_local i _ (r.dom z) ((forcing_bound hs b).sat r.ht i)
  exact h.weaken (by tfast)

lemma injection_cost (b l) : Pays l (injection s b) (.const density) :=
  via (truncated hs l b) (((compiled hs b).inject.size (forcing_bound hs b) |>.mono
    (show _ ≤ Cost.const density by cost_le)).restrict (subset_univ _))

lemma frost_match (b) :
    Holds (injection s b - frost (forcing s b)) (.const (density * gain)) := by
  apply via ((truncated hs center b).sub (.refl _ _))
  apply WOver.toP
  let cost := GratingSpectrum.gain.had (‖B‖ • Cost.const (inputSize / ‖K‖))
  refine WOver.mono ?_ (show cost ≤ _ by cost_le)
  intro y hy hr i
  have hz : ‖Frame.z y‖ < GratingSpectrum.radius i := by
    refine hr.1.trans_lt ?_
    unfold GratingSpectrum.radius; split <;> tfast
  unfold cost
  rw [Cost.eval_had, Cost.eval_smul]
  exact (compiled hs b).inject.approx (forcing_bound hs b) i y hy hz

end

/-! ## One particle study at a trial -/

/-- Indices for an individual particle comparison. -/
structure Study where
  s : State
  μ : Bool
  w : Width
  b : Bank
  valid : s.Trial μ w

variable [ElasticDrive.Base] [Vacuum] [Solver]

namespace Study

variable (a : Study)

def kit := a.s.kit a.b
def run := a.s.run a.μ a.b
def rr := a.kit.rr a.run
def pressure := liftQ (a.s.p a.b)

/-- Set up the comparison. Remember the pressure is the K model, not prescribed. -/
def x : Scene where
  b := a.b
  w := a.w
  p := liftQ (aim a.s a.b)
  g := injection a.s a.b
  F := frost (forcing a.s a.b)
  u := a.run.du
  v := a.run.dv
  s := a.kit.s a.run
  dm := a.run.dm

def residual := a.kit.residual a.run

omit [Solver] in
lemma free : Ride.Free a.kit := (a.s.drive a.b).free _

lemma s_eq : a.x.s = 2 * a.kit.Y * a.x.v := congrArg _ (a.free.v_eq _)

/-! ### Identifying equations from the residuals -/

lemma D_local (l : Leg) (f : Qpkt) :
    Agree l.range (a.kit.D a.run f) (travel f + a.x.adv f) := by
  rw [a.free.D_eq, Kit.adv_expand]
  refine (Agree.refl _ _).add ?_
  simpa only [zero_mul, add_zero] using!
    (Agree.refl _ (a.x.adv f)).add ((drift_free l a.kit a.run).mul_right (dq f))

lemma axial_residual (l : Leg) :
    Agree l.range a.residual.du
      (travel a.x.u + a.x.adv a.x.u + a.rr * dz a.kit.dY + gz a.pressure) := by
  have e : a.kit.fz = -gz a.pressure := rfl
  rw [residual, a.free.axial, a.free.Du_eq, a.free.Z_eq, e, sub_neg_eq_add]
  refine Agree.add (Agree.add ?_ (.refl _ _)) (.refl _ _)
  exact ((drift_free l a.kit a.run).add (a.D_local l a.x.u)).trans (.of_eq (zero_add _))

lemma spin_residual (l : Leg) :
    Agree l.range a.residual.dv
      (travel a.x.s + a.x.adv a.x.s + a.rr * da a.kit.dY + da a.pressure) := by
  have e : a.kit.fa = -da a.pressure := rfl
  rw [residual, a.free.angular, a.free.Z_eq, e, sub_neg_eq_add]
  exact ((a.D_local l a.x.s).add (.refl _ _)).add (.refl _ _)

section
variable [KPop]

lemma mass_local (l : Leg) (he : Agree l.range (Base.m a.b) (pop a.b)) :
    Agree l.range (a.kit.m a.run) a.x.m := by
  have hi := observed_eq a.s a.μ a.b
  rw [Scene.m, show a.x.obs = observed a.s a.μ a.b from rfl]
  refine Agree.trans ?_ (he.add (.refl _ _))
  rw [hi, add_sub_cancel]
  exact .refl _ _

lemma dm_residual (l : Leg) (he : Agree l.range (Base.m a.b) (pop a.b)) :
    Agree l.range a.residual.dm
      (travel a.x.dm + (dz (a.x.m * a.x.u) + da (a.x.m * a.x.v))) := by
  refine ((a.free.mass_left _).mono (undamped l)).trans ((Agree.refl _ _).add ?_)
  have h := a.mass_local l he
  exact ((h.mul_right _).dz l.range_open).add (h.mul_right _).da

end

/-! ### Using estimates from the solve -/

variable [ActiveLaw]

lemma good : Ride.Good a.μ a.w (majorant a.b) a.kit a.run :=
  ActiveLaw.good a.valid a.b

lemma solved (l : Leg) :
    a.residual.All (fun f => Agree l.range f 0) :=
  ⟨a.good.equation.du.mono (covered ..), a.good.equation.dv.mono (covered ..),
   a.good.equation.dm.mono (covered ..)⟩

lemma area (l) :
    Pays l a.kit.dY (.kr (‖A‖ / ‖K‖ * ‖D‖ ^ 500) (‖A‖ * ‖D‖ ^ 500)) :=
  fun y hy _ => a.good.ready.area.bound _ y hy (mem_zPatch_self y)

lemma radial (l : Leg) :
    Pays l a.rr (.const (‖A‖ * ‖D‖ ^ 520)) :=
  fun y hy hr => a.good.rr.band _ _ hr.2.2 y hy (mem_qPatch_self y)

lemma gap (l) : Pays l (a.x.v - a.x.s) (.const (‖A‖ * ‖eps‖)) := by
  have hy : Pays l (2 * a.kit.Y - 1) (.const (Real.exp (-0.30))) := by
    rw [Kit.Y, mul_add, add_sub_right_comm, two_mul a.kit.dY]
    exact ((a.good.ready.old.Y.restrict (subset_univ _)).add
      ((a.area l).add (a.area l))).mono (by cost_le)
  have hv : Pays l a.x.v (.const motion) := fun y hy _ =>
    (a.good.dv.bound _ y hy (mem_zPatch_self y)).mono (by cost_le)
  rw [a.s_eq, ← neg_sub, ← sub_one_mul]
  exact (hy.mul hv).neg.mono (by cost_le)

variable [BoreLaw] [ElasticLaw]

omit [ActiveLaw] in
lemma pressure_axial (l) :
    Pays l (gz a.pressure - dz a.x.p) (errorCost ka) := by
  have face := a.valid.bore.face a.b
  have hs := face.p.good.macro.sub (aim_sharp a.valid a.b).macro.red
  have h := vert_liftQ.wOver (face.approx.gz hs.z)
  simp only [vert_liftQ.gz, lsub, vert_liftQ.dz, gz_red] at h
  exact (h.toP.restrict (subset_univ _)).mono (by cost_le)

omit [ActiveLaw] in
lemma pressure_spin (l) :
    Pays l (da a.pressure - da a.x.p) (errorCost ‖A‖) := by
  have h := (vert_liftQ.wOver (a.valid.bore.face a.b).approx).da
  simp only [lsub, vert_liftQ.red, da_red] at h
  exact (h.toP.restrict (subset_univ _)).mono (by cost_le)

variable [GrateGood] [Challenge] [DPop] [KPop] [BaseLaw] [DPopBounds] [KPopBounds]

lemma setting : Setting a.x where
  p_left := (aim_sharp a.valid a.b).liftQ.left
  p_cost := (aim_bound a.valid a.b).liftQ
  p_compact := (aim_sharp a.valid a.b).macro.compactLift
  g_compact := injection_compact a.valid a.b
  F_compact := (compiled a.valid a.b).frost_compact
  F_cost := frost_cost a.valid a.b
  frost := frost_match a.valid a.b
  injection := injection_cost a.valid a.b
  detune _ _ hy hn := (injection_detune a.valid a.b hy hn).le.trans a.w.zMax_le
  du := velocity_runs a.good.sym.du a.good.du
  ds := velocity_runs a.good.spin_sym a.good.s
  dv := velocity_runs a.good.sym.dv a.good.dv
  gap := a.gap
  dm_compact := a.good.sym.dm
  mass := mass_runs a.good.dm
  u_in := velocity_entrance a.good.du
  s_in := velocity_entrance a.good.s
  dm_in := mass_entrance a.good.dm
  axial l :=
    move_error ((a.axial_residual l).symm.trans (a.solved l).du)
      (((a.radial l).mul ((a.area l).axial a.good.ready.sym.dY)).mono (by cost_le))
      (a.pressure_axial l)
  angular l :=
    move_error ((a.spin_residual l).symm.trans (a.solved l).dv)
      (((a.radial l).mul (a.area l).da).mono (by cost_le)) (a.pressure_spin l)
  cont l := move ((a.dm_residual l (equilibrium_agree a.b l)).symm.trans (a.solved l).dm)

end Study

/-! ## Conclusion -/

variable [KPop]

-- Local defeq barrier for the formulas below
attribute [local irreducible] aim den vel turn kp

lemma prediction (a : Study) : predicted a.s a.b = a.x.F + a.x.fields := by
  rw [Scene.fields, Scene.press, ladd]
  change a.x.incident + (den _ _ + vel _) = _
  change den a.x.b a.x.p + a.x.F + _ = _
  rw [add_comm _ a.x.F, add_assoc, add_assoc]
  rfl

omit [KPop] in
lemma rotation (a : Study) : swirl a.x.p = a.x.turn := by
  rw [swirl, ← ladd]
  rfl

variable [ActiveLaw] [BoreLaw] [ElasticLaw]
variable [GrateGood] [Challenge] [DPop] [BaseLaw] [DPopBounds] [KPopBounds]

lemma wave_match : BankComparison := by
  have h : kZone ⊆ center.range := fun _ hx =>
    ⟨hx.1.trans (by tfast), fun hn => hn.1.not_ge hx.1, hx.2⟩
  constructor
  · intro μ w s hs b
    let a : Study := ⟨s, μ, w, b, hs⟩
    change WOver (kp (a.x.obs - predicted a.s a.b)) _ _ _
    rw [prediction]
    exact (a.setting.two_orders.kp_only.restrict h).mono (by cost_le)
  · intro s hs
    let a : Study := ⟨s, false, .narrow, .spin, hs⟩
    change WOver (kp (a.x.s - swirl a.x.p)) _ _ _
    rw [rotation]
    exact (a.setting.spin.kp_only.restrict h).mono (by cost_le)

end HarmonicTransfer.Frozen.Compare

end

/-!
## Comparison step for the frozen approximation
-/

public section
namespace HarmonicTransfer.Frozen
open ElasticDrive

theorem comparison :
    WStep
      (KPopBounds GrateGood
        BoreLaw ElasticLaw ActiveLaw BaseLaw DPopBounds
        ActiveCore Model Formula Moves Sizes BoreAfter)
      (Match : Twist) := by
  filter_upwards
  intros
  have := Compare.wave_match
  exact ⟨match_aux, twist_aux⟩

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes
