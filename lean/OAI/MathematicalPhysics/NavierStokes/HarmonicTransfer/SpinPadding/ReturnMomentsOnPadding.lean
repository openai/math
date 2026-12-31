module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.Compare
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalSolver.HorizontalSolverService
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Return moments on padding; final assembly

Here we relate the normalized padding solves to the physical serves.

In particular, the density entering the physical computation is
very close to the one of the padding solve times the physical
amplitude. For their error, the continuity equation gives a
tiny bound by the startup cost law itself.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set HamiltonJacobi Packet ElasticDrive Wall
open scoped FastPack FastCache

variable [Scale]

/-! ## Readings: formula and prices -/

lemma VPale.along {v k f w a} (hv : VPale w v k) (hk : 1 ≤ k) (hf : Pale w f a) :
    Pale w (along v f) (k * ‖K‖ * a) := by
  rw [along_apply]
  exact (hf.dt.add ((hv.1.mul hf.dz).add (hv.2.mul hf.da))).mono (by cost_le [hk, hf.nonneg])

/-- Velocity and bending under one budget. -/
structure Account (w : Width) (Y : Qpkt) (v : V) (k : ℝ) : Prop where
  near : Near Y
  velocity : VPale w v k
  rr : Pale w (rr Y v) k

/-- The service moments as packets; linear in density. -/
def readings (Y : Qpkt) (v : V) (m : Qpkt) : Mom :=
  (intQ m, intQ (m * v.1), -red (intQ (m * rr Y v)))

lemma readings_sub (Y v m m') :
    readings Y v m - readings Y v m' = readings Y v (m - m') := by
  simp only [readings, map_sub, sub_mul, Prod.mk_sub_mk, neg_sub']

lemma Account.mom {Y m v w k} (h : Account w Y v k) (hm : RMacro w m) :
    (Restore.motion v m).mom (playQ Y) = readings Y v m := by
  rw [Motion.mom, Motion.j, Motion.g, Restore.mass, Restore.u, Restore.radial_accel v m h.near,
    ← Ride.Kit.playQ_mul, ← Ride.Kit.playQ_mul, ← ContinuousLinearMap.map_neg]
  rw [hm.macro.t.sumQ_playQ, (hm.mul (rm h.velocity.1)).macro.t.sumQ_playQ,
    (hm.mul (rm h.rr)).neg.macro.t.sumQ_playQ, map_neg, map_neg]
  rfl

structure MomPale (w : Width) (r : Mom) (k : ℝ) : Prop where
  n : Pale w r.n k
  j : Pale w r.j k
  g : Pale w r.g k

lemma Account.record {Y v m w} {k a b : ℝ} (h : Account w Y v k) (hm : Pale w m a)
    (hn : a ≤ b) (hj : a * k ≤ b) :
    MomPale w (readings Y v m) b :=
  ⟨(vert_intQ.pale hm).mono hn, (vert_intQ.pale (hm.mul h.velocity.1)).mono hj,
    (vert_intQ.pale (hm.mul h.rr)).red.neg.mono hj⟩

variable [Challenge]

structure MomClear (r : Duo Mom) (k : ℝ) : Prop where
  n : Clear (fun w => (r w).n) k
  j : Clear (fun w => (r w).j) k
  g : Clear (fun w => (r w).g) k

lemma MomClear.const {r k} (h : MomPale .narrow r k) : MomClear (fun _ => r) k :=
  ⟨.const h.n, .const h.j, .const h.g⟩

lemma MomClear.small {r : Duo Mom} {k} (h : ∀ w, MomPale w.width (r w) k) :
    MomClear r (‖duoGap‖⁻¹ * k) :=
  ⟨.small (fun w => (h w).n), .small (fun w => (h w).j), .small (fun w => (h w).g)⟩

lemma MomClear.sub {r s a b c} (h : MomClear r a) (g : MomClear s b) (hl : max a b ≤ c) :
    MomClear (r - s) c :=
  ⟨(h.n.sub g.n).mono hl, (h.j.sub g.j).mono hl, (h.g.sub g.g).mono hl⟩

namespace Actual

variable [AxisymmetricTransport] [LayoutPkt] [Vacuum] (b : Block) (i : Strip) (p : Post) (w : World)

/-- The population version of the readings (without dust, source error,
or subtraction of the bed). -/
def live :=
  readings (rows b i p w).Y (rows b i p w).v (popQ b i * (rows b i p w).m)

def bedReadings :=
  readings (AxisymmetricTransport.Y b i)
    (axial (AxisymmetricTransport.u b i)) (AxisymmetricTransport.m b i)

-- Helpers here share the laws for the final actual step.

variable [Layout] [KPop] [DPop] [PadPop] [LayoutPktLaw] [BedProfile]
variable [LayoutBounds] [BedEst]

/-! ## Bed contribution -/

omit [Challenge] [LayoutPkt] [Vacuum] [Layout] [KPop] [DPop]
  [PadPop] [LayoutPktLaw] [BedProfile] [LayoutBounds] in
lemma bed_acc : Account .narrow (AxisymmetricTransport.Y b i)
    (axial (AxisymmetricTransport.u b i)) ‖P‖ := by
  refine ⟨AxisymmetricTransport.Y_near .., ⟨(BedEst.base_u ..).pale (AxisymmetricTransport.norm_u ..),
    Pale.zero.mono (by tfast)⟩, ?_⟩
  rw [← AxisymmetricTransport.rr_eq_hj, AxisymmetricTransport.lane_rr]
  exact (AxisymmetricTransport.base_rr ..).pale ((AxisymmetricTransport.norm_rr ..).trans (by tfast))

abbrev mote := Real.exp (-2e33)

section

omit [Vacuum] [LayoutBounds]

lemma dust {w} :
    Pale w (AxisymmetricTransport.m b i - popQ b i * (rootData b i).m) mote := by
  have a := BedEst.base_masked b i
  have m := BedEst.base_m b i
  have p := LayoutPktLaw.pop_base b i
  apply (m.toBase.sub (p.toBase.mul a.toBase)).pale
  rw [(m.sole.sub (p.sole.mul a.sole)).norm]
  refine TrigonometricField.norm_le fun x hx => ?_
  rw [Pack.sub_apply, p.sole.mul_apply, TrigonometricField.sub_apply,
    TrigonometricField.mul_apply, BedProfile.m_apply b i hx,
    LayoutPktLaw.pop_apply b i hx, ← sub_mul, AxisymmetricTransport.amplitude, norm_mul]
  have h := le_trans (norm_at_le _ 0 x) (BedEst.norm_masked b i)
  rw [← map_sub, add_sub_cancel_left, norm_algebraMap']
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans
    (AxisymmetricTransport.norm_dust.trans (by tfast))

lemma mass {w} : Pale w (AxisymmetricTransport.m b .pad) (prad (-1.9)) :=
  have h := ((LayoutPktLaw.pop_base b .pad).pale (LayoutPktLaw.pop_pad_norm b)).mul
    (Design.root_calm b .pad).mass
  sub_add_cancel (AxisymmetricTransport.m b .pad) (popQ b .pad * (rootData b .pad).m) ▸
    ((dust b .pad).add h.widen).mono (by tfast)

lemma record :
    MomClear (fun _ => bedReadings b .pad) (prad (-0.9)) :=
  .const ((bed_acc b .pad).record (mass b) (by tfast) (by tfast))

end

omit [Challenge] [LayoutPkt] [Vacuum] [Layout] [KPop] [DPop]
  [PadPop] [LayoutPktLaw] [BedProfile] [LayoutBounds] in
lemma root_cont : (rootData b i).continuity = 0 := by
  rw [Root.continuity, Design.root_vel, cont]
  change _ + da (_ * 0) = 0
  rw [mul_zero, map_zero, add_zero, mul_comm]
  exact BedEst.masked_eq ..

omit [Challenge] [AxisymmetricTransport] [Vacuum] [BedProfile] [LayoutBounds] [BedEst] in
lemma pop_cont (v m) : cont v (popQ b i * m) = popQ b i * cont v m := by
  rw [cont_eq, cont_eq, along_mul, along_apply v (popQ b i), dot, grad_fst, grad_snd,
    LayoutPktLaw.pop_dt, LayoutPktLaw.pop_dz, (LayoutPktLaw.pop_base b i).sole.da_eq,
    mul_zero, mul_zero, add_zero, add_zero, zero_mul, zero_add, mul_assoc, ← mul_add]

variable [SceneRule] [Reference] [Template.Law] [Post.TargetLaw]
  [BedLaneLaw]
  [Birth] [Factory.Law]

namespace OnPad

variable {b p} (h : OnPad b p)
include h

/-! ## Density error -/

lemma response : Factory.Response b .pad (nom b .pad) ceiling p w :=
  (open_nom _ _ h.pair).response p h.post w

omit [Birth] [Factory.Law] in
lemma account : Account w.width (rows b .pad p w).Y (rows b .pad p w).v (Real.exp 1e30) := by
  have hy : Graph w.width (rows b .pad p w).Y := h.cable.wet_graph (h.cable.perturb w)
  have hv : VPale w.width (rows b .pad p w).v crude :=
    ⟨h.cable.clear_v.1.pale w, h.cable.clear_v.2.pale w⟩
  have a := hv.along (by tfast) hy.pale
  have d := hv.along (by tfast) a
  refine ⟨hy.near, hv.mono (by tfast), ?_⟩
  exact (((d.mul hy.gi).sub ((a.mul hy.gi).pow 2)).sub (hv.2.pow 2)).mono (by tfast)

lemma dust_error :
    Pale w.width (density b .pad p w - popQ b .pad * (rows b .pad p w).m) (Real.exp (-1e33)) := by
  let v := (rows b .pad p w).v
  let m := (rows b .pad p w).m
  let rho := density b .pad p w
  let m₀ := (rootData b .pad).m
  let rho₀ := AxisymmetricTransport.m b .pad
  let n := popQ b .pad
  have a := h.account w
  have r := h.response w
  have e : (Factory.actual b .pad (nom b .pad) p w).v = v := vel ..
  have hn : RMacro w.width n := rm ((LayoutPktLaw.pop_base ..).pale le_rfl)
  have hs : Good w.width ((rho - n * m) - (rho₀ - n * m₀)) := by
    rw [sub_sub_sub_comm, ← mul_sub]
    exact r.fill.good.sub (hn.mul_good (h.cable.wet w univ).m)
  have hb : cont v m = 0 :=
    (eq_univ (h.cable.wet w _).continuity).trans (root_cont ..)
  have ht : cont v (rho - n * m) = p.targetFM w := by
    unfold n
    rw [cont_sub, pop_cont, hb, mul_zero, sub_zero, ← e]
    exact r.fill.eqn
  have d := dust b .pad (w := w.width)
  have j : RMacro w.width (rho - n * m) :=
    sub_add_cancel (rho - n * m) (rho₀ - n * m₀) ▸ hs.rm.add (rm d)
  have g : Charted v := e ▸ r.bump.toNice.charted
  have t := Toll.twist .density (by tfast) g a.velocity.tagged hs.silent d.bound
    (by rw [Twist.op, ht]; exact (h.targets.markM.bound.all w).mono (by cost_le))
  exact (from_tag j t).mono (by tfast)

end OnPad

attribute [local instance] applied
variable [Spool]
variable (hf : ∀ b i, FastPair b i → Spool.solve b i = Factory.serve b i (nom b i))
include hf

namespace OnPad
variable {b p} (h : OnPad b p)
include h

/-! ## Service returns -/

lemma reading :
    Spool.returnMom b .pad p w =
      readings (rows b .pad p w).Y (rows b .pad p w).v (density b .pad p w) -
        bedReadings b .pad := by
  have y : playQ (rows b .pad p w).Y = p.Y b .pad w :=
    h.targets.playY w
  have z : Spool.solve b .pad p w =
      Restore.motion (rows b .pad p w).v (density b .pad p w) := by
    rw [hf _ _ h.pair, ← vel]
    rfl
  have z₀ : AxisymmetricTransport.motion b .pad = Restore.motion
    (axial (AxisymmetricTransport.u b .pad)) (AxisymmetricTransport.m b .pad) := by
    rw [Restore.motion, axial]
    simp only [map_zero]
    rfl
  rw [Spool.returnMom, Post.returnMom, z, z₀, ← y]
  have rho₀ := rm (mass b (w := .narrow))
  have rho : RMacro w.width (density b .pad p w) :=
    sub_add_cancel (density b .pad p w) (AxisymmetricTransport.m b .pad) ▸
      ((h.response w).fill.good.rm.add rho₀.widen)
  exact congrArg₂ (· - ·) ((h.account w).mom rho) ((bed_acc _ _).mom rho₀)

lemma balance :
    MomClear (Spool.returnMom b .pad p - live b .pad p) (prad (-0.5)) := by
  rw [← add_sub_cancel_right (Spool.returnMom b .pad p - live b .pad p) (fun _ => bedReadings b .pad)]
  refine (MomClear.small (k := Real.exp (-9e32)) (fun w => ?_)).sub (record b) (by tfast)
  rw [Pi.add_apply, Pi.sub_apply, h.reading w hf, sub_right_comm, sub_add_cancel, live,
    readings_sub]
  exact (h.account w).record (h.dust_error w) (by tfast) (by tfast)

lemma returns : Applied.Return b p := by
  let q (w) := rows b .pad p w
  let n := popQ b .pad
  let r := Applied.run b p
  have j (w) : P • intQ (n * ((r w).m * (r w).u)) = (live b .pad p w).j := by
    change P • intQ (n * ((q w).m * (P⁻¹ • (q w).v.1))) = _
    rw [← mul_assoc, mul_smul_comm, LinearMapClass.map_smul_of_tower, smul_inv_smul₀ Pne]
    rfl
  have g (w) : red (intQ (((P ^ 2) • n) * Applied.load b p w)) = -(live b .pad p w).g := by
    change red (intQ (((P ^ 2) • n) * ((q w).m * (q w).run.rr (q w).Y))) = - -_
    rw [Slice.rr, ← mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      inv_pow, smul_inv_smul₀ (pow_ne_zero _ Pne), neg_neg]
  have m := h.balance hf
  refine ⟨?_, m.n.bound, ?_, ?_⟩
  · have e : Applied.noise b p = p.mark := funext fun w => by
      change p.targetY b .pad w - _ = _
      rw [Post.targetY, Post.area, Scene.Ybase, Pi.add_apply, ← add_assoc, add_sub_cancel_left]
    rw [e]
    exact h.targets.mark.mono (by tfast)
  · unfold n r at j
    simp only [j]
    exact m.j.bound
  · unfold n at g
    simp only [g, ← sub_eq_add_neg]
    exact m.g.bound

end OnPad

theorem returns : Applied.ReturnLaw :=
  ⟨fun _ hp => (spin hp).returns hf, fun _ hp => (cap hp).returns hf⟩

end Actual
end HarmonicTransfer.SpinPadding

/-! ## Horizontal spool assembly

Paper II A16.4. Produce horizontal solver for provisional smooth lanes
and estimates on actual padding. This comes after defining the Scene
trial space and before solving release.

There's just one spool for a construction. We have solvers in three
regimes; here simply dispatch on track.
-/

namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField HamiltonJacobi ElasticDrive Wall HorizontalSolver Ride Wake

theorem makeActual :
    WStep (BaseLaw LayoutPktLaw LayoutBounds BedEst BedLaneLaw BedProfile
      Factory.Law Post.TargetLaw SceneLaw SceneEngineLaw SolvedLaw Template.Law
      WallLaw InertiaLaw Pad.FullFormula Pad.OriginPad Ideal.FullSpec
      Loading BirthLaw CastFullLaw TransportLaw Dispatch SlowSpool)
      (Spool HorizontalSolver.Formula Spool.Law
       Applied Applied.InputLaw Applied.CompareLaw : Applied.ReturnLaw) := by
  filter_upwards
  intros
  let f (b : Block) (i : Strip) :=
    if track b i = .compact then HorizontalSolver.solve b i
    else if h : track b i = .slow then (SlowSpool.exists_solver b i h).choose
    else Factory.serve b i (Actual.nom b i)
  let spool : Spool := ⟨f⟩
  let := Actual.applied
  refine ⟨spool, ⟨?_⟩, ⟨?_⟩, Actual.applied, Actual.inputs, Compare.result, Actual.returns ?_⟩
  · intro b i hc
    change f b i = _
    simp only [f, ite_eq_left hc]
  · intro b i
    change Service b i (f b i)
    dsimp only [f]
    split <;> rename_i hc
    · exact HorizontalSolver.service hc
    split <;> rename_i hs
    · exact (SlowSpool.exists_solver b i hs).choose_spec
    · exact (Actual.open_nom b i ⟨hc, hs⟩).service
  · intro b i h
    change f b i = _
    simp only [f, ite_eq_right h.1, dite_eq_right h.2]

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
