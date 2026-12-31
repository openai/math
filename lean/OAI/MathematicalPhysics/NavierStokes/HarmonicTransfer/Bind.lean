module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leaf
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub,
  map_neg → c_neg, map_zero → c_zero

/-! ## Setting and hitting the nominal jet target -/

namespace Book

open ElasticDrive

/-- In standalone emission there is no bias. -/
public class DemandIntent [Scale] [Capacity] [Intent] [Demand] : Prop where
  eq (l) (t) (ht : t ∈ timeTile.dom) : cre (Demand.target l t) = Intent.target l t

public theorem demand : WStep (Intent) (Demand : DemandIntent) := by
  filter_upwards
  intros
  obtain ⟨g, hg, hi⟩ := Cap.intent_goal
  let r : Demand := ⟨g, hg⟩
  exact ⟨r, ⟨hi⟩⟩

end Book

namespace Source

open Book Micro VacuumFeedback World

variable [Scale]

section

variable [AxisymmetricTransport] [Vacuum] [Capacity] [Meters] [Shade] [ElasticDrive.Demand]

section

variable [Challenge]
variable [ElasticDrive.Playbook] [Spool] [Release] [SceneRule] [Release.Law] [ElasticDrive.ReadFlight]

theorem virtual_reads {x : Source} (h : x.Closed) :
    Rectification.StateReads (x.s dry).engine
      (ElasticDrive.Demand.target + x.shore.jet (x.s dry)) := by
  obtain ⟨q, hq, e, j⟩ := h.good.result.request
  have r := ElasticDrive.ReadFlight.read hq dry
  have eq : x.jet dry = x.shore.jet (x.s dry) :=
    congrArg (fun y => jet y dry) h.fixed
  simpa only [e, ElasticDrive.Request.arg, j, eq] using r

end

variable [Intent] [Book.DemandIntent] [NoShade]

theorem actual_reads {a : Shore} {s : Scene}
    (h : Rectification.StateReads s.engine (ElasticDrive.Demand.target + a.jet s))
    (l : ObsKey degree) (t : 𝓡) (ht : t ∈ Set.Icc 0 emissionTimescale) :
    cre (readProbe l (ExteriorPotential.cvt .inner (a.y s .inner) (a.f s .inner)) t) +
      (if l.i = 2 ∧ l.k = 0 then U else 0) = Intent.target l t := by
  have tm : t ∈ timeTile.dom := Time.abs_le_mem ((abs_of_nonneg ht.1).trans_le ht.2)
  have early : -emissionTimescale / 2 ≤ t :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cpowN_pos _).le) zero_le_two).trans ht.1
  have e := h l t tm early
  simp only [NoShade.zero, TrigonometricField.zero_apply, map_zero, zero_add, Pi.add_apply,
    TrigonometricField.add_apply, Shore.jet, TrigonometricField.sub_apply,
      map_add, map_sub, DemandIntent.eq l t tm] at e
  have alg {a b c d : 𝓡} (h : a + d = c + (a - b)) : b + d = c := by
    apply add_right_cancel (b := a - b)
    rw [← h, add_right_comm, add_sub_cancel]
  exact alg e

end

/-! ## Column integration -/

/-- Assemble a field (area or pressure) from boundary value and increment. -/
def spine (wall : Skt) (m : physS.FVol) : Vol :=
  liftV wall + mount (recoverVol m)

theorem spine_eq (wall m b i) :
    spine wall m b i = liftV wall b i + mount (recoverVol m) b i := rfl

theorem dq_spine (wall m b i) :
    dq (spine wall m b i) = ((eta : 𝓒) * i.sgn) • recoverVol m b i := by
  rw [spine_eq, c_add, liftV_apply, dq_liftQ, dq_mount, zero_add]

theorem stacked {w : Side → Skt} {m}
    (h : w .inner + totalV (recoverVol m) = w .outer) :
    Stacked (spine (w .inner) m) w where
  seam := (seam_liftV _).add (seam_mount _)
  first := by rw [spine, c_add, StripGridPoint.dip_liftV, first_mount, add_zero]
  last := by rw [spine, c_add, StripGridPoint.dip_liftV, last_mount, h]

/-! ## Kinematics from continuity -/

/-- Mean-mode continuity of the column. -/
def Balance (n j : Skt) : Prop := mean (dt n + dz j) = 0

theorem int_dq_zero {w : Qpkt} (hw : Agree {x | x.2 ∈ qBand.rims} w 0) : intQ (dq w) = 0 := by
  have z {q} (hq : q ∈ qBand.dom) (c : q ∈ qBand.rims) : dipQ q w = 0 := by
    ext k x hx
    rw [dipQ_apply w k hx hq]
    exact hw _ _ ⟨hx, hq⟩ c
  rw [intQ_dq, z qBand.lo_mem qBand.lo_rim, z qBand.hi_mem qBand.hi_rim, sub_self]

theorem total_dq_zero {w : Vol} (hw : ∀ b i, Agree {x | x.2 ∈ qBand.rims} (w b i) 0) :
    totalV (fun b i => dq (w b i)) = 0 := by
  have e : effV (fun b i => dq (w b i)) = 0 := by
    ext1 b
    simp only [effV_apply, effY_apply, totalQ_apply, int_dq_zero (hw _ _), Finset.sum_const_zero,
      c_zero, Pi.zero_apply]
  rw [totalV_apply, e, c_zero]

theorem balance {m j : Vol} (v w : Vol)
    (hw : ∀ b i, Agree {x | x.2 ∈ qBand.rims} (w b i) 0)
    (h : ∀ b i, dt (m b i) + dz (j b i) + da (v b i) + dq (w b i) = 0) :
    Balance (totalV m) (totalV j) := by
  have e : (fun b i => dt (m b i)) + (fun b i => dz (j b i)) +
      (fun b i => da (v b i)) + (fun b i => dq (w b i)) = 0 :=
    funext fun b => funext (h b)
  have s := congrArg totalV e
  simp only [c_add, vert_totalV.dt m, vert_totalV.dz j, vert_totalV.da v,
    total_dq_zero hw, add_zero, c_zero] at s
  simpa only [Balance, c_add mean (_ + _), mean_da, add_zero, c_zero] using congrArg mean s

def Kin (y f : Skt) : Prop := red f = dt y + (U : 𝓒) • dz y

theorem kin_add {y z f g} (h : Kin y f) (k : Kin z g) : Kin (y + z) (f + g) := by
  unfold Kin at *
  simp only [c_add, h, k, smul_add]
  exact add_add_add_comm ..

theorem kin_red (x : Skt) : Kin (red x) (dt x + U • dz x) := by
  unfold Kin
  rw [algebraMap_smul, c_add, ContinuousLinearMap.map_smul_of_tower]
  exact congrArg₂ _ (pd_red ..).symm (congrArg _ (pd_red ..).symm)

theorem kin_current {m j} (h : Balance m j) : Kin (-m) (ContinuationToEmission.current m j) := by
  simp only [Kin, algebraMap_smul, c_neg, smul_neg, ← neg_add]
  exact eq_neg_of_add_eq_zero_left ((ContinuationToEmission.red_current ..).trans h)

/-!
## Sealing the walls

For standalone emission. We solved for two shim pressures and a jet
adjustment. At a fixed point the **actual wall geometry/flux** are
given by the same formulas as in the shim (`a.y`, `a.f`). Read off the
consistency with through-layer integration:
* the difference of wall heights is total column mass, and analogously
  for flux using column current;
* assigning raw pressures by integrating back from the outer vacuum
  output gives also the correct inner vacuum pressure (upon reduction);
* actually the released inner-wall pressure already equals the new
  reduced pressure. This means precisely the new next-to-lane pressures
  were used to solve the lane equations (modulo a veil).
-/

variable [AxisymmetricTransport] [Vacuum]

/-- Unreduced wall pressures. -/
def trace (a : Shore) (s : Scene) (g : physS.FVol) (side : Side) : Skt :=
  let p := ExteriorPotential.pressureOut (a.y s .outer) (a.f s .outer)
  match side with
  | .outer => p
  | .inner => p - totalV (recoverVol g)

variable [Challenge]

/-- Wall information at the fixed point. -/
structure Seal (a : Shore) (s : Scene) (m j g : physS.FVol) : Prop where
  start : a.DryStart
  sound : Shore.Sound .narrow a s
  diY : Silent s.diY
  iF : Silent s.iF
  doY : Silent s.doY
  doF : Silent s.doF
  bore : s.bore = s.engine.dip
  inner : s.ipCorr = a.inner s
  outer : s.opCorr = a.outer s
  chart : Chart s m j g
  mass : Script m AxisymmetricTransport.m
  flux : Script j bedJ
  slope : Script g bedG
  shim : a = shim (totalInk (recoverVol m - AxisymmetricTransport.m)) (totalInk (recoverVol j - bedJ))
    (totalInk (recoverVol g - bedG))

section

variable [Capacity] [Meters] [Spool] [Release] [ElasticDrive.Playbook] [SceneRule] [Release.Law]

theorem Closed.seal [Scripts] [BedLaw] [SceneLaw] {x : Source} (h : x.Closed) :
    Seal x.shore (x.s dry) (x.m dry) (x.j dry) (x.g dry) where
  start := h.start
  sound := h.sound
  diY := (SceneLaw.bounds h.good.result.test).diY.silent dry
  iF := (SceneLaw.bounds h.good.result.test).iF.silent dry
  doY := (SceneLaw.bounds h.good.result.test).doY.silent dry
  doF := (SceneLaw.bounds h.good.result.test).doF.silent dry
  bore := h.good.pressure
  inner := (h.good.result.ip dry).trans (congrArg (fun y => ip y dry) h.fixed)
  outer := (h.good.result.op dry).trans (congrArg (fun y => op y dry) h.fixed)
  chart := h.good.chart dry
  mass := h.good.script_m
  flux := h.good.script_j
  slope := h.good.script_g
  shim := rfl

end

namespace Seal

variable {a : Shore} {s : Scene} {m j g : physS.FVol}
    (h : Seal a s m j g)

include h

theorem inner_pr : a.pr s .inner = boreP s := by
  have e : s.bore = ExteriorPotential.pressure .inner s.engine.iY s.iF + a.inner s :=
    h.bore.trans (congrArg (_ + ·) h.inner)
  rw [boreP, e, Shore.inner, h.start.ip, sub_zero, add_sub_cancel, add_sub_cancel]

theorem y_outer : a.y s .outer = s.oY := by
  have z : a.dy .outer = 0 := by rw [h.shim]; rfl
  rw [Shore.y, z, add_zero]

theorem f_outer : a.f s .outer = s.oF := by
  have z : a.df .outer = 0 := by rw [h.shim]; rfl
  rw [h.sound.f_dry h.start, Shore.preFlux, z, add_zero]

theorem dy : a.dy .inner = -totalInk (recoverVol m - AxisymmetricTransport.m) := by
  rw [h.shim]
  rfl

theorem kin_outer [BedLaw] : Kin (a.y s .outer) (a.f s .outer) := by
  rw [h.y_outer, h.f_outer]
  exact kin_add BedLaw.law.kin_o (kin_red _)

theorem pale_y (e) : Pale .narrow (a.y s e) 1 :=
  ExteriorPotential.graph_pale (h.sound.y e)

section

variable [GratingSpectrum] [Capacity] [AxisymmetricTransport.Quill] [BedLaw] [ExteriorPotential.API]

theorem potential (e) :
    Agree {x | x.1 = Time.start} (red (AxisymmetricTransport.ai e))
      (ExteriorPotential.pot e (a.y s e) (a.f s e)) := by
  suffices ∃ y f, ExteriorPotential.Valid y ∧ Silent (a.y s e - y) ∧ Silent (a.f s e - f) ∧
      Agree {x | x.1 = Time.start} (red (AxisymmetricTransport.ai e)) (ExteriorPotential.pot e y f) by
    obtain ⟨y, f, v, sy, sf, p⟩ := this
    have silent := (ExteriorPotential.all_silent_sub (h.sound.valid e) v sy sf).pot e
    refine p.trans (fun k x hx ht => Eq.symm ?_)
    have tx : Frame.t x = Time.start := ht
    exact sub_eq_zero.mp (silent k x hx (tx.symm ▸ early_start))
  cases e
  · refine ⟨AxisymmetricTransport.iY, AxisymmetricTransport.iF,
      BedLaw.law.valid_iY, ?_, ?_, AxisymmetricTransport.Quill.inner⟩
    · rw [Shore.y, add_assoc, add_sub_cancel_left]
      exact h.diY.add (h.start.dy _)
    · rw [h.sound.f_dry h.start, Shore.preFlux, add_assoc, add_sub_cancel_left]
      exact h.iF.add (h.start.df _)
  · refine ⟨AxisymmetricTransport.oY, AxisymmetricTransport.oF,
      BedLaw.law.valid_oY, ?_, ?_, .of_eq AxisymmetricTransport.Quill.outer⟩
    · rw [h.y_outer, Scene.oY, add_sub_cancel_left]
      exact h.doY
    · rw [h.f_outer, Scene.oF, add_sub_cancel_left]
      exact h.doF

end

section

variable [NarrowOnly]

theorem height (b i) :
    spine (a.y s .inner) m b i = s.Ybase b i +
      (liftV (-totalInk (recoverVol m - AxisymmetricTransport.m)) b i +
        columnInk (recoverVol m - AxisymmetricTransport.m) b i) := by
  simp only [spine_eq, Shore.y, h.dy, h.chart.Ybase, h.mass.columnInk_eq, c_add, Pi.add_apply]
  rw [add_add_add_comm _ (mount0 m AxisymmetricTransport.m b i), add_sub_cancel]

theorem mass_eq : a.y s .inner + totalV (recoverVol m) = a.y s .outer := by
  rw [h.y_outer, Shore.y, h.dy, h.mass.totalInk_eq, neg_sub, add_assoc, sub_add_cancel,
    ← h.chart.inner_Y, sub_add_cancel]

theorem flux_eq :
    a.f s .inner = a.f s .outer + ContinuationToEmission.current
      (totalV (recoverVol m)) (totalV (recoverVol j)) := by
  have e : a.df .inner =
      ContinuationToEmission.current (totalInk (recoverVol m - AxisymmetricTransport.m))
        (totalInk (recoverVol j - bedJ)) := by
    rw [h.shim]
    rfl
  rw [h.f_outer, h.sound.f_dry h.start, Shore.preFlux, e]
  simp only [h.mass.totalInk_eq, h.flux.totalInk_eq, h.mass.trim.totalV, h.flux.trim.totalV,
    ← h.chart.df]
  exact add_sub_cancel ..

theorem outer_pr :
    a.pr s .outer = boreP s + red (totalV (recoverVol g)) := by
  have ej : a.jump = red (totalInk (recoverVol g - bedG)) := by rw [h.shim]; rfl
  calc
    _ = (AxisymmetricTransport.op + s.dop) + a.jump := by
      rw [Scene.dop, h.outer, Shore.outer, h.start.ip, sub_zero,
        ← add_assoc, add_sub_cancel, add_assoc, sub_add_cancel, add_sub_cancel]
    _ = _ := by
      rw [ej, h.slope.totalInk_eq, c_sub, ← h.chart.outer_p, add_assoc, add_sub_cancel, boreP]

variable [ExteriorPotential.API]

theorem inner_trace : red (trace a s g .inner) = boreP s := by
  simp only [trace, c_sub, ExteriorPotential.red_pressureOut, ← h.sound.pr_dry h.start, h.outer_pr,
    add_sub_cancel_right]

theorem pressure (e) : red (trace a s g e) = ExteriorPotential.pressure e (a.y s e) (a.f s e) := by
  cases e
  · rw [h.inner_trace, ← h.inner_pr]
    exact h.sound.pr_dry h.start _
  · exact ExteriorPotential.red_pressureOut ..

theorem reduced (b i) :
    red (spine (trace a s g .inner) g b i) =
      s.pbase b i + red (columnInk (recoverVol g - bedG) b i) := by
  have l : liftV (boreP s) b i = red (liftV (trace a s g .inner) b i) := by
    rw [← h.inner_trace]
    exact (vert_liftV b i).red _
  simp only [spine_eq, c_add, h.chart.pbase, l, h.slope.columnInk_eq, c_sub, add_assoc,
    add_sub_cancel]

end

theorem bound_g (b i) : ‖recoverVol g b i‖ ≤ Real.exp 1e35 :=
  (h.slope.trim b i).print_recover.size.trans (by tfast)

variable [ExteriorPotential.API]

theorem bound_trace (e) : ‖trace a s g e‖ ≤ Real.exp 1e35 := by
  have o := (ExteriorPotential.all_bound (h.sound.valid .outer)
    (h.sound.f .outer).norm).pressureOut.trans
    (show _ ≤ Real.exp 1e35 by tfast)
  cases e
  · exact um_sub o (vert_totalV.norm _ (fun _ => h.bound_g ..))
  · exact o

theorem bound_pressure (b i) :
    ‖spine (trace a s g .inner) g b i‖ ≤ Real.exp limit := by
  rw [spine_eq]
  have l := ((vert_liftV b i).norm _).trans (h.bound_trace .inner)
  have n := (vert_mount b i).norm (recoverVol g) (fun _ => h.bound_g ..)
  exact (um_add l n).trans (by unfold limit; tfast)

variable [BedLaw] [NarrowOnly] [GratingSpectrum] [Capacity] [AxisymmetricTransport.Quill]

theorem side (bal : Balance (totalV (recoverVol m)) (totalV (recoverVol j))) (e) :
    PhysicalExtension.Input e (a.y s e) (a.f s e) (trace a s g e) (AxisymmetricTransport.ai e) where
  valid := h.sound.valid e
  real_y := (h.pale_y e).real
  real_f := (h.sound.f e).real
  macro_y := (h.pale_y e).macro.widen
  macro_f := (h.sound.f e).macro.widen
  norm_f := (h.sound.f e).norm
  norm_pr := h.bound_trace e
  norm_ai := (AxisymmetricTransport.Quill.norm_ai e).trans (by tfast)
  pressure := h.pressure e
  initial i z := h.potential e i _ ⟨Time.start_mem, trivial⟩ rfl
  kinematic := by
    change Kin (a.y s e) (a.f s e)
    cases e
    · rw [eq_sub_iff_add_eq.mpr h.mass_eq, h.flux_eq, sub_eq_add_neg]
      exact kin_add h.kin_outer (kin_current bal)
    · exact h.kin_outer

end Seal

/-! ## Final assembly -/

variable [Capacity] [Release] [Spool]

section

variable (x : Source)

def page (b : Block) (i : Strip) := (x.l dry b i).leaf

def area := spine (x.shore.y (x.s dry) .inner) (x.m dry)

def press := spine (trace x.shore (x.s dry) (x.g dry) .inner) (x.g dry)

abbrev publish : Book where
  y := x.shore.y (x.s dry)
  f := x.shore.f (x.s dry)
  pr := trace x.shore (x.s dry) (x.g dry)
  ai := AxisymmetricTransport.ai
  lane := x.page
  height := x.area
  radial b i := (x.page b i).W (x.area b i)
  p := x.press
  phi := AxisymmetricTransport.phi
  impulse := AxisymmetricTransport.impulse

end

namespace Closed

variable [Meters] [ElasticDrive.Playbook] [SceneRule] [Release.Law]
    [NarrowOnly] [Birth] [Spool.Law] [ExteriorPotential.API]
    [BedLaw] [SceneLaw] [Scripts] {x : Source} (h : x.Closed)

include h

theorem leaf (b i) :
    (x.sent b i).Leaf b i (x.l dry b i) (x.areaInk b i) (x.pressInk b i)
      (x.area b i) (x.press b i) where
  ok := h.good.okay b i
  weld := h.good.weld dry b i
  area := h.areaInk b i
  pressure := h.pressInk b i
  fix_Y := congrArg (fun t : Source => (t.marks dry b i).Y) h.fixed
  fix_p := congrArg (fun t : Source => (t.marks dry b i).p) h.fixed
  Y_eq := h.seal.height b i
  dq_Y := dq_spine _ _ _ _
  dq_p := dq_spine _ _ _ _
  p_eq := h.seal.reduced b i

variable [BedEst]

theorem balanced : Balance (totalV x.mV) (totalV x.jV) := by
  refine balance (fun b i => (x.page b i).m * (x.page b i).v)
    (fun b i => (x.page b i).m * (x.page b i).w) (fun b i => ?_) fun b i => ?_
  · have e := (h.leaf b i).collar.mul_left (x.page b i).m
    rw [mul_zero] at e
    exact e
  · have e : x.jV b i = (x.page b i).j := (h.leaf b i).recover_j
    rw [e]
    exact (h.leaf b i).continuity

variable [GratingSpectrum] [BirthLaw] [AxisymmetricTransport.Quill]

theorem strip (b i) :
    StripOK i (x.page b i) (x.area b i) ((x.page b i).W (x.area b i))
      (x.press b i) (AxisymmetricTransport.phi b i) (AxisymmetricTransport.impulse b i) := by
  obtain ⟨F, f⟩ := (Spool.Law.service b i).exists_back dry
  have back := f.complete (x.l dry b i) ⟨_, h.good.sent b i, rfl⟩
  unfold page
  exact (h.leaf b i).valid back h.good.gr (h.seal.bound_pressure b i)

open Classical in
theorem seam_dip (a : StripGridPoint) {q} (hq : q ∈ qBand.dom) (hc : q ∈ qBand.rims)
    (k : Label) {z} (hz : z ∈ slab.dom) (ht : z.1 = Time.start) :
    a.dip q x.mV k z = if k = 0 then (eta : 𝓒) else 0 := by
  have hy : (z, a.y) ∈ ySlab.dom := ⟨hz, a.y_mem⟩
  have hw : ((z, a.y), q) ∈ qSlab.dom := ⟨hy, hq⟩
  rw [StripGridPoint.dip_apply, dipY_apply _ _ hz a.y_mem, dipQ_apply _ _ hy hq]
  exact (h.leaf a.block a.strip).seam h.good.gr k hw ht hc

theorem law :
    letI := x.publish
    BookLaw := by
  let := x.publish
  exact {
    strip := h.strip
    side := h.seal.side h.balanced
    stack_height := stacked h.seal.mass_eq
    stack_p := stacked (w := trace x.shore (x.s dry) (x.g dry))
      (m := x.g dry) (by simp only [trace, sub_add_cancel])
    stack_phi := AxisymmetricTransport.Quill.stack_phi
    seam_impulse := AxisymmetricTransport.Quill.seam_impulse
    first_impulse := AxisymmetricTransport.Quill.first_impulse
    last_impulse := AxisymmetricTransport.Quill.last_impulse
    seam_mass := fun {a b} _ _ he k _ hz ht =>
      (h.seam_dip a (a.stop_mem he) (a.collar_stop he) k hz ht).trans
      (h.seam_dip b (b.start_mem he) (b.collar_start he) k hz ht).symm
  }

end Closed

end Source

namespace Book

public theorem step :
    WStep
      (NarrowOnly BirthLaw SceneLaw
       BedLaw BedEst AxisymmetricTransport.Quill Release.Law Spool.Law ExteriorPotential.API
       ElasticDrive.ReadFlight DemandIntent NoShade Source.Scripts
       MetersLaw ExteriorPotential.WSharpAPI ExteriorPotential.LowQual SceneRigLaw)
      (Book BookLaw : BookProbe) := by
  filter_upwards
  intros
  obtain ⟨x, h⟩ := Source.closes
  let := x.publish
  exact ⟨x.publish, h.law, ⟨Source.actual_reads (Source.virtual_reads h)⟩⟩

end Book
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
