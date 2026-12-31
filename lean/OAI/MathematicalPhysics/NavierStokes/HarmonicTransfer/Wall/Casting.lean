module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Flight
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall

open Analysis.AsymptoticField Packet Set
open scoped FastPack Pointwise

/-! ## Admissibility -/

section

variable [Scale] [Challenge] [KPop] [DPop] [Capacity] [ElasticDrive.Playbook]

/-- Fixing the meaning of scene admissibility. -/
structure Test (s : Duo Scene) : Prop where
  full : ElasticDrive.Full (fun w => (s w).engine)
  ip : Fits (fun w => (s w).ipCorr) (Real.exp (-1e23))
  op : Fits (fun w => (s w).opCorr) (Real.exp (-1e23))
  running : Running s

abbrev rule : SceneRule := ⟨Test⟩

end

/-! ## Bounds from a prediction -/

section

variable [Scale] [Challenge] [KPop] [DPop] [BankPopBounds] {x : Duo Skt}

theorem Predicted.fit_compensated (h : Predicted x) :
    Fits (fun w => compensated (x w)) (hrad (-0.04)) :=
  (h.size.add ((h.m0.mul h.size.pane).smul MW⁻¹)).mono (by
    rw [norm_inv, BankPopBounds.norm_MW]
    tfast)

variable {s : Duo Scene}

theorem Pattern.fit_Xw (h : Pattern s x) :
    Fits (fun w => (s w).Xw) (hrad (-0.04)) :=
  (funext h.wall).symm ▸ h.toPredicted.fit_compensated

theorem Pattern.fit_doY (h : Pattern s x) :
    Fits (fun w => (s w).doY) (hrad (-0.039)) :=
  h.fit_Xw.red.mono (by tfast)

theorem Pattern.fit_doF (h : Pattern s x) :
    Fits (fun w => (s w).doF) (hrad (-0.039)) :=
  (h.fit_Xw.dt.add (h.fit_Xw.dz.smul U)).mono (by tfast)

end

/-! ## Casting

Source and trial → shape (via Green operator on force) → wall potential
(compensated shape) → Engine request → scene.
-/

section

open ElasticDrive

variable [Scale]

def speed (x : Skt) := dt x + U • dz x

section

variable [Challenge] [Green] [KPop] [DPop] [Capacity]

abbrev InputPair := Source × Duo Trial

def shape (a : InputPair) := Green.act (fun w => (a.2 w).force)
def comp (a : InputPair) : Duo Skt := fun w => compensated (shape a w)
def req (a : InputPair) : Request := fun w =>
  ((a.2 w).feed (comp a w) (a.1.ip w), a.1.jet w)

variable [ElasticDrive.Playbook]

def create (a : InputPair) : Duo Scene := fun w =>
  (ElasticDrive.run (req a) w, (a.2 w).cap, comp a w, a.1.op w)

end

/-! ### Estimates for the Engine request -/

section

variable [Challenge]

-- Fit the feed and jet adjustment into the Engine's box.
theorem request_ok [Capacity] (q : Request)
    (hj : (fun w => (q w).2) ∈ duoSet fun w => cpowN (-1e23) • Cap.goalBox w)
    (hi : Fits (fun w => (q w).1.ip) ‖ElasticDrive.limit‖)
    (hy : Fits (fun w => (q w).1.iY) ‖ElasticDrive.limit‖)
    (hf : Fits (fun w => (q w).1.iF) ‖ElasticDrive.limit‖)
    (hd : ∀ b, Fits (fun w => (q w).1.dY b) ‖ElasticDrive.limit‖)
    (hp : ∀ b, Fits (fun w => (q w).1.dp b) ‖ElasticDrive.limit‖) :
    q.OK := by
  have hl (w) : cpowN (-1e23) • Cap.goalBox w ⊆ ElasticDrive.limit • Cap.goalBox w :=
    (Cap.goal_box w).smul_mono (by tfast)
  refine ⟨fun w => ⟨⟨?_, ?_⟩, hl _ (hj.1 w)⟩, ⟨?_, ?_⟩, hl _ hj.2⟩
  · exact ⟨fun b => (hd b).good w, fun b => (hp b).good w, hy.good w, hf.good w, hi.good w⟩
  · exact ⟨fun b => (hd b).bound.all w, fun b => (hp b).bound.all w,
      hy.bound.all w, hf.bound.all w, hi.bound.all w⟩
  · exact ⟨fun b => (hd b).good_diff, fun b => (hp b).good_diff,
      hy.good_diff, hf.good_diff, hi.good_diff⟩
  · exact ⟨fun b => (hd b).bound.diff, fun b => (hp b).bound.diff,
      hy.bound.diff, hf.bound.diff, hi.bound.diff⟩

section

variable {t : Duo Trial} (h : TrialOK t)
include h

theorem fit_N : Fits (fun w => (t w).N) (prad (-0.1)) := by
  exact ((((vert_intY .core).fits (h.shim .core).n).add
      ((vert_intY .core).fits (h.shim .spin).n)).add ((vert_intY .cap).fits h.cap.n)).mono
        (by simp)

theorem fit_tail (b) : Fits (fun w => (t w).tail b) (prad (-0.1)) := by
  have hs := (h.shim .spin).n
  have hc := (vert_intY .cap).fits h.cap.n
  cases b with
  | core => exact ((vert_liftY.fits (((vert_intY .core).fits hs).add hc)).add
      ((vert_uppY .core).fits (h.shim .core).n)).mono (by simp)
  | spin => exact ((vert_liftY.fits hc).add ((vert_uppY .core).fits hs)).mono (by simp)

theorem fit_patch : Fits (fun w => ContinuationToEmission.current (t w).N (t w).flux)
    (prad (-0.09)) := by
  -- Everything at the tiny price before fixed differentiation losses.
  have f : Fits (fun w => (t w).flux) (prad (-0.1)) :=
    ((((vert_intY .core).fits (h.shim .core).j).add
      ((vert_intY .core).fits (h.shim .spin).j)).add ((vert_intY .cap).fits h.cap.j)).mono
        (by simp)
  have n := fit_N h
  exact ((f.sub (n.smul U)).mean.gz.sub (n.dt.add (n.dz.smul U)).pane).mono (by tfast)

end

variable [KPop] [DPop] [Capacity] [Green] [GreenLaw]

theorem solved {a : InputPair} (ha : a ∈ stage) :
    Solution (fun w => (a.2 w).force) (shape a) :=
  GreenLaw.solve ha.2.force

theorem shape_ok [BankPopBounds] (a : InputPair) (ha : a ∈ stage) :
    (req a).OK := by
  have x : Fits (comp a) _ := (solved ha).toPredicted.fit_compensated
  have y := x.red
  exact request_ok _ ha.1.jet (ha.1.ip.mono (by tfast))
    ((y.sub (fit_N ha.2)).mono (by tfast))
    (((x.dt.add (x.dz.smul U)).add (fit_patch ha.2)).mono (by tfast))
    (fun b => ((vert_liftY.fits y).sub (fit_tail ha.2 b)).mono (by tfast))
    (fun b => (ha.2.shim b).g.fits.mono (by tfast))

end

/-! ### Analyticity -/

theorem disc_speed {x : 𝓡 → Skt} (hx : Disc x) : Disc (fun z => speed (x z)) :=
  (hx.cmap dt).add ((Disc.const _).smul (hx.cmap dz))

theorem disc_feed {t : 𝓡 → Trial} {x p : 𝓡 → Skt}
    (ht : Disc t) (hx : Disc x) (hp : Disc p) :
    Disc (fun z => (t z).feed (x z) (p z)) := by
  have cap := ht.snd.fst
  have shim := ht.snd.snd
  have core := shim.apply .core
  have spin := shim.apply .spin
  have ns := spin.fst.cmap (intY .core)
  have nc := cap.fst.cmap (intY .cap)
  have n : Disc (fun z => (t z).N) :=
    ((core.fst.cmap (intY .core)).add ns).add nc
  have tail (b) : Disc (fun z => (t z).tail b) := by
    cases b with
    | core => exact ((ns.add nc).cmap _).add (core.fst.cmap _)
    | spin => exact (nc.cmap _).add (spin.fst.cmap _)
  have v : Disc (fun z => (t z).flux) :=
    ((core.snd.fst.cmap _).add (spin.snd.fst.cmap _)).add (cap.snd.fst.cmap _)
  have y := hx.cmap red
  have patch := ContinuationToEmission.disc_current n v
  exact (Disc.pi fun b => ((y.cmap _).sub (tail b)).prodMk (shim.apply b).snd.snd).prodMk
    ((y.sub n).prodMk (((disc_speed hx).add patch).prodMk hp))

variable [Challenge] [KPop] [DPop] [BankPopBounds] [Capacity]
variable [Green] [GreenLaw] [Playbook] [ElasticDrive.Service]

theorem rig : RigOn create stage := by
  intro a ha ok
  have t := ha.snd
  have p := ha.fst.snd
  have x : Disc (fun z => shape (a z)) :=
    GreenLaw.rig (Disc.pi fun w => (t.apply w).fst) (fun _ hz => (ok _ hz).2.force)
  have c (w) : Disc (fun z => comp (a z) w) :=
    (x.apply w).add ((Disc.const _).smul
      ((((x.apply w).cmap red).cmap mean).mul ((x.apply w).cmap pane)))
  have q : Disc (fun z => req (a z)) := Disc.pi fun w =>
    (disc_feed (t.apply w) (c w) (p.fst.apply w)).prodMk (p.snd.snd.apply w)
  have r : Disc (fun z => ElasticDrive.run (req (a z))) :=
    ElasticDrive.Service.rig q (fun _ hz => shape_ok _ (ok _ hz))
  exact Disc.pi fun w =>
    (r.apply w).prodMk ((t.apply w).snd.fst.prodMk ((c w).prodMk (p.snd.fst.apply w)))

/-! ### Casting fulfils its specification -/

attribute [local instance] rule

theorem cast_ok (a : InputPair) (ha : a ∈ stage) : Casting a.1 a.2 (create a) := by
  have h := solved ha
  have hq := shape_ok a ha
  have pred : Pattern (create a) (shape a) := ⟨h.toPredicted, fun _ => rfl⟩
  have feed w : (create a w).engine.feed =
      (a.2 w).feed (create a w).Xw (a.1.ip w) := Service.feed hq w
  refine ⟨?_, ⟨_, pred, h⟩, feed, fun _ => rfl, fun _ => rfl,
    req a, hq, rfl, fun _ => rfl⟩
  have ip : (fun w => (create a w).ipCorr) = a.1.ip := funext fun w => congrArg Feed.ip (feed w)
  have t := ha.2
  refine ⟨⟨req a, hq, rfl⟩, ip.symm ▸ ha.1.ip, ha.1.op, ?_⟩
  -- Check Wall.Running; in feed entries it is important to subtract wall motion.
  refine ⟨⟨_, pred⟩, ?_, ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    t.cap.n, t.cap.g, t.cap.far⟩ <;> simp only [feed]
  · change Fits (fun _ => _ - _ - _) _
    simp only [Scene.doY, sub_sub_cancel_left]
    exact (fit_N t).neg.mono (by tfast)
  · change Fits (fun _ => _ + _ - _) _
    simp only [Scene.doF, add_sub_cancel_left]
    exact fit_patch t
  · change Fits (fun _ => _ - _ - _) _
    simp only [Scene.doY, sub_sub_cancel_left]
    exact (fit_tail t b).neg.mono (by tfast)
  · exact (t.shim b).g.mid
  · exact (t.shim b).g.far

end

/-! ## Further estimates on admissible scenes -/

section

variable [Scale] [Challenge] [AxisymmetricTransport] [BedEst] {s : Duo Scene}

-- Pressure charge on outer vacuum is tiny since wall prediction is small.
theorem dop [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI] [BedLaw]
    (hy : Fits (fun w => (s w).doY) (hrad (-0.039)))
    (hf : Fits (fun w => (s w).doF) (hrad (-0.039)))
    (ho : Fits (fun w => (s w).opCorr) (Real.exp (-1e23))) :
    Fits (fun w => (s w).dop) (Real.exp (-1e10)) := by
  have dy : Fits (fun w => (s w).oY - AxisymmetricTransport.oY) (hrad (-0.039)) := by
    simpa only [Scene.oY, add_sub_cancel_left]
  have df : Fits (fun w => (s w).oF - AxisymmetricTransport.oF) (hrad (-0.039)) := by
    simpa only [Scene.oF, add_sub_cancel_left]
  have out := ExteriorPotential.all_clear_sub
    (y := fun _ => AxisymmetricTransport.oY) (y' := fun w => (s w).oY)
    (f' := fun w => (s w).oF) (d := hrad (-0.038))
    (AxisymmetricTransport.roofY.mono
      (by tfast)) (AxisymmetricTransport.roofF.mono (by tfast)) (by tfast) (by tfast)
    (dy.clear.mono (by tfast)) (df.clear.mono (by tfast))
  have roof := Scene.roofY (hy.mono (by tfast))
  have fit := (out.pressure .outer).fits fun w =>
    (ExteriorPotential.all_silent_sub (roof.pale w).norm BedLaw.law.valid_oY
      (dy.silent w) (df.silent w)).pressure .outer
  have e : AxisymmetricTransport.op = ExteriorPotential.pressure .outer
    AxisymmetricTransport.oY AxisymmetricTransport.oF := BedLaw.law.op_eq
  simp only [Scene.dop, e]
  exact (fit.add ho).mono (by tfast)

end

section

variable [Scale] [Challenge] [KPop] [DPop] [BankPopBounds] [Capacity] [ElasticDrive.Playbook]
variable [AxisymmetricTransport] [Vacuum] [ElasticDrive.Reference] [ElasticDrive.FullBounds]
variable [BedLaw] [BedEst] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]

theorem output {s} (h : Test s) : Scene.Bounds s := by
  have b := ElasticDrive.FullBounds.bounds h.full
  obtain ⟨x, hx⟩ := h.running.pattern
  have p := dop hx.fit_doY hx.fit_doF h.op
  have y := hx.fit_doY.mono (show _ ≤ Real.exp (-1e10) by tfast)
  -- decimal literals needn't be defeq
  have dec : Real.exp (-0.30) ≤ Real.exp (-0.3) := by tfast
  refine {
    diY := b.diY.fits.mono dec
    iF := b.iF.fits.mono (by tfast)
    bore := b.bore.fits.mono (by tfast)
    Xw := hx.fit_Xw.mono (by tfast)
    doY := y
    doF := hx.fit_doF.mono (by tfast)
    dop := p
    dY := ?_
    dp := ?_
    ipCorr := h.ip
    opCorr := h.op
  }
  · have top := vert_liftY.fits y
    rintro (_|_|_|_|_|_) <;> rw [Scene.yCost]
    · exact vert_liftY.fits (b.diY.fits.mono dec)
    · exact (b.dY .core).fits.mono dec
    · exact (b.dY .spin).fits.mono dec
    · exact (top.sub ((vert_uppY .cap).fits h.running.cap_n)).mono (by tfast)
    · exact top
    · exact top
  · have top := vert_liftY.fits p
    rintro (_|_|_|_|_|_) <;> rw [Scene.pCost]
    · exact (vert_liftY.fits b.bore.fits).mono (by tfast)
    · exact (b.p .core).fits.mono (by tfast)
    · exact (b.p .spin).fits.mono (by tfast)
    · exact (top.sub ((vert_uppY .cap).fits h.running.cap_g)).mono (by tfast)
    · exact top
    · exact top

end

section

open ElasticDrive

variable [Scale] [Challenge] [AxisymmetricTransport] [Vacuum] [SceneRule]

-- Validity of both graphs lets us argue entirely by composition.
theorem sceneRig [ExteriorPotential.API]
    (hi : ∀ s, SceneRule.test s → ∀ w, ExteriorPotential.Valid (s w).engine.iY)
    (ho : ∀ s, SceneRule.test s → ∀ w, ExteriorPotential.Valid (s w).oY) :
    SceneRigLaw := by
  let S := {s | SceneRule.test s}
  let D := {x : ElasticDrive.State | ExteriorPotential.Valid x.iY}
  have m (w) : MapsTo (fun s => (s w).engine) S D := fun s h => hi s h w
  have p (w) := (RigOn.id (s := S)).apply w
  have e (w) := (p w).fst
  have y (w) := State.rig_diY.comp (e w) (m w)
  have o (w) := (State.rig_bore (s := D) (fun _ => id)).comp (e w) (m w)
  have x (w) := (p w).snd.snd.fst
  have c (w) := (p w).snd.fst
  have Y w := (x w).cmap red
  have F w := ((x w).cmap dt).add ((RigOn.const U).smul ((x w).cmap dz))
  have P w : RigOn (fun s => (s w).dop) S :=
    (((ExteriorPotential.all_rigOn ((RigOn.const AxisymmetricTransport.oY).add (Y w))
      ((RigOn.const AxisymmetricTransport.oF).add (F w))
      (fun s hs => ho s hs w)).pressure .outer).sub (RigOn.const _)).add (p w).snd.snd.snd
  refine ⟨RigOn.pi y, RigOn.pi fun w => State.rig_iF.comp (e w) (m w),
    RigOn.pi o, RigOn.pi Y, RigOn.pi F, RigOn.pi P,
    fun b => RigOn.pi fun w => ?_, fun b => RigOn.pi fun w => ?_⟩
  · have bank b := (State.rig_dY b).comp (e w) (m w)
    have top := (Y w).cmap liftY
    cases b with
    | inner => exact (y w).cmap _
    | core => exact bank .core
    | spin => exact bank .spin
    | cap => exact top.sub ((c w).fst.cmap _)
    | reserve | outer => exact top
  · have bank b := (State.rig_p (s := D) (fun _ => id) b).comp (e w) (m w)
    have top := (P w).cmap liftY
    cases b with
    | inner => exact (o w).cmap _
    | core => exact bank .core
    | spin => exact bank .spin
    | cap => exact top.sub ((c w).snd.snd.cmap _)
    | reserve | outer => exact top

end

public theorem casting :
    WStep (ElasticDrive.Service GreenLaw ElasticDrive.FullBounds BankPopBounds
        BedEst BedLaw ExteriorPotential.API ExteriorPotential.WSharpAPI)
      (SceneRule SceneEngineLaw WallLaw SceneLaw SceneRigLaw : CastingLaw) := by
  filter_upwards
  intros
  let := rule
  refine ⟨rule, ⟨Test.full⟩, ⟨Test.running⟩, ⟨output⟩, ?_, ?_⟩
  · exact sceneRig (fun _ h => (ElasticDrive.FullBounds.bounds (Test.full h)).valid)
      (fun _ h w => ((output h).roofY.pale w).norm)
  · exact ⟨create, rig, fun _ _ => cast_ok _⟩

/-! ## Raw mismatch -/

open ElasticDrive

section

variable [Scale] {f : Skt}

-- Cancellation across pitches at each fixed other label suffices,
-- as the pitch phase is zero.
theorem play {x} (hx : x ∈ physS.dom) (h : x.2 = 0)
    (hz : ∀ j, ∑' q, f (j, q) = 0) : playS f x = 0 := by
  refine (deckS.play_eval f hx h).trans ?_
  suffices h : f.angle (deckS.θ x) = 0 from
    congrArg (fun g : TrigonometricField slab => g (deckS.base x)) h
  have hs := f.hasSum_angle (deckS.θ x)
  rw [← hs.tsum_eq, hs.summable.tsum_prod]
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro j
  let c := wave (j.2 * deckS.θ x)
  exact ((f.summable.prod_factor j).tsum_const_smul c).trans
    ((congrArg (c • ·) (hz j)).trans (smul_zero _))

end

public theorem rawStep :
    WStep (SceneEngineLaw ElasticDrive.Flight ElasticDrive.FullBounds ExteriorPotential.API)
      (: SceneRawLaw) := by
  filter_upwards
  intros
  have hg {s} (hs : SceneRule.test s) (w) := Flight.good (SceneEngineLaw.full hs) w
  exact {
    rig := RigOn.pi fun w =>
      (rig_rawK w.width).comp
        ((State.rig_mismatch (s := {x | ExteriorPotential.Valid x.iY}) (fun _ => id)).comp
          ((RigOn.id.apply w).fst)
          (fun _ hs => (FullBounds.bounds (SceneEngineLaw.full hs)).valid w))
        (fun _ hs => (hg hs w).macro)
    good := fun hs w => (hg hs w).rawK
    eq := fun hs w => (red_rawK (hg hs w).macro).trans (Flight.kp (SceneEngineLaw.full hs) w)
    -- At K, reduction preserves norm.
    norm := fun hs w => by
      have hf := SceneEngineLaw.full hs
      have hm := (hg hs w).macro
      rw [Scene.raw, ← hm.rawK.z.norm_red (kp_rawK _), red_rawK hm,
        Flight.kp hf, Flight.same hf]
      exact (Flight.tuned hf w).small.trans (by tfast)
    -- Mismatch persists from tuning even after extension into wake.
    play := fun hs w _ hx hx' => play hx hx' (by
      have hf := SceneEngineLaw.full hs
      rw [Scene.raw, Flight.same hf]
      exact (Flight.tuned hf w).vanish)
  }

end HarmonicTransfer.Wall

end

end OAI.MathematicalPhysics.NavierStokes
