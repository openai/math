module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VacuumFeedback.Shore.ShoreBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack Pointwise

/-!
## Verification of fixed point equations

Abstractly, given a fixed point of `update` we get the coupled equations.
On the seam, conversely: if off-solution provisional states are already
joined to an exact solution there, we get silence of the updates there
(pressure here; for marks see Ready; jet excluded).
-/

section

variable [Scale]

namespace ContinuationToEmission.Invisible

private lemma pd {f : Skt} (hf : Invisible Set.univ f)
    (v : (𝓡 × 𝓡) × 𝓡)
    {x : (𝓡 × 𝓡) × 𝓡} (hx : (x, 0) ∈ physS.dom) :
    TrigonometricField.pd (v, 0) (playS f) (x, 0) = 0 := by
  have z : TrigonometricField.slice 0 (playS f) = 0 := by
    ext y hy
    rw [TrigonometricField.slice_apply _ hx.2 hy]
    exact hf _ (physS_mem.mp (show (y, 0) ∈ physS.dom from ⟨hy, hx.2⟩)) trivial _
  rw [← TrigonometricField.slice_apply _ hx.2 hx.1, ← TrigonometricField.pd_slice,
    z, ContinuousLinearMap.map_zero]
  rfl

lemma dz {f : Skt} (hf : Invisible Set.univ f) :
    Invisible Set.univ (Packet.dz f) := by
  intro x hx _ θ
  change playS (Packet.dz f) ((x, θ), 0) = 0
  rw [playS_dz]
  exact pd hf ((0, 1), 0) (physS_mem.mpr hx)

lemma da {f : Skt} (hf : Invisible Set.univ f) :
    Invisible Set.univ (Packet.da f) := by
  intro x hx _ θ
  change playS (Packet.da f) ((x, θ), 0) = 0
  rw [playS_da]
  exact pd hf (0, 1) (physS_mem.mpr hx)

private lemma negUniv {f : Skt} (hf : Invisible Set.univ f) :
    Invisible Set.univ (-f) := by
  intro x hx h θ
  rw [ContinuousLinearMap.map_neg, TrigonometricField.neg_apply, hf x hx h θ, neg_zero]

end ContinuationToEmission.Invisible

namespace VacuumFeedback

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Spool] [Release] [Meters]
  {x : Source} {a : ContinuationToEmission.Base timeTile} {h : Repair} {t : Warp} {g : Cap.Goal}

private structure Coupled (x : Source) (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile)
    (g : Cap.Goal) : Prop where
  inner : c.wall.iPress - c.wall.pressure a .inner = -red c.wall.R
  gap : c.wall.gap a = red c.wall.R
  res (b i) : c.res b i = 0
  jet : actualRead a c = virtualRead x - x.jet .wet + g

omit [AxisymmetricTransport] [Spool] in
private lemma coupled_of_wet (c : ContinuationToEmission.State timeTile)
    (ip : x.ip .wet = newInner x a c)
    (op : x.op .wet = newOuter x a c)
    (marks : x.marks .wet = newMarks x c)
    (jet : x.jet .wet = newJet x a c g) :
    Coupled x a c g := by
  unfold newInner at ip
  unfold newOuter at op
  replace ip := sub_eq_zero.mp (add_eq_left.mp ip.symm)
  replace op := sub_eq_zero.mp (add_eq_left.mp op.symm)
  constructor
  · rw [← ip, neg_sub]
  · unfold ContinuationToEmission.Wall.gap
    rw [← ip, ← op, sub_sub_eq_add_sub]
  · intro b i
    have r := congrArg Scratch.force (congrFun (congrFun marks b) i)
    exact sub_eq_self.mp r.symm
  · rw [jet, newJet, sub_add_eq_sub_sub, sub_sub_cancel, sub_add_cancel]

private lemma coupled [WideOnly] (fp : x = update x a h t g) :
    Coupled x a (finish x a h t) g := by
  apply coupled_of_wet
  · exact (congrArg (fun s : Source => s.ip .wet) fp).trans (World.split_wet _ _)
  · exact (congrArg (fun s : Source => s.op .wet) fp).trans (World.split_wet _ _)
  · exact (congrArg (fun s : Source => s.marks .wet) fp).trans (World.split_wet _ _)
  · exact (congrArg (fun s : Source => s.jet .wet) fp).trans (World.split_wet _ _)

omit [AxisymmetricTransport] [Spool] in
private lemma Coupled.solve {c : ContinuationToEmission.State timeTile} (w : Coupled x a c g)
    (raw : ContinuationToEmission.Invisible Set.univ c.wall.R)
    (quiet : ∀ b i, ContinuationToEmission.Quiet Set.univ (c.motion b i).w)
    (stress : ∀ b i, c.stressRes b i = 0) :
    c.Local a Set.univ := by
  have z : ContinuationToEmission.Hidden Set.univ (0 : ContinuationToEmission.StripFld timeTile) :=
    fun _ _ _ _ _ _ _ _ => rfl
  refine ⟨raw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, quiet⟩
  · rw [w.inner, ContinuousLinearMap.map_neg, gz_red]
    exact raw.dz.negUniv
  · rw [w.inner, ContinuousLinearMap.map_neg, da_red]
    exact raw.da.negUniv
  all_goals
    intro b i
    first | rw [stress] | rw [w.res]
    exact z

section Release

variable [Birth] [SceneRule] [ElasticDrive.Playbook] [Spool.Law] [Release.Law]

omit [Meters] in
lemma quiet (hx : x.Good) (hh : h.Good) (b i) :
    ContinuationToEmission.Quiet Set.univ (motion x h b i).w := by
  rw [motion_w x hh]
  intro p hp _ θ y hy q hq rim
  exact (hx.weld .wet b i).collar _ ⟨⟨physS_mem.mpr hp, hy⟩, hq⟩ rim

variable [SceneRawLaw] [WideOnly]

lemma solves (hx : x.Good) (hh : h.Good) (safe : Safe a (finish x a h t))
    (fp : x = update x a h t g) :
    let c := finish x a h t
    (∀ b i, c.stressRes b i = 0) →
      c.Conforms a ∧ c.Local a Set.univ ∧ actualRead a c = virtualRead x - x.jet .wet + g := by
  intro c stress
  have raw : ContinuationToEmission.Invisible Set.univ (x.s .wet).raw :=
    fun _ hp _ _ => SceneRawLaw.play hx.result.test .wet _ (physS_mem.mpr hp) rfl
  have w := coupled fp
  exact ⟨⟨safe.valid, safe.moments, rfl, w.gap⟩, w.solve raw.negUniv (quiet hx hh) stress, w.jet⟩

end Release

omit [AxisymmetricTransport] [Spool] [Release] [Meters]

private lemma wetSilence {c : ContinuationToEmission.State timeTile} (hx : x.Good)
    (h : c.Exact a {s | Early s}) (gap : Silent (c.wall.gap a)) :
    Silent (newInner x a c) ∧ Silent (newOuter x a c) := by
  have p : Silent (c.wall.pressure a .inner - c.wall.iPress) := fun j y hy e =>
    sub_eq_zero.mpr (h.inner j y hy hy e).symm
  have r : Silent c.wall.R := fun j y hy e => h.R j y hy hy e
  have o : Silent (c.wall.pressure a .outer - red c.wall.G - c.wall.iPress) := by
    have eq (x y g z : Skt) : y - g - z = (x - z) - (x + g - y) := by abel
    rw [eq (c.wall.pressure a .inner)]
    exact p.sub gap
  exact ⟨(hx.ip.good .wet).silent.add (p.sub r.red), (hx.op.good .wet).silent.add o⟩

end VacuumFeedback

end

/-!
## The bridge to the vacuum shim

How a provisional wall appears as corrections to release. Algebraic
identities for computing the feedback update via the shim: in the new
formulas the inputs are tiny, though the equations we are trying to solve
are written with larger quantities.
-/

namespace VacuumFeedback

variable [Scale]

section Wall

variable [AxisymmetricTransport] [Vacuum] (s : Scene)
  (a : ContinuationToEmission.Base timeTile) (w : ContinuationToEmission.Wall timeTile)

/-- Before incident correction. -/
def bare (e : Side) :=
  a.f e + (dt w.X + U • dz w.X) +
    (if e = .inner then ContinuationToEmission.current w.N w.J else 0)

def siteY (e : Side) :=
  w.y a e - (if e = .inner then AxisymmetricTransport.iY + s.diY else s.oY)

def siteF (e : Side) :=
  bare a w e - (if e = .inner then AxisymmetricTransport.iF + s.iF else s.oF)

/-- Shim inputs for provisional state. -/
def gate : Shore :=
  (fun e => (siteY s a w e, siteF s a w e, a.p e, a.W e),
    w.iPress - (AxisymmetricTransport.ip + s.bore),
    AxisymmetricTransport.ip + s.bore + red w.G - (AxisymmetricTransport.op + s.dop))

lemma gate_y (e) : (gate s a w).y s e = w.y a e := by
  cases e <;> exact add_sub_cancel _ _

lemma gate_pre (e) : (gate s a w).preFlux s e = bare a w e := by
  cases e <;> exact add_sub_cancel _ _

lemma gate_f (e) : (gate s a w).f s e = w.f a e := by
  rw [Shore.f, gate_y, gate_pre]
  rfl

lemma gate_pr (e) : (gate s a w).pr s e = w.pressure a e := by
  rw [Shore.pr, gate_y, gate_f]
  rfl

lemma gate_inner (h : red w.R = -s.engine.mismatch) :
    (gate s a w).inner s =
      s.ipCorr + ((w.pressure a .inner - w.iPress) - red w.R) := by
  rw [Shore.inner, gate_pr, h, ElasticDrive.State.mismatch, ElasticDrive.State.dip]
  show _ - (w.iPress - (AxisymmetricTransport.ip + s.bore)) = _
  abel

lemma gate_outer :
    (gate s a w).outer s =
      s.opCorr + ((w.pressure a .outer - red w.G) - w.iPress) := by
  rw [Shore.outer, gate_pr]
  show _ - (w.iPress - (AxisymmetricTransport.ip + s.bore)) -
      (AxisymmetricTransport.ip + s.bore + red w.G - (AxisymmetricTransport.op + s.dop)) = _
  rw [Scene.dop]
  abel

end Wall

variable [Capacity] [Challenge] [AxisymmetricTransport] [Vacuum] [Release]

def handle (x : Source) (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile) : Duo Shore :=
  World.split 0 (gate (x.s .wet) a c.wall)

variable [Spool] [Meters]

/-- Update via the vacuum shim. -/
def swung (x : Source) (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile) (g : Cap.Goal) :
    Source :=
  (World.split 0 (newMarks x c),
   fun i => (handle x a c i).inner (x.s i),
   fun i => (handle x a c i).outer (x.s i),
   (fun i => (handle x a c i).jet (x.s i)) + World.split 0 g)

variable [SceneRule] [ElasticDrive.Playbook] [Release.Law] [SceneRawLaw]
  [WideOnly]

lemma swung_update {x : Source} (hx : x.Good)
    (a : ContinuationToEmission.Base timeTile) (h : Repair) (t : Warp) (g : Cap.Goal) :
    swung x a (finish x a h t) g = update x a h t g := by
  let c := finish x a h t
  have raw : red c.wall.R = -(x.s .wet).engine.mismatch := by
    show red (-(x.s .wet).raw) = _
    rw [ContinuousLinearMap.map_neg, SceneRawLaw.eq hx.result.test]
  unfold swung handle update
  refine Prod.ext rfl (Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_)))
  all_goals intro i; dsimp only [Pi.add_apply]; rcases i.dry_or_wet with rfl|rfl
  · rfl
  · rw [World.split_wet, World.split_wet, gate_inner _ _ _ raw, hx.result.ip]
    rfl
  · rfl
  · rw [World.split_wet, World.split_wet, gate_outer, hx.result.op]
    rfl
  · exact add_zero _
  · rw [World.split_wet, World.split_wet, World.split_wet]
    unfold Shore.jet
    simp only [gate_y, gate_f]
    rfl

end VacuumFeedback

/-!
## Strict estimation: vacuum part

Given that the gate is admissible and we have the bounds on new marks,
conclude that the *entire* update lands strictly inside the source box.
-/

namespace VacuumFeedback

variable [Scale]

lemma Shore.admissible_zero (u) : Admissible u 0 := by
  have v : Pale u (0 : Skt) radius := Pale.zero.mono (by tfast)
  exact ⟨fun _ => v, fun _ => v, fun _ => v, fun _ => v, v, v⟩

lemma Shore.dry_zero : DryStart 0 :=
  ⟨fun _ => Silent.zero, fun _ => Silent.zero, fun _ => rfl, fun _ => rfl, rfl, Silent.zero⟩

variable [Challenge] [WideOnly]

private lemma split_silent {f g : Skt} (hf : Silent f) (hg : Silent g) (b : 𝓡) (i) :
    Silent ((b • World.split f g) i) := by
  rw [Pi.smul_apply]
  rcases i.dry_or_wet with rfl|rfl
  · exact hf.smul b
  · rw [World.split_wet]
    exact hg.smul b

variable [Capacity]

private lemma Minor.duo {g} (hg : Minor g) :
    emissionTimescale • World.split 0 g ∈ duoSet (fun w => cpowN (-1e23) • Cap.goalBox w) := by
  constructor
  · intro i
    rw [Pi.smul_apply]
    rcases i.dry_or_wet with rfl|rfl
    · rw [World.split_dry, smul_zero]
      exact ((Cap.goal_box _).scale _).zero
    · rw [World.split_wet, World.wet_wide]
      exact Shore.tiny_goal (hg.1.trans (by tfast)) hg.2
  · rw [duoDiff_smul, duoDiff, World.split_dry, World.split_wet, sub_zero, WideOnly.eq]
    refine Shore.tiny_goal ?_ fun l => Cap.Slow.smul_real (hg.2 l) _
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hg.1 (norm_nonneg _)).trans (by tfast)

variable [AxisymmetricTransport] [Vacuum] [Release]
  {x : Source} {a : ContinuationToEmission.Base timeTile} {c : ContinuationToEmission.State timeTile}

/-- Tiny gate. -/
def Netted (x : Source) (a : ContinuationToEmission.Base timeTile)
    (c : ContinuationToEmission.State timeTile) : Prop :=
  Shore.Admissible .wide (gate (x.s .wet) a c.wall)

lemma Netted.handle (h : Netted x a c) (i : World) :
    Shore.Admissible i.width (handle x a c i) := by
  rcases i.dry_or_wet with rfl|rfl
  · exact Shore.admissible_zero _
  · rw [VacuumFeedback.handle, World.split_wet, World.wet_wide]
    exact h

variable [Spool] [Meters] [SceneRule] [ElasticDrive.Playbook] [Release.Law]
  [SceneLaw] [BedEst] [ExteriorPotential.LowQual]
    [ExteriorPotential.WSharpAPI] [ExteriorPotential.API] [MetersLaw] [BedLaw]

lemma Netted.close (h : Netted x a c) (hx : x.Good) : Close x a c := by
  have w := (Shore.works (Netted.handle h) hx.result.test).sound .wet
  rw [World.wet_wide, VacuumFeedback.handle, World.split_wet] at w
  rw [Close, ← funext (gate_y (x.s .wet) a c.wall), ← funext (gate_f (x.s .wet) a c.wall)]
  exact w.toCovers

variable [SceneRawLaw]

lemma strict_of_netted {h : Repair} {t : Warp}
    (hx : x.Good) (bound : Netted x a (finish x a h t))
    (sol : (finish x a h t).Exact a {s | Early s})
    (gap : Silent ((finish x a h t).wall.gap a))
    (marks : Marks.Good .wide (emissionTimescale • newMarks x (finish x a h t)))
    {g} (hg : Minor g) :
    (emissionTimescale • update x a h t g).Good := by
  have works := Shore.works bound.handle hx.result.test
  have wet := wetSilence hx sol gap
  have dry := (works.sound .dry).silence Shore.dry_zero
  constructor
  · intro i
    change Marks.Good i.width (emissionTimescale • World.split 0 (newMarks x (finish x a h t)) i)
    rcases i.dry_or_wet with rfl|rfl
    · rw [World.split_dry, smul_zero]
      exact (Marks.box _).zero
    · rwa [World.split_wet, World.wet_wide]
  · apply Clear.fits
    · rw [← swung_update hx]
      exact works.inner
    · exact split_silent dry.1 wet.1 emissionTimescale
  · apply Clear.fits
    · rw [← swung_update hx]
      exact works.outer
    · exact split_silent dry.2 wet.2 emissionTimescale
  · rw [← swung_update hx]
    show emissionTimescale • (_ + _) ∈ duoSet _
    rw [smul_add]
    exact (isBox_duoSet fun _ => (Cap.goal_box _).scale _).add works.jet hg.duo

end VacuumFeedback

namespace VacuumFeedback

open Micro

variable [Scale] [Capacity] [Challenge] [AxisymmetricTransport] [Release]
  {x : Source} {a : ContinuationToEmission.Base timeTile} {h : Repair}

lemma outer_area (x : Source) (ha : Shallow a) (hh : h.Good) :
    Pale .wide (a.y + red (X x h) - (x.s .wet).oY) Repair.radius := by
  rw [Scene.oY, Scene.doY, X, ContinuousLinearMap.map_add, add_sub_add_comm,
    add_sub_cancel_left]
  exact (ha.y.add hh.X.red).mono (by tfast)

private lemma flux (x : Source) (ha : Shallow a) (hh : h.Good) (e) :
    Pale .wide
      (a.f e + (dt (X x h) + U • dz (X x h)) - (x.s .wet).oF)
      Shore.radius := by
  rw [Scene.oF, Scene.doF, X, add_sub_add_comm, add_sub_add_comm (dt _) _ _ _,
    ← smul_sub, ← dt.map_sub, ← dz.map_sub, add_sub_cancel_left]
  exact ((ha.f e).add (hh.X.dt.add (hh.X.dz.smul U))).mono (by tfast)

variable [Vacuum] [Spool]

/-- Error allowance on all three through-layer integrands. -/
abbrev allowance := Real.exp (-9.5e32)

variable [WideOnly] {t : Warp}

lemma netted_of_error (comp : x.Comparison .wet allowance) (ha : Shallow a) (hh : h.Good) :
    let c := finish x a h t
    Trim .wide (c.m - x.m .wet) allowance →
      Trim .wide (c.j - x.j .wet) allowance →
      Trim .wide (c.g - x.g .wet) allowance → Netted x a c := by
  let s := x.s .wet
  intro c hm hj hg
  rw [← World.wet_wide] at hm hj hg
  have y := comp.dy hm
  have f := comp.df hm hj
  have p := comp.jump hg
  rw [World.wet_wide] at y f p
  have out := outer_area x ha hh
  have bareChange := flux x ha hh
  constructor
  · rintro (_|_)
    · unfold Scene.dy at y
      have near := out.add y
      rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at near
      exact near.mono (by tfast)
    · exact out.mono (by tfast)
  · rintro (_|_)
    · unfold Scene.df at f
      have near := (bareChange .inner).add f
      rw [← add_sub_assoc, ← add_assoc, sub_add_cancel] at near
      exact near.mono (by tfast)
    · change Pale _ ((_ + (0 : Skt)) - s.oF) _
      rw [add_zero]
      exact bareChange .outer
  · exact fun e => (ha.p e).mono (by tfast)
  · exact fun e => (ha.W e).mono (by tfast)
  · change Pale .wide (AxisymmetricTransport.ip + s.bore +
      h.ip - (AxisymmetricTransport.ip + s.bore)) _
    rw [add_sub_cancel_left]
    exact hh.ip.mono (by tfast)
  · exact p.mono (by tfast)

end VacuumFeedback

/-! ## Discs through the feedback -/

namespace VacuumFeedback

variable [Scale]

private lemma bare_disc {a : 𝓡 → ContinuationToEmission.Base timeTile}
    {w : 𝓡 → ContinuationToEmission.Wall timeTile}
    (da : Disc a) (dw : Disc w) (e) :
    Disc (fun z => bare (a z) (w z) e) := by
  have x := dw.apply .X
  have d := (x.cmap dt).add ((Disc.const U).smul (x.cmap dz))
  unfold bare
  refine ((da.apply _).add d).add ?_
  cases e
  · exact ContinuationToEmission.disc_current (dw.apply .N) (dw.apply .J)
  · exact Disc.const _

variable [Challenge] [WideOnly]

private lemma split_disc {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] (a : X) {f : 𝓡 → X} (df : Disc f) :
    Disc (fun z => World.split a (f z)) := by
  apply Disc.pi
  intro i
  rcases i.dry_or_wet with rfl|rfl
  · exact Disc.const a
  · simpa only [World.split_wet]

variable [AxisymmetricTransport] [Vacuum] [SceneRule] [SceneRigLaw]
  {a : 𝓡 → ContinuationToEmission.Base timeTile}

omit [WideOnly] in
private lemma gate_disc {s : 𝓡 → Duo Scene} {w : 𝓡 → ContinuationToEmission.Wall timeTile}
    (ds : Disc s) (hs : ∀ z, ‖z‖ < 1 → SceneRule.test (s z))
    (da : Disc a) (dw : Disc w) :
    Disc (fun z => gate (s z .wet) (a z) (w z)) := by
  have sy := (da.apply .y).add ((dw.apply .X).cmap red)
  have y (e) : Disc (fun z => siteY (s z .wet) (a z) (w z) e) := by
    cases e
    · exact (sy.sub (dw.apply .N)).sub
        ((Disc.const _).add ((SceneRigLaw.diY ds hs).apply _))
    · exact sy.sub ((Disc.const _).add ((SceneRigLaw.doY ds hs).apply _))
  have f (e) : Disc (fun z => siteF (s z .wet) (a z) (w z) e) := by
    cases e
    · exact (bare_disc da dw _).sub ((Disc.const _).add ((SceneRigLaw.iF ds hs).apply _))
    · exact (bare_disc da dw _).sub ((Disc.const _).add ((SceneRigLaw.doF ds hs).apply _))
  have si := (Disc.const AxisymmetricTransport.ip).add ((SceneRigLaw.bore ds hs).apply .wet)
  have so := (Disc.const AxisymmetricTransport.op).add ((SceneRigLaw.dop ds hs).apply .wet)
  have ip := (dw.apply .inner).sub si
  have jump := (si.add ((dw.apply .G).cmap red)).sub so
  have sides := Disc.pi (fun e =>
    (y e).prodMk ((f e).prodMk ((da.apply (.pot e)).prodMk (da.apply (.normal e)))))
  have bundle := sides.prodMk (ip.prodMk jump)
  exact bundle

variable [Capacity] [Release] [Spool] [ElasticDrive.Playbook] [Release.Law] [Meters]
  [SceneLaw] [BedEst] [ExteriorPotential.LowQual]
    [ExteriorPotential.WSharpAPI] [ExteriorPotential.API] [MetersLaw] [BedLaw]
  {x : 𝓡 → Source} {g : 𝓡 → Cap.Goal}

lemma update_disc [SceneRawLaw] {h : 𝓡 → Repair} {t : 𝓡 → Warp}
    (dx : Disc x) (hx : ∀ z, ‖z‖ < 1 → (x z).Good)
    (da : Disc a) (dg : Disc g) :
    let c := fun z => finish (x z) (a z) (h z) (t z)
    Disc c →
      (∀ z, ‖z‖ < 1 → Netted (x z) (a z) (c z)) →
      (∀ b i, Disc (fun z => (c z).res b i)) →
      Disc (fun z => update (x z) (a z) (h z) (t z) (g z)) := by
  intro c dc net res
  have ds := Source.rig_scene dx hx
  have hs := fun z hz => (hx z hz).result.test
  have gate := gate_disc ds hs da dc.fst
  have handle : Disc (fun z => handle (x z) (a z) (c z)) := split_disc _ gate
  have s := Shore.disc handle ds (fun z hz => (net z hz).handle) hs
  suffices e : Disc (fun z => swung (x z) (a z) (c z) (g z)) from
    e.congr (fun z hz => swung_update (hx z hz) _ _ _ _)
  refine Disc.prodMk (split_disc _ ?_)
    (s.inner.prodMk (s.outer.prodMk (s.jet.add (split_disc _ dg))))
  exact .pi₂ fun b i => (Disc.const _).prodMk
    (((dx.fst.apply .wet).apply₂ b i).snd.sub (res b i))

end VacuumFeedback

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
