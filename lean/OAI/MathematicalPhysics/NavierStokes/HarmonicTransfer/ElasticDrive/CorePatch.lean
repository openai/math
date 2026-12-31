module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrialLink
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Perturb.AlgebraOfResiduals
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro

/-!
# Active drives near the reference; compatibility

These drives are admissible for

* direct solution (including wide if masked);
* wake solution, using the direct solution at the reference as base.

We also show a stability result for the direct solve:
its change from the corresponding solution (same masking) at
the reference is tiny. This allows us to identify the two solutions.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Set Ride Packet
open scoped FastPack

namespace Admitting

section

variable [Scale]

/-! ## Direct solution bound on played perturbations -/

private theorem bound {μ w M x r} (h : Ride.Good μ w M x r) :
    ‖Run.play r‖ ≤ 1 := by
  have play {f : Qpkt} (hf : WOver f pWeight univ (.const 1)) : ‖playQ f‖ ≤ 1 :=
    (deckQ.norm_play_le f).trans hf.norm_const
  have vel {f : Qpkt} (hf : VelBounds f) : ‖playQ f‖ ≤ 1 :=
    (deckQ.norm_play_le f).trans (hf.norm.trans (by tfast))
  refine max_le (vel h.du) (max_le (vel h.dv) (play ?_))
  intro p hp _
  exact (h.dm.bound _ _ _ hp (mem_qPatch_self _)).mono (by
    cost_le [h.ready.budget.nonneg p.2, h.ready.budget.le_one p.2])

/-! ## Perturbing an equipped drive -/

variable {μ : Bool} {w : Width} {d : Drive}

private theorem mask {f} (h : PressBounds false f) : PressBounds μ f := by
  cases μ
  · exact h
  have le z := mul_le_mul_of_nonneg_left (maskGain_true false z)
    (show 0 ≤ ‖A‖ * ‖D‖^200 by tfast)
  exact ⟨fun z => (h.bound z).mono ⟨le z, le z, le_rfl⟩,
    fun z hz => (h.out z hz).mono ⟨le z, le z, le_rfl⟩, h.up⟩

private theorem widen (h : d.Equipped false .narrow) :
    d.Equipped μ w :=
  ⟨h.gr.widen _, h.gr_real, h.dY.widen, h.p.widen, h.area, mask h.press⟩

private theorem grate {g : Skt} (h : Grating w g)
    (he : WOver g tWeight univ (.const Drive.error))
    {t : 𝓡} (ht : ‖t‖ ≤ Real.exp 100) :
    Grating w (t • g) := by
  have hsize : WOver (t • g) tWeight univ gratingCost :=
    ((h.size.inf he).smul_bound ht).mono (by cost_le)
  exact h.scale_of_size (fun _ => algebraMap 𝓡 𝓒 t) hsize fun i =>
    (algebraMap_smul 𝓒 t (g i)).symm

variable [Vacuum] [Reference] {b : Bank}
    (o : (origin.drive b).Equipped false .narrow)
include o

private theorem arc (h : d.OK w b) {t : 𝓡} (ht : ‖t‖ ≤ Real.exp 100) :
    (t • (d - origin.drive b) + origin.drive b).Equipped μ w := by
  have a := widen (μ := μ) (w := w) o
  have y := (h.dY.sub a.dY).smul t
  have p := (h.p.sub a.p).smul t
  have g := grate (h.gr.sub a.gr) h.gr_close ht
  have sm {f : Ypk} (hf : WOver f tWeight univ (.const Drive.error)) :
      WOver (liftQ (t • f)) pWeight univ (.const (Real.exp (-16))) :=
    (vert_liftQ.wOver (hf.smul_bound ht)).toP.mono (by cost_le)
  have real : star (t • (d.gr - (origin.drive b).gr)) = t • (d.gr - (origin.drive b).gr) :=
    by rw [star_smul, star_trivial, star_sub, h.gr_real, a.gr_real]
  let d₁ := origin.drive b
  let e := t • (d - d₁)
  refine ⟨g.add a.gr, (star_add ..).trans (congrArg₂ (· + ·) real a.gr_real),
    y.add a.dY, p.add a.p, ?_, ?_⟩
  · change AreaBounds (liftQ (e.dY + d₁.dY))
    rw [liftQ.map_add]
    exact a.area.add_small y.macro.compactLift (sm h.dY_close)
  · change PressBounds μ (liftQ (e.p + d₁.p))
    rw [liftQ.map_add]
    exact a.press.add_small (sm h.p_close)

private theorem equipped (h : d.OK w b) (μ) : d.Equipped μ w := by
  simpa only [one_smul, sub_add_cancel] using arc (μ := μ) o h (t := 1) (by tfast)

variable [Base] [GratingSpectrum] [Solver] [Elastic] [ActiveLaw]

private theorem change [SolverLaw] (h : d.OK w b) (hm : Direct μ w) :
    ‖leg μ b d - leg μ b (origin.drive b)‖ ≤ Real.exp (-100) := by
  let s := {d : Drive | d.Equipped μ w}
  have r : ∀ d ∈ s, Ready μ w (majorant b) (d.kit b) :=
    fun _ hd => (ActiveLaw.valid hm hd b).good.ready
  have g : RigOn (leg μ b) s := fun _ hp m =>
    ((SolverLaw.rig hm _).comp (Drive.rig_kit b) r hp m).map (Run.play.restrictScalars 𝓡)
  rw [← mul_one (Real.exp _)]
  exact g.norm_sub_le (fun _ hd => bound (SolverLaw.good hm (r _ hd))) (by tfast) (by tfast)
    (fun _ ht => arc o h (ht.trans (by tfast)))

/-! ## The wake Kit remains close -/

variable [Challenge] [GrateGood]

private theorem near (h : d.OK w b) : Wake.Near w (wakeRef b) (d.wakeKit b) := by
  have a := widen (μ := true) (w := w) o
  have hm := direct_mask w
  have r : Ready true w _ (d.kit b) :=
    (ActiveLaw.valid hm (equipped o h true) b).good.ready
  refine ⟨?_, r.dY_silent.playQ, r.fz_silent.playQ, r.fa_silent.playQ, r.fm_silent.playQ⟩
  let k := d.kit b - (origin.drive b).kit b
  let x := Kit.play k
  have r₀ : Ready true w _ (origin.kit b) :=
    (ActiveLaw.valid hm a b).good.ready
  have cz (f : Qpkt) : playQ (f - f) = 0 := by rw [sub_self, playQ.map_zero]
  have tz : Wake.Bound w Wake.radius 0 := TrainBound.zero.mono (by tfast)
  have z (f : Qpkt) : Wake.Bound w Wake.radius (playQ (f - f)) := (cz f).symm ▸ tz
  have rest : x.Z₀ = 0 := cz _
  have hp := vert_liftQ.isMacro (h.p.macro.sub a.p.macro)
  have hc := vert_liftQ.wOver h.p_close
  have pull {C} (L : Qpkt →L[𝓒] Qpkt)
      (h : WOver (L (liftQ (d.p - origin.p b))) tWeight univ C) :
      WOver (-L (liftQ d.p) - -L (liftQ (origin.p b))) pWeight univ C := by
    rw [← neg_sub', ← L.map_sub, ← liftQ.map_sub]
    exact h.neg.toP
  have e : d.wakeKit b - (wakeRef b).x = x := (Kit.play.map_sub ..).symm
  rw [e]
  refine ⟨Wake.Boost.of_bound (z _), z _, ?_, z _,
    by rw [rest]; exact Train.zero,
    by rw [rest, map_zero]; exact tz,
    by rw [rest, map_zero]; exact TrainBound.zero.mono (by tfast),
    by rw [rest, map_zero]; exact tz,
    by rw [rest, map_zero, mul_zero]; exact tz, ?_, ?_, ?_, z _⟩
  · refine (r.sym.m₀.sub r₀.sym.m₀).trainBound ?_
    change WOver (Base.m b + d.injection b - (Base.m b + _)) _ _ _
    rw [add_sub_add_left_eq_sub]
    have p := GrateGood.compile (h.gr.sub a.gr).toGrateShape
    have s := p.inject.size h.gr_close
    rw [GratingSpectrum.feed.map_sub] at s
    cases b
    · exact s.mono (by cost_le)
    · change WOver (0 - 0) _ _ _
      rw [sub_self]
      exact WOver.zero.mono (by cost_le)
  · refine (r.sym.dY.sub r₀.sym.dY).trainBound ?_
    change WOver (liftQ _ - liftQ _) _ _ _
    rw [← liftQ.map_sub]
    exact (vert_liftQ.wOver h.dY_close).toP.mono (by cost_le)
  · refine (r.sym.fz.sub r₀.sym.fz).trainBound ?_
    exact (pull _ (hc.gz hp.z)).mono (by cost_le)
  · refine (r.sym.fa.sub r₀.sym.fa).trainBound ?_
    exact (pull _ hc.da).mono (by cost_le)

end

section

variable [Scale] [Challenge] [Base] [GratingSpectrum] [Vacuum] [Solver] [Reference]
  [Elastic] [DirectMap] [Capacity] [Rectification.Solver] [Demand] [ReferenceLaw]
  [SolverLaw]
  [GrateGood] [ActiveLaw] [ActiveCore]

private theorem admit : Admission := by
  have t := ReferenceLaw.core.trial
  have o := ActiveLaw.equipped t
  constructor
  · intro b
    have r := ActiveCore.regular ReferenceLaw.core ReferenceLaw.feed b
    exact ⟨⟨_, ActiveLaw.good t b⟩, ActiveLaw.kit_real t b,
      ActiveLaw.real t b, r.run_short.du, r.run_short.dv,
      r.run_rate.du, r.run_rate.dv⟩
  · intro w b
    have a := widen (μ := false) (w := w) (o b)
    refine ⟨a.gr, a.gr_real, a.dY, a.p, ?_, ?_, ?_⟩
    all_goals
      rw [State.drive, sub_self]
      exact WOver.zero.mono (by cost_le)
  · exact fun h => equipped (o _) h
  · exact fun h => near (o _) h
  · intro w b d h μ hm
    exact change (o _) h hm

end

end Admitting

theorem buildAdmission :
    WStep (Challenge ReferenceLaw SolverLaw
      GrateGood ActiveLaw ActiveCore)
      (: Admission) := by
  filter_upwards
  intros
  exact Admitting.admit

/-!
## Compatibility of wake and direct runs

For the active particles we have two solutions through the front:
the direct masked one with sharp bounds throughout the interaction,
and the dispersive wake solution (also solves beyond the front).

Here we show they agree. We have uniqueness through the front for the
wake solver, but only among candidates close to the reference. However
the **change** in masked solution from that over reference data is
small enough to add to the reference to make such a candidate.
-/

namespace Casting

open Wake (Agrees Candidate)
open Wake.Perturb

variable [Scale]

abbrev LinkedRun := RelRun Agrees

private theorem LinkedRun.symm {x y} (h : LinkedRun x y) : LinkedRun y x :=
  ⟨h.du.symm, h.dv.symm, h.dm.symm⟩

private theorem LinkedRun.trans {x y z} (h : LinkedRun x y) (h' : LinkedRun y z) :
    LinkedRun x z :=
  ⟨h.du.trans h'.du, h.dv.trans h'.dv, h.dm.trans h'.dm⟩

/-! ## Enlarging a masked solution beyond the front -/

section

variable {u v p : Run PhysQ}

private theorem patched (h : LinkedRun v p) : LinkedRun u (u - v + p) := by
  have m {a b c} (h : Agrees b c) : Agrees a (a - b + c) := by
    intro x hx
    rw [TrigonometricField.add_apply, TrigonometricField.sub_apply, h hx, sub_add_cancel]
  exact ⟨m h.du, m h.dv, m h.dm⟩

private theorem extend_zero {u v : Run PhysQ} (h : u.All (Agrees 0)) (e : LinkedRun u v) :
    v.All (Agrees 0) :=
  ⟨h.du.trans e.du, h.dv.trans e.dv, h.dm.trans e.dm⟩

end

/-! ## Playing direct solutions -/

private theorem play {f g} (h : AtFront f g) : Agrees (playQ f) (playQ g) :=
  fun _ hx => deckQ.play_apply_congr hx.1 fun i => h i _ (deckQ.dom hx.1) hx.2

private theorem zero {f} (h : ZeroOnZ front f) : Agrees 0 (playQ f) :=
  fun _ hx => (deckQ.play_apply_eq_zero hx.1 fun i => h i _ (deckQ.dom hx.1) hx.2).symm

theorem play_front {x x'} (h : Kit.Rel AtFront AtFront x x') :
    RelKit Agrees (Kit.play x) (Kit.play x') :=
  ⟨play h.b₀, play h.v₀, play h.m₀, play h.Y₀, play h.Z₀,
   play h.dY, play h.fz, play h.fa, play h.fm⟩

theorem calm {x y μ w M} (h : Ride.Good μ w M x y) :
    (Run.play y).All (· ∈ Wake.Quiet w) :=
  ⟨⟨h.sym.du.train, h.silent.du.playQ⟩,
    ⟨h.sym.dv.train, h.silent.dv.playQ⟩,
    ⟨h.sym.dm.train, h.silent.dm.playQ⟩⟩

section

variable {w : Width}

private theorem near_play {f : Qpkt} (h : ‖2 * f - 1‖ < 1) :
    ‖2 * playQ f - 1‖ < 1 := by
  have e : playQ (2 * f - 1) = 2 * playQ f - 1 := by
    rw [Kit.playQ_sub, Kit.playQ_mul, Kit.playQ_two, deckQ.play_one]
  exact e ▸ ((deckQ.norm_play_le _).trans_lt h)

theorem play_mild {μ M x} (h : Ready μ w M x) : Mild (Kit.play x) :=
  ⟨near_play h.near₀, by rw [← Kit.play_Y]; exact near_play h.near⟩

private theorem residual_front {M x y} (h : Ride.Good true w M x y) :
    ((Kit.play x).residual (Run.play y)).All (Agrees 0) := by
  rw [h.ready.residual_play]
  exact ⟨zero h.equation.du, zero h.equation.dv, zero h.equation.dm⟩

end

/-! ## Compatibility -/

variable [Base] [GratingSpectrum] [Solver] [SolverLaw] [Vacuum] [Elastic] [ActiveLaw]
  {b : Bank} {d d' : Drive}

private theorem leg_front {μ w μ' w'} (hm : Direct μ w) (h : d.Equipped μ w)
    (hm' : Direct μ' w') (h' : d'.Equipped μ' w')
    (rel : Kit.Rel AtFront AtFront (d.kit b) (d'.kit b)) :
    LinkedRun (leg μ b d) (leg μ' b d') :=
  let k := SolverLaw.front hm (ActiveLaw.valid hm h b).good.ready
    hm' (ActiveLaw.valid hm' h' b).good.ready rel
  ⟨play k.du, play k.dv, play k.dm⟩

variable [Challenge] [Reference] [Admission]

omit [SolverLaw] in
private theorem candidate {w μ} (h : d.OK w b) (hm : Direct μ w) :
    Candidate w (wakeRef b) (leg μ b d - leg μ b (origin.drive b) + (wakeRef b).y) := by
  have c {d : Drive} (hd : d.OK w b) :=
    calm (ActiveLaw.valid hm (Admission.equipped hd _) b).good
  have a := c h
  have g := c (Admission.ok _ _)
  rw [Candidate, add_sub_cancel_right]
  exact ⟨⟨Wake.Quiet.sub a.du g.du, Wake.Quiet.sub a.dv g.dv, Wake.Quiet.sub a.dm g.dm⟩,
    Admission.change h hm⟩

variable [Wake.Factory] [Wake.Law]

omit [SolverLaw] in
theorem leg_narrow (h : d.OK .narrow b) : d.wakeRun b = leg false b d := by
  have hm : Direct false .narrow := fun _ => rfl
  have g := (ActiveLaw.valid hm (Admission.equipped h _) b).good
  have p := candidate h hm
  change Candidate _ _ (_ - (wakeRef b).y + _) at p
  rw [sub_add_cancel] at p
  exact Wake.Law.unique .dry (Admission.ref b) (Admission.near h) p g.residual_full

private theorem masked (w : World) (h : d.OK w.width b) :
    LinkedRun (d.wakeRun b) (leg true b d) := by
  have hm := direct_mask w.width
  have n := Admission.equipped (Admission.ok .narrow b) false
  have r := Admission.equipped (Admission.ok w.width b) true
  have glue : LinkedRun (leg true b (origin.drive b)) (wakeRef b).y :=
    leg_front hm r (fun _ => rfl) n
      (Drive.rel_front rfl (.refl _ _) (.refl _ _) b)
  have g := (ActiveLaw.valid hm (Admission.equipped h _) b).good
  have corner := patched (u := leg true b d) glue
  have residual := extend_zero (residual_front g) (agree_residual corner (play_mild g.ready))
  have hit := Wake.Law.front w (Admission.ref b) (Admission.near h) (candidate h hm) residual
  exact LinkedRun.trans hit corner.symm

theorem leg_mixed (w : World) (h : d.OK w.width b) (h' : d'.Equipped true w.width)
    (rel : Kit.Rel AtFront AtFront (d.kit b) (d'.kit b)) :
    LinkedRun (d.wakeRun b) (leg true b d') :=
  have hm := direct_mask w.width
  (masked w h).trans (leg_front hm (Admission.equipped h _) hm h' rel)

theorem wake_front (w : World) (h : d.OK w.width b) (h' : d'.OK w.width b)
    (rel : Kit.Rel AtFront AtFront (d.kit b) (d'.kit b)) :
    LinkedRun (d.wakeRun b) (d'.wakeRun b) :=
  (leg_mixed w h (Admission.equipped h' _) rel).trans (masked w h').symm

end Casting
end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
