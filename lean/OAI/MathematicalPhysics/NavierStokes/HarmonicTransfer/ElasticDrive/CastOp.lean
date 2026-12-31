module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Bundle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrialLink
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Full Engine: the update on pairs

Given the wide-active solution (`bundle`), we form the moment update
used to solve through the wake. It is analytic and bounded on a domain
of pairs; importantly, `bundle` uses one solver for all drives (narrow
or wide). Its preservation of small differences comes from analyticity,
without referring to the particle-level solution procedure.

We also show compatibility of this full update with front data from the
direct masked engine, and give consequences of having reached a full
solution.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Packet Set
open scoped FastPack

namespace PairUpdate

/-! ### Bounds on active pairs

Single-world fields of a suitable paired state are in working domains.
Also its pair of drives can be interpolated on a disc in the domain for
the target width.
-/

section
variable [Scale] [Challenge]

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

private def arc (x : Duo X) (t : 𝓡) := x .wet - t • duoDiff x

private theorem mem_arc {S : Set X} (h : IsDisk S) {x : Duo X}
    (hx : x .wet ∈ S) (hd : duoDiff x ∈ S) {t} (ht : ‖t‖ < 1) :
    arc x t ∈ S :=
  h.sub hx (h.smul ht.le hd)

variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]

private theorem diff_norm {S : Set X} {f : X → Y} {x : Duo X} (hr : RigOn f S)
    (hm : ∀ y ∈ S, ‖f y‖ ≤ 1) (hx : ∀ t, ‖t‖ < 1 → arc x t ∈ S) :
    ‖duoDiff (fun w => f (x w))‖ ≤ 1 := by
  have a : Disc (arc x) := (Disc.const _).sub (Disc.id.smul (.const _))
  have p := (hr a hx).norm_sub_zero_le (fun _ ht => hm _ (hx _ ht))
    (z := duoGap) (by cost_le)
  apply le_of_mul_le_mul_left _ (show 0 < ‖duoGap‖ by cost_le)
  rw [← norm_smul, smul_duoDiff, norm_sub_rev]
  simpa only [arc, zero_smul, sub_zero, smul_duoDiff, sub_sub_cancel] using p

end

variable [Reference] {s : Duo State}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {a : Tile X} {f : State → Packet a} {c : ℝ}

private theorem close (h : Covered f s c (Real.exp (-2e3))) (w : World) :
    WOver (f (s w) - f origin) tWeight univ (.const Drive.error) :=
  (h.delta.bound.all w).mono (by cost_le)

private theorem close_arc (h : Covered f s c (Real.exp (-2e3))) {t} (ht : ‖t‖ < 1) :
    WOver (arc (f ∘ s) t - f origin) tWeight univ (.const Drive.error) := by
  have b := (IsTest.wOver (b := a) (A := .const Drive.error) (by cost_le) tWeight univ).disk
  rw [arc, sub_right_comm]
  refine b.sub (close h _) (b.smul ht.le ?_)
  have d : WOver (duoDiff ((f ∘ s) - fun _ => f origin)) tWeight univ (.const (Real.exp (-2e3))) :=
    h.delta.bound.diff
  rw [duoDiff_sub, duoDiff_const, sub_zero] at d
  exact d.mono (by cost_le)

private theorem good_arc [Panel a] (h : Covered f s c (Real.exp (-2e3))) {t} (ht : ‖t‖ < 1) :
    Good Challenge.goal (arc (f ∘ s) t) :=
  mem_arc (IsTest.good _).disk (h.fits.good .wet) h.fits.good_diff ht

end

variable [Vacuum] (hs : Bounds s (Real.exp (-2e3))) (hi : (fun w => (s w).input) ∈ inputBox)
include hs hi

private theorem drive_ok (w b) : ((s w).drive b).OK w.width b := by
  have g := close hs.gr w
  have y := close (hs.dY b) w
  have p := close (hs.p b) w
  exact ⟨(hi.1 w).gr, (hi.1 w).gr_real, (hs.dY b).fits.good w, (hs.p b).fits.good w, g, y, p⟩

private theorem drive_arc (b) (t) (ht : ‖t‖ < 1) :
    (arc (fun w => (s w).drive b) t).OK Challenge.goal b :=
  have h : (arc (fun w => (s w).input) t).OK Challenge.goal :=
    mem_arc (Input.box _).toIsDisk (hi.1 .wet) hi.2 ht
  have g := close_arc hs.gr ht
  have y := close_arc (hs.dY b) ht
  have p := close_arc (hs.p b) ht
  have a := good_arc (hs.dY b) ht
  have b' := good_arc (hs.p b) ht
  ⟨h.gr, h.gr_real, a, b', g, y, p⟩

variable [Base] [GratingSpectrum] [Wake.Factory] [Ride.Solver] [CastLaw]

private theorem active_diff (b) : ‖duoDiff (fun w => (s w).active b)‖ ≤ 1 :=
  diff_norm (CastLaw.rig .wet b) (fun _ hd => (CastLaw.good .wet hd).norm)
    (drive_arc hs hi b)

end

/-! ### Update -/

section
variable [Scale] [Challenge] [Reference] [Capacity] [Demand] [DirectMap]
  [Elastic] [Rectification.Solver] [ReferenceLaw] [ElasticOp] [Vacuum] [FormLaw]
  {i : Duo Input} {r : Duo Rows}

private theorem form_ok (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (w b) :
    ((form i r w).drive b).OK w.width b :=
  drive_ok (FormLaw.bounds hi hr) (nearbyInput.subset hi) w b

variable [Base] [GratingSpectrum] [Wake.Factory] [Ride.Solver] [CastLaw]

private theorem form_diff (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (b) :
    ‖duoDiff (fun w => (form i r w).active b)‖ ≤ 1 :=
  active_diff (FormLaw.bounds hi hr) (nearbyInput.subset hi) b

section
variable [ElasticOpLaw] [ExteriorPotential.API] [ExteriorPotential.Join] [ActiveCore] [CoreLaw]
  [ElasticLaw] [BoreLaw] [Admission]

private theorem step : ∃ _ : FullOp, ∃ _ : CastOpLaw, WakeOpLaw := by
  let u : FullOp := ⟨fun i r w b => ((form i r w).active b).output⟩
  refine ⟨u, ⟨fun _ _ _ _ => rfl, form_ok⟩, ?_⟩
  constructor
  · intro i hi r hr
    have g (w b) := CastLaw.good w (form_ok hi hr w b)
    refine ⟨max_le ?_ ?_, fun w b => (g w b).output⟩
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      exact fun b => (norm_fst_le _).trans ((norm_snd_le _).trans
        ((norm_snd_le _).trans (g .dry b).norm))
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      exact fun b => (norm_fst_le _).trans ((norm_snd_le _).trans
        ((norm_snd_le _).trans (form_diff hi hr b)))
  · refine RigOn.pi fun w => RigOn.pi fun b => ?_
    have f := rig_form.apply w
    have d := (State.rig_drive (by
      rintro _ ⟨_, h, rfl⟩
      exact (FormLaw.bounds h.1 h.2).valid w) b).comp_image f
    exact ((CastLaw.rig w b).comp d (fun _ h => form_ok h.1 h.2 w b)).snd.snd.fst
  · funext w b
    change ((form seedInput seedRows w).active b).output = _
    rw [form_seed, State.active, CastLaw.seed]
    exact congrFun (ActiveCore.output ReferenceLaw.core) b
  · intro i r hi hr hm w b
    obtain ⟨e, hc⟩ := CoreLaw.solve (direct_mask _) ((nearbyInput.subset hi).1 w)
    have h := form_match hi hr hm w
    rw [← ActiveCore.output hc]
    exact CastLaw.mixed w (form_ok hi hr w b) (hc.trial.equipped b)
      (congrArg Input.gr e.symm) (h.dY b)
      (h.p stable_front ((FormLaw.bounds hi hr).valid w) hc.trial.bore.edge.valid b)

end

variable [Playbook] [FullOp] [CastOpLaw] [SolvedLaw]

private theorem full : CastFullLaw where
  good h w b := by
    have t := SolvedLaw.solved h
    rw [← t.form]
    exact CastLaw.good w (form_ok t.near_input t.near_rows w b)
  output h w b := by
    have t := SolvedLaw.solved h
    have e := congrFun (congrFun t.fixed w) b
    rwa [CastOpLaw.step, t.form] at e
  diff h b := by
    have t := SolvedLaw.solved h
    rw [← t.form]
    exact form_diff t.near_input t.near_rows b

end

/-! ### Compatibility for the all-narrow problem -/

section

variable [Scale] [Challenge] [Reference] [Capacity] [Demand] [DirectMap]
  [Elastic] [Rectification.Solver] [ReferenceLaw] [ElasticOp] [Vacuum]
  [Base] [GratingSpectrum] [Wake.Factory] [Ride.Solver] [ActiveCore] [CoreLaw] [FullOp]
  [NarrowOnly] [CastOpLaw] [ElasticDryLaw] [CastLaw]

private theorem dry : DryOpLaw where
  step_direct hi := by
    intro r hr
    funext w b
    obtain rfl := w.eq_dry NarrowOnly.eq
    let hd : Direct false World.dry.width := fun _ => rfl
    obtain ⟨e, hc⟩ := CoreLaw.solve hd ((nearbyInput.subset hi).1 .dry)
    have hu : form _ r .dry = directSolve false _ :=
      Prod.ext e.symm (Prod.ext rfl ((ElasticDryLaw.dry (nearbyRows.sub_elasticDomain hr)).trans
        hc.trial.elastic_eq.symm))
    rw [CastOpLaw.step, State.active, CastLaw.eq_play (CastOpLaw.drive_ok hi hr .dry b), hu]
    exact congrFun (ActiveCore.output hc) b

end
end PairUpdate

theorem buildOp :
    WStep (ReferenceLaw FormLaw CastLaw Admission ElasticOpLaw
      ExteriorPotential.API ExteriorPotential.Join ActiveCore
      CoreLaw ElasticLaw BoreLaw)
      (FullOp CastOpLaw : WakeOpLaw) := by
  filter_upwards
  intros
  exact PairUpdate.step

theorem buildCastFull :
    WStep (ReferenceLaw FormLaw CastLaw CastOpLaw SolvedLaw) (: CastFullLaw) := by
  filter_upwards
  intros
  exact PairUpdate.full

theorem buildDry :
    WStep (ReferenceLaw ActiveCore CoreLaw NarrowOnly CastOpLaw ElasticDryLaw CastLaw)
      (: DryOpLaw) := by
  filter_upwards
  intros
  exact PairUpdate.dry

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
