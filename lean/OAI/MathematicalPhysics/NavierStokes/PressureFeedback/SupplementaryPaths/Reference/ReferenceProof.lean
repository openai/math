module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playback
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.SupplementaryPaths

open Analysis.AsymptoticField Set MovingDomain
open scoped FastCol

namespace Reference

open Filter Repinning Cadence PressureFeedback ReferenceMotion PressureFeedback LaunchLabels Ports
open scoped Topology

/-! ### The reference journey -/

section

variable [p : Params]
wvariable Plate.OnScreen

private theorem vertical : dz potential = Plate.n := by
  funext x j
  by_cases e : j = 2
  · subst j; simp [dz, asymptoticUnitVec, potential]
  · rw [Plate.n, Plate.OnScreen.front.n_line x j e]
    simp [dz, asymptoticUnitVec, e]

wvariable FarApart

private theorem ground : Ground PortEnvironment.shelf (Real.exp (p.B 403)) (Real.exp (p.B 303))
    (Real.exp (p.B 303)) potential where
  reg := Plate.OnScreen.front.reg.apply 2
  supp _ hx := PortEnvironment.Shelf.k (Plate.OnScreen.front.n_inside _ (fun h =>
    hx (congrFun h 2)))
  jet x := (((Plate.OnScreen.front.n_jet x).apply 2).mono_set
    (widths_ball (Real.exp_pos _) (by tfast) (by tfast))).mono (by tfast)

end

section

wvariable Plate.CurrentLaws

private theorem live {i} (hi : i ≤ t1.m) :
    (Plate.play i).Live Plate.n i (LaunchDepth.Track.screen t1 i) (yard 8) :=
  Plate.CurrentLaws.screen (r := 8) hi (by norm_num) (by norm_num)

wvariable YardLaws Days Plate.OnScreen Placard

private theorem tour {i : ℕ} (hi : i ≤ t1.m) :
    Tour t1 i (yard 8) (yard 1) WindingPlacement.gate₁ potential (Plate.y i) 0 0 := by
  have live := live hi
  refine {
    time := LaunchDepth.Track.open_screen t1 i
    start := Week.launch_path hi
    op := YardLaws.region _
    inset := YardLaws.margin (by norm_num) (by norm_num)
    euler := live.pure
    size := fun _ hx => (Plate.OnScreen.steps hi).cage _ hx.1 _ (yard8_band hx.2)
    anchor := fun _ hx => Placard.launch hi _ (work_disk (yard8_band hx))
    launch := vertical.symm ▸ live.start0
  }

end

public theorem reference :
    WStep (FarApart GridOK Calendar Routes YardLaws Days
      Plate.OnScreen Plate.CurrentLaws Placard Weather)
      (: Laws) := by
  filter_upwards
  intros
  have hold : Holds (yard 1) potential := by
    change Function.support (ccurl univ (dz potential)) ⊆ _
    rw [vertical]
    exact Plate.CurrentLaws.support
  refine ⟨Roll.ok₁ le_rfl, vertical, hold, ground, hold.mono (yard_mono (by norm_num)),
    Weather.one.forecast le_rfl Weather.one.initial, Late.zero .., tour, ?_⟩
  intro i j hij hj z hz
  have w := yard8_band hz.2
  exact ((Plate.OnScreen.same (hij.trans hj)).2.2 ⟨Days.nest hij hj hz.1, w⟩).trans
    ((Plate.OnScreen.same hj).2.2 ⟨hz.1, w⟩).symm

/-! ### The shortfall field -/

section

variable [p : Params]
wvariable BufferedCylinder.Day BufferedCylinder.Hall FarApart

-- Potential shortfall activity window. It ends near the depth-N
-- gate and in particular before parking.
private abbrev window := Icc (t1.start 0) (t1.gate nodeN + lag)

private theorem in_gate {t} (h : t ∈ window) : t ∈ (LaunchDepth.Track.toGate t1) nodeN :=
  (mem_thicken_Iic' (Real.exp_pos _)).mpr ((lag_fringe _).of_le h.2)

section
wvariable Laws GridOK

private theorem times {t} (h : t ∈ window) :
    t ∈ Ioo startup 0.31 ∧ t ∈ (LaunchDepth.Track.screen t1) 0 ∧ t ≤ BufferedCylinder.Day.park := by
  have k : t ∈ (LaunchDepth.Track.path t1) 0 := subset_thicken (Real.exp_pos _) h.1
  have a : startup < t :=
    lt_trans (by norm_num [startup]) (Laws.ok.season.margin (Nat.zero_le _) k)
  have b : t < 0.31 :=
    Laws.ok.season.before (Laws.ok.route.to_mono GridOK.n.lt.le le_rfl (in_gate h))
  refine ⟨⟨a, b⟩, ⟨Icc_subset_hours ⟨(startup_pos.trans a).le,
    (b.trans (lt_trans (by norm_num) Slot.one_lt_last)).le⟩, k⟩, ?_⟩
  exact le_of_not_gt fun c => Set.disjoint_left.mp
    (Laws.ok.route.disjoint GridOK.n.lt le_rfl) (in_gate h) (subset_thicken (Real.exp_pos _) c.le)

end

-- Actual arrears: variation modulated by a gap supported there.
wvariable BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK

private abbrev gap := light₁ 0 - light₁ nodeN

private theorem mild_gap : Mild gap := lighting₁.mild 0 |>.sub (lighting₁.mild nodeN)

wvariable GridOK

private theorem stamp {t} (h : gap t ≠ 0) : t ∈ window :=
  lighting₁.window GridOK.timed₁ GridOK.n.pos GridOK.n.lt.le h

wvariable Plate

private abbrev variation := (Plate.play 0).layer.b1

private abbrev arrears := dim gap variation

private theorem arrears_zero {t} (h : t ∉ window) : arrears t = 0 := by
  rw [arrears, dim, not_ne_iff.mp (mt stamp h), zero_smul]

variable [NearlyInternal.ColKernelTheory]
wvariable Laws Plate.OnScreen

private theorem arrears_div (t x) : cdiv univ (arrears t) x = 0 := by
  refine (cdiv_smul_post (variation t) (gap t) x).trans ?_
  by_cases h : gap t = 0
  · rw [h, zero_smul]
  have s := (times (stamp h)).2.1
  rw [((Plate.OnScreen.steps (Nat.zero_le _)).evolve.delta_laws
    (HyperfiniteJoining.zero_mem_scope s) x).1,
    smul_zero]

private theorem arrears_reg : RegularOn (Function.uncurry arrears) (univ ×ˢ univ) := by
  have ht := LaunchDepth.Track.open_screen t1 0
  have ht' : OpenRep windowᶜ := kSet_Icc.cSet.openRep_compl
  have h₁ : RegularOn (Function.uncurry arrears) (LaunchDepth.Track.screen t1 0 ×ˢ univ) :=
    (mild_gap.reg.after RegularOn.id.fst).smul
      ((Plate.OnScreen.steps (Nat.zero_le _)).evolve.reg_b1.mono
        fun _ hx => ⟨HyperfiniteJoining.zero_mem_scope hx.1, hx.2⟩)
  have h₂ : RegularOn (Function.uncurry arrears) (windowᶜ ×ˢ univ) :=
    (RegularOn.const 0).congr fun _ hx => congrFun (arrears_zero hx.1) _
  apply (h₁.union h₂ (ht.prod .univ) (ht'.prod .univ)).mono
  intro x hx
  exact (em (x.1 ∈ window)).imp (fun h => ⟨(times h).2.1, trivial⟩) (fun h => ⟨h, trivial⟩)

/-! ### Exterior pricing -/

wvariable Days Depth₁ Plate.Exterior

private abbrev price := Real.exp (-p.B 419)

-- Though depth pays the exterior price only in the activity window,
-- we can test at all times.
omit [NearlyInternal.ColKernelTheory] [Plate.OnScreen] in
open Metric HyperfiniteJoining in
private theorem exterior (t x) {r : ℝ} (wide : t ∈ window → 1 < ‖x‖ ∧ r ≤ ‖x‖) :
    JetBound (closedBall 0 sight ×ˢ closedBall 0 r) (Function.uncurry arrears) (t, x) price := by
  by_cases h : t ∈ window
  · obtain ⟨hx, hr⟩ := wide h
    have f := (Plate.Exterior.first_variation t
      ⟨Days.enter ▸ h.1, (times h).2.2⟩ x hx).mono_set
        (prod_mono Subset.rfl (closedBall_subset_closedBall hr))
    refine (((mild_gap.jet t).comp_fst (p := (t, x)) ?_).smul f).mono ?_
    · exact fun z hz => (show ‖z.1‖ ≤ HyperfiniteJoining.sight by simpa using hz.1).trans (by tfast)
    · rw [one_mul]
      have b := Depth₁.line.toGate (Nat.zero_le _) GridOK.n.lt.le (in_gate h)
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        (GridOK.n.lo.trans b)).trans (by tfast)
  refine ((JetBound.const (0 : AsymptoticVector3)).mono
    (by rw [norm_zero]; exact (Real.exp_pos _).le)).congr ?_
  have e : ∀ᶠ z in 𝓝 (t, x), z.1 ∉ window :=
    (continuous_fst.tendsto (t, x)).eventually
      ((show IsClosed window from isClosed_Icc).isOpen_compl.mem_nhds h)
  exact e.mono fun z hz => congrFun (arrears_zero hz) _

wvariable Safety
variable [HarmFrame] [HarmColShift]

open TwoRegionControl Slot Metric HyperfiniteJoining in
private theorem exposure {d : Dial} (hd : d.OK) :
    Exposed d arrears (Real.exp (-p.B 418)) := by
  have joint : Joint arrears := arrears_reg.ni.mono fun _ _ => ⟨trivial, trivial⟩
  have st : 0 < sight := Real.exp_pos _
  have loss : price ≤ Real.exp (-p.B 418) := by tfast
  have spatial {t} {D r}
      (wide : t ∈ window → ∀ x ∈ D, 1 < ‖x‖ ∧ r ≤ ‖x‖) :
      Window (arrears t) D r (Real.exp (-p.B 418)) :=
    ⟨(arrears_reg.holdLeft trivial).mono (subset_univ _), fun x _ => arrears_div t x,
      fun x hx => ((exterior t x (fun h => wide h x hx)).mono loss).right
        fun _ hv => ⟨mem_closedBall_self st.le, hv⟩⟩
  apply joint.exposed hd
  · exact fun _ _ hs => arrears_zero fun h => (times h).1.1.not_ge hs
  · -- Send aperture: reprice at fixed observation point in exterior.
    intro x hx
    have y : 1 < ‖sendAt x‖ := (norm_sendAt hx).symm ▸ radius_far
    refine (hd.smooth_pair (D := sight⁻¹) (B := price) (by tfast) (by tfast)
      (arrears_reg.holdRight trivial) fun t => (exterior t _ (fun _ => ⟨y, le_rfl⟩)).left ?_).2.mono
        (by tfast)
    exact fun _ hv => ⟨mem_closedBall_zero_iff.mpr (by simpa only [inv_inv, mem_ofPred_eq] using hv),
      mem_closedBall_self (norm_nonneg _)⟩
  · -- Receive aperture is too late.
    exact fun _ _ => ((PathExtensionBound.zero _).mono
      (Real.exp_pos _).le).congr hd.clock fun _ ht =>
      have late := ExposureLaw.later (ExposureLaw.phi (mem_image_of_mem _ ht))
      congrFun (arrears_zero fun h => (times h).1.2.not_gt
        (lt_trans (by norm_num : (0.31 : 𝓡) < 0.99) late)) _
  · intro t ht
    apply spatial
    rintro _ _ ⟨x, hx, rfl⟩
    rw [norm_side hx]
    exact ⟨Assembly.norm_rSide, le_rfl⟩
  · intro t ht
    apply spatial
    intro h x hx
    have early := (times h).1.2.le.trans (show (0.31 : 𝓡) ≤ 0.37 by norm_num)
    have far : 1 < ‖x‖ := lt_of_not_ge fun h => (Safety.early early _ h).away ht hx
    exact ⟨far, le_trans (by tfast) far.le⟩

end

/-! ### Accounting -/

section

wvariable GridOK BufferedCylinder.Signal Plate.CurrentLaws

private theorem visible [NearlyInternal.ColKernelTheory] : Visible circle := by
  apply visible_dim
  intro t _ _
  change Regular (MovingDomain.freeze (MovingDomain.glow _ _ _) t)
  rw [MovingDomain.freeze_glow]
  exact ((live GridOK.n.lt.le).circle.velocity t).regular_glow

wvariable FarApart BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK

private abbrev first := (Plate.play 0).leading

private theorem deployed_eq :
    EqOn (deployed light₁ (yard 8) Plate.y) (dim (light₁ 0) first) hours := by
  apply dim_eqOn
  intro t ht h
  have g : t ∈ (LaunchDepth.Track.screen t1) 0 :=
    ⟨ht, lighting₁.path GridOK.timed₁.laws (Nat.zero_le _) h⟩
  exact (funext (aura_glow g)).trans ((live (Nat.zero_le _)).self0 _ g)

wvariable Days Plate.OnScreen

private theorem circle_eq : EqOn circle (dim (light₁ nodeN) variation) hours := by
  apply dim_eqOn
  intro t ht h
  have g : t ∈ common nodeN := (Days.card GridOK.n.lt.le).common_after ht
    ((lighting₁.open_stamp GridOK.timed₁.laws GridOK.n.lt.le h).2 GridOK.n.pos.ne')
  exact ((live GridOK.n.lt.le).self1 _ ((Days.card GridOK.n.lt.le).common_subset g)).trans
    (Week.of_same (Plate.OnScreen.same GridOK.n.lt.le) g).agree.b1

wvariable Program.Reference Plate.Source

private theorem source :
    EqOn Base.source (deployed light₁ (yard 8) Plate.y +
      Slot.tau • (circle + arrears)) hours := by
  intro t ht
  rw [Plate.Source.eq _ ht, Program.Reference.fade,
    Pi.add_apply, Pi.smul_apply, Pi.add_apply, circle_eq ht, deployed_eq ht]
  change light₁ 0 t • (first t + Slot.tau • variation t) =
    light₁ 0 t • first t + Slot.tau •
      (light₁ nodeN t • variation t + (light₁ 0 t - light₁ nodeN t) • variation t)
  rw [smul_add, smul_comm _ Slot.tau, sub_smul, add_sub_cancel]

end

public theorem shortfall [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (FarApart GridOK BufferedCylinder.AppointmentOK
      BufferedCylinder.SignalOK Laws Plate.CurrentLaws
        Days Plate.OnScreen Depth₁ Plate.Exterior
        Safety Program.Reference Plate.Source)
      (: Shortfall) := by
  filter_upwards
  intros
  refine ⟨visible, ?_⟩
  intro d hd
  have x := exposure hd
  have v := Laws.journey.visible Laws.ok lighting₁
  have both := visible.add x.visible
  rw [leakage, emit_hours source, emit_add v (both.smul _), emit_smul both,
    emit_add visible x.visible, add_sub_cancel_left, smul_add, add_sub_cancel_left]
  exact x.cash.smul _

end Reference
end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
