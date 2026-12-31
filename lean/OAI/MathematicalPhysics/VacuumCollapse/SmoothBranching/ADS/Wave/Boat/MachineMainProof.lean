module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PortalTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKDoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Wave station operator

Proof of `HubTheory`. We apply the driven solvers in compatible strips.
This file has three parts:

1. checks on reception of packet inputs by the solver and the manipulation
   of the resulting wall output, including strip independence, comparison of
   regular and screen drives, and covariance in all but the rotation case;
2. Ward and Green identities, and rotation covariance as a consequence;
3. the leading (quartic-level) effective calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat

set_option autoImplicit false

-- uniform ambient context for these internal proofs

set_option linter.unusedSectionVars false

section

open ZoomCalc Lab Echo Screen

variable [Request] [Design] [Block] [Loom]

variable {v : Boat} {C : Tray} {e m : Bool} {p w k : ℝ} {l : Strip} {d : Helm}

/-! ## A general Ward transfer lemma -/

section

variable [OptNorm] [SecNorm] [FitTheory] [LoadTheory]

theorem Span.load (h : v.Span C e p k m l) : Load.Berth (v.grid.plan C m p l) k :=
  h.valid.load

theorem Light.cargo (hv : v.Light w C e p) (h : v.Span C e p k m l) :
    (v.grid.plan C m p l).Cargo v.x :=
  hv.toMatchGrid.extend h.ext

open Bank (pair_bilinear)

theorem Light.send_amp (hv : v.Light w C e p) (h : v.Span C e p k m l) :
    (v.grid.plan C m p l).g.send (amp • v.x) = v.target :=
  h.load.send_smul (hv.cargo h) amp

theorem cross_scale (a b : Fin 3 → K) (s : K) :
    cross3 a (s • b) = s • cross3 a b := by
  funext i
  fin_cases i <;> simp [cross3, arr3] <;> ring

/-- Ward identities transfer from wall to the grid. -/
public theorem Port.report_ward (hv : v.Port C e p) (hb : v.Berth C e p k m l) {D}
    (ht : (v.grid.plan C m p l).Tender k D) (hw : Ward v.actual v.target D) :
    (∀ φ, Bank.pair (v.grid.report D) (Bank.rPhase φ v.x) = 0) ∧
    Bank.pair (v.grid.report D) (Bank.rTime v.grid v.x) = 0 ∧
    (∀ a, cross3 a v.speed.Ω = 0 → Bank.pair (v.grid.report D) (Bank.rTurn a v.x) = 0) := by
  have pair_zero {y} (hy : (v.grid.plan C m p l).Cargo y)
      (h : pairW D ((v.grid.plan C m p l).g.send y) = 0) :
      Bank.pair (v.grid.report D) y = 0 := by
    rw [← hb.load.pair ht hy] at h
    rw [Grid.report, pair_bilinear.smul_left]
    exact mul_eq_zero_of_right _ h
  have c := (hv.cargo hb.toSpan).smul amp
  refine ⟨fun φ => ?_, ?_, fun a ha => ?_⟩
  · have hp := pair_zero (c.retain.freq φ) (by
      rw [hb.load.send_rPhase c φ, hv.send_amp hb.toSpan]
      exact hw.phase φ)
    rw [Bank.rPhase_smul, pair_bilinear.smul_right] at hp
    exact (mul_eq_zero.mp hp).resolve_left amp_pos.ne'
  · have z := c.retain.time hb.valid.reg
    have hp := pair_zero z.neg (by
      rw [hb.load.send_neg z, hb.load.send_rTime c, hv.send_amp hb.toSpan, neg_neg]
      exact hw.time)
    rw [pair_bilinear.neg_right, neg_eq_zero, (Bank.linear_rTime _).smul hv.toMatchGrid.plain,
      pair_bilinear.smul_right] at hp
    exact (mul_eq_zero.mp hp).resolve_left amp_pos.ne'
  · have z := c.retain.spin a
    have hp := pair_zero z.neg (by
      rw [hb.load.send_neg z, hb.load.send_rTurn c, hv.send_amp hb.toSpan, neg_neg]
      exact hw.axle a (by simp [actual, Speed.actual, cross_scale, ha]))
    rw [pair_bilinear.neg_right, neg_eq_zero, (Bank.linear_rTurn _).smul hv.toMatchGrid.plain,
      pair_bilinear.smul_right] at hp
    exact (mul_eq_zero.mp hp).resolve_left amp_pos.ne'

end

variable [OptNorm] [SecNorm] [Tidy] [Portal]
  [FitTheory] [LoadTheory] [Box.MotionTheory] [Box.StepTheory]
  [ArcTheory] [TidyTheory] [PortalTheory]

/-! # Part 1. Reception -/

theorem Light.tender (hv : v.Light w C e p) (h : v.Span C e p k m l) :
    (v.grid.plan C m p l).Tender k v.mom :=
  h.load.send (hv.cargo h)

theorem Light.mom_price (hv : v.Light w C e p) : Price (-(10^52 * w)) v.mom := by
  have h := hv.span_skim le_rfl
  exact (h.load.send_price (hv.cargo h) hv.x_price).mono (by zprice [hv.lower])

theorem Port.price_aux (hv : v.Port C e p) : Price (lumen/2 - c 113) v.target :=
  (exact_amp.price.smul hv.mom_price).mono (by zprice [])

theorem Port.door_aux (hv : v.Port C e p) (hb : v.Berth C e p k m l) :
    BaseDoor k (v.grid.plan C m p l) v.actual v.target := by
  have ht := hb.load.tender_smul (hv.tender hb.toSpan) amp
  exact ⟨hb.valid, rfl, hb.max, hv.actual_price.mono (by zprice []), ht.face, ht.signal,
    hv.price_aux.mono (by zprice [])⟩

namespace Stage

variable {X R : Type} [Reps X R] {V : X → Boat} {F : Family X}

theorem route (h : Stage F V) : F.Route where
  toValid := h.valid
  grid := by simp only [h.grid]; exact h.joint.grid
  ride hp := by
    simp only [h.grid]
    refine ⟨(h.move hp).grid, ?_⟩
    rcases h.step hp with h₁ | ⟨rfl, h₂⟩
    · exact .inl h₁
    · exact .inr ⟨fun _ _ => rfl, fun _ ht i =>
        (h₂.ratio (h.port _ (h.valid.mapsTo hp zero_mem_delta)).reg ht i).mono (by norm_num)⟩

theorem sails (h : Stage F V) : F.Sails (-c 112 : ℝ) (fun x => (V x).x) where
  cargo x hx := h.plan_eq x ▸ (h.port x hx).cargo (h.berth hx).toSpan
  price x hx := (h.port x hx).x_price
  joint := h.joint.x
  arc hp := (h.move hp).x

theorem input (h : Stage F V) :
    F.Signal (-c 112 - Load.loss F.k) (fun x => (V x).mom) := by
  simpa only [h.grid, Boat.mom] using h.route.send h.sails

theorem actual_aux (h : Stage F V) :
    F.Item (lumen - c 113) (fun x => (V x).actual) where
  price x hx := (h.port x hx).actual_price
  lifts := (LiftsOn.const _).smul h.joint.speed
  arc hp := arc_speed_smul (.const _) (h.move hp).speed

theorem door (h : Stage F V) (x) (hx : x ∈ F.dom) :
    BaseDoor F.k (F.plan x) (V x).actual (V x).target :=
  h.plan_eq x ▸ (h.port x hx).door_aux (h.berth hx)

theorem use_aux (h : Stage F V) :
    UseOpen F (lumen/2 - c 113) (fun x => (V x).actual) (fun x => (V x).target) where
  valid := h.valid
  cold x _ := h.cold x
  enough := by zprice [h.max]
  speed := h.actual_aux.mono (by zprice [])
  face := .mk (fun x hx => (h.door x hx).face) (fun x hx => (h.port x hx).price_aux)
    ((LiftsOn.const amp).smul h.input.face.joint)
    (fun hp θ z => (Arc.const amp).smul (h.input.face.arc hp θ z))
  signal x hx := (h.door x hx).signal

end Stage

theorem Admit.stable_aux (hv : v.Admit d C e p) {y}
    (hy : Bank.Tight C e p y) (ha : ∀ i, v.grid.u i = 0 → y i = 0) (hp : Price life y) :
    (v.carry (v.x + y)).Admit d C e p := by
  have hm : Bank.MatchGrid v.grid C e p y := ⟨hv.tier, hv.valid, ha, hy⟩
  refine ⟨{ hv.toPort with toMatchGrid := hv.toMatchGrid.add hm
                           x_price := hv.x_price.add (hp.mono (by zprice [])) }, hv.bare, ?_⟩
  intro q hq k a b m he l h
  have hb : v.Berth C e p k m l := ⟨⟨he, h⟩, a, b⟩
  have hy' := hm.extend he
  have t : (v.carry (v.x + y)).target = v.target + amp • v.grid.send y := by
    have f : v.grid.send (v.x + y) = v.mom + v.grid.send y :=
      hb.load.send_add (hv.cargo hb.toSpan) hy'
    change amp • v.grid.send (v.x + y) = _
    rw [f, smul_add]; rfl
  rw [t]
  exact PortalTheory.stable (hv.enable hb hq)
    ((hb.load.tender_smul (hb.load.send hy') amp).withPrice
      ((exact_amp.price.smul (hb.load.send_price hy' hp)).mono (by zprice [b])))

/-! ## The drive and its station report -/

section
variable {P : Plan} {Λ Γ : WallTen} {a : ℝ}

theorem cargo_report (h : Load.Berth P k) (hΛ : P.Tender k Λ) :
    P.Cargo (P.g.report Λ) :=
  (h.extract hΛ).smul reportFactor

theorem report_price (h : Load.Berth P k) (hΛ : P.Tender k Λ) (hp : Price a Λ) :
    Price (-(3*lumen/2) + (a - Load.loss k)) (P.g.report Λ) :=
  exact_reportFactor.price.smul (h.extract_price hΛ hp)

theorem report_sub (h : Load.Berth P k) (hΛ : P.Tender k Λ) (hΓ : P.Tender k Γ) :
    P.g.report (Λ - Γ) = P.g.report Λ - P.g.report Γ := by
  rw [Grid.report, h.extract_sub hΛ hΓ, smul_sub]; rfl

theorem report_smul (h : Load.Berth P k) (hΛ : P.Tender k Λ) (b : K) :
    P.g.report (b • Λ) = b • P.g.report Λ := by
  rw [Grid.report, h.extract_smul hΛ b, smul_comm]; rfl

end

theorem drive_some {q} (hq : d.pilot = some q) :
    v.driveAt d l = drive v.actual (grow q l v.actual v.target d.marks d.effective) := by
  simp [driveAt, Helm.metric, hq]

namespace Admit

theorem tender_drive (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) :
    (v.grid.plan C m p l).Tender k (v.driveAt d l) := by
  cases hq : d.pilot with
  | none => rw [hv.bare hq]; exact (TidyTheory.fill (hv.door_aux hb).openDoor).drive.tender
  | some q => rw [drive_some hq]; exact (PortalTheory.grown (hv.enable hb hq)).fill.drive.tender

theorem plain_aux (hv : v.Admit d C e p) {q} (hq : d.pilot = some q) (hz : d.χ = 0) :
    v.G d = v.G (.plain q) := by
  have h := (PortalTheory.grown (hv.enable hv.skim hq)).off (by simp [Helm.effective, hz])
  change grow q v.grid.skim _ _ _ _ = _ at h
  rw [G, drive_some hq, h, G, drive_some (show (Helm.plain q).pilot = some q from rfl)]
  simp [Helm.effective, Helm.plain, Grid.plan]

/-- Screen-induced drive difference. -/
private noncomputable def offset (v : Boat) (d : Helm) :=
  v.driveAt d v.grid.skim - v.driveAt .natural v.grid.skim

private noncomputable def stress (v : Boat) : WallTen :=
  ftn • wallJ v.grid.skim v.actual v.target

private theorem offset_tender (hv : v.Admit d C e p) :
    (v.grid.plan C true p v.grid.skim).Tender (c 114) (offset v d) :=
  hv.skim.load.tender_sub (hv.tender_drive hv.skim) (hv.natural.tender_drive hv.skim)

private theorem read (hv : v.Admit d C e p) :
    v.G d - v.G .natural =
      (v.grid.plan C true p v.grid.skim).g.report (offset v d) :=
  (report_sub hv.skim.load (hv.tender_drive hv.skim) (hv.natural.tender_drive hv.skim)).symm

private theorem stress_test (hv : v.Admit d C e p) {q} (hq : d.pilot = some q) :
    ExactPrice 0 q.mass ∧ Price life (stress v) ∧
    Price (2 * life - 3 * lumen) (offset v d - q.mass • stress v) := by
  have he := hv.enable hv.skim hq
  have ha := (PortalTheory.grown he).approx
  refine ⟨by zprice [he.worthy.mass], ?_, ?_⟩
  · have hw : Price (lumen/2 - c 122 * c 114) (wallJ v.grid.skim v.actual v.target) :=
      ha.wallJ_price
    exact ((Price.mon life).smul hw).mono (by zprice [])
  · rw [offset, drive_some hq, stress, smul_comm, smul_smul]
    exact ha.accuracy

theorem sub_reg_aux (hv : v.Admit d C e p) :
    Price (life - c 124 * lumen) (v.G d - v.G .natural) := by
  cases hq : d.pilot with
  | none => simp [hv.bare hq]
  | some q =>
    obtain ⟨hm, hs, hd⟩ := hv.stress_test hq
    have hp : Price life (offset v d) := by
      rw [← sub_add_cancel (offset v d) (q.mass • stress v)]
      exact (hd.mono (by zprice [])).add ((hm.price.smul hs).mono (by simp))
    rw [hv.read]
    exact (report_price hv.skim.load hv.offset_tender hp).mono (by zprice [])

theorem sub_pair_aux {q q'} (hv : v.Admit (.plain q) C e p)
    (hv' : v.Admit (.plain q') C e p) :
    Price (2 * life - c 124 * lumen)
      ((v.G (.plain q) - v.G .natural) -
        (q.mass / q'.mass) • (v.G (.plain q') - v.G .natural)) := by
  obtain ⟨hm, _, hd⟩ := hv.stress_test rfl
  obtain ⟨hm', _, hd'⟩ := hv'.stress_test rfl
  have hb : Price 0 (q.mass / q'.mass) := by zprice [hm, hm']
  have hp := hd.sub ((hb.smul hd').mono (by simp))
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hm'.ne_zero, sub_sub_sub_cancel_right] at hp
  have h := hv.skim.load
  have ht := h.tender_smul hv'.offset_tender (q.mass / q'.mass)
  rw [hv.read, hv'.read, ← report_smul h hv'.offset_tender,
    ← report_sub h hv.offset_tender ht]
  exact (report_price h (h.tender_sub hv.offset_tender ht) hp).mono (by zprice [])

end Admit

/-! ## Response in motion -/

section
variable {X R : Type} [Reps X R]

structure Trip (F : Family X) (V : X → Boat) (q : Option Pilot) (M : Option Marks)
    (χ : X → Signal) : Prop extends Stage F V where
  admits (x) : x ∈ F.dom →
    (V x).Admit ⟨q, M, χ x⟩ (F.plan x).c (F.plan x).ext (F.plan x).p
  rest {μ f} : M ≠ none → F.paths μ f → f = fun _ => id
  tone : UseTone F χ

namespace Trip

variable {F : Family X} {V : X → Boat} {q : Option Pilot} {M : Option Marks} {χ : X → Signal}

theorem growth {p : Pilot} (h : Trip F V (some p) M χ) :
    Growth p F (fun x => (V x).actual) (fun x => (V x).target) M
      (fun x => controlFactor • χ x) :=
  PortalTheory.growth {
    valid := h.valid
    enabled x hx := h.plan_eq x ▸ (h.admits x hx).enable (h.berth hx) rfl
    speed := h.actual_aux.mono (by zprice [])
    face := h.use_aux.face.mono (by zprice [])
    rest := h.rest
    tone :=
      ⟨(LiftsOn.const controlFactor).smul h.tone.lifts,
       fun hp t => (Arc.const controlFactor).smul (h.tone.arc hp t)⟩ }

theorem signal (h : Trip F V q M χ) :
    ∃ a, F.Signal a (fun x => (V x).driveAt ⟨q, M, χ x⟩ (F.strip x)) := by
  cases q
  · exact ⟨_, TidyTheory.family_drive h.use_aux⟩
  · exact ⟨_, h.growth.drive⟩

theorem sails (h : Trip F V q M χ) :
    ∃ a, F.Sails a
      (fun x => (V x).grid.extract ((V x).driveAt ⟨q, M, χ x⟩ (F.strip x))) := by
  obtain ⟨_, s⟩ := h.signal
  have := h.route.extract s
  simp only [h.grid] at this
  exact ⟨_, this⟩

theorem arc (h : Trip F V q M χ) {μ f} (hp : F.paths μ f) :
    Arc (fun t =>
      (V (μ t)).grid.report ((V (μ t)).driveAt ⟨q, M, χ (μ t)⟩ (F.strip (μ t)))) :=
  let ⟨_, s⟩ := h.sails
  (Arc.const reportFactor).gsmul (s.arc hp)

theorem lifts (h : Trip F V q M χ) :
    Bank.Joint (fun x => (V x).grid.report ((V x).driveAt ⟨q, M, χ x⟩ (F.strip x))) F.dom :=
  let ⟨_, s⟩ := h.sails
  (LiftsOn.const reportFactor).smul s.joint

end Trip

theorem Joint.G_aux {V : X → Boat} {U} (h : Joint V U) {q M} {χ : X → Signal}
    (hχ : LiftsOn (Function.uncurry χ) (U ×ˢ Set.univ))
    (ha : ∀ t ∈ U, ∃ C e p, (V t).Admit ⟨q, M, χ t⟩ C e p) :
    Bank.Joint (fun t => (V t).G ⟨q, M, χ t⟩) U := by
  choose! C e p ha using ha
  have hw t ht := (ha t ht).extend (Bool.le_true _)
  exact (Trip.mk (h.stage_skim fun t ht => (hw t ht).toPort) hw
    (fun _ hp => hp.elim) ⟨hχ, fun hp => hp.elim⟩).lifts

end

theorem Stage.trip_curve {P : K → Plan} {f : K → K → K} {V : K → Boat}
    (h : Stage (Family.curve k P f) (V ∘ Stick.val)) {q M} {χ : K → Signal}
    (hχ : Arc χ)
    (ha : ∀ t ∈ delta, (V t).Admit ⟨q, M, χ t⟩ (P t).c (P t).ext (P t).p)
    (hf : M ≠ none → f = fun _ => id) :
    Trip (Family.curve k P f) (V ∘ Stick.val) q M (χ ∘ Stick.val) where
  toStage := h
  admits _ := ha _
  rest := by rintro _ _ hm ⟨rfl, rfl⟩; exact hf hm
  tone := {
    lifts := Stick.liftsOn_delta (fun _ ht => ht.1)
      (fun _ ht => (ha _ ht).lifts.restrict _)
    arc := by rintro _ _ ⟨rfl, rfl⟩ x; exact hχ.apply x }

/-! ## Transport -/

section

variable {w : Boat} {C' : Tray} {p' : ℝ}

theorem Port.phase_aux (hv : v.Port C e p) (φ : Phase) :
    Related v (v.phase φ) (fun θ η => η + φ = θ) where
  layout i _ := ⟨i, .rfl, rfl, rfl⟩
  relation := by
    refine ⟨rfl, rfl, ⟨_, 0, rfl⟩, ?_, ?_⟩
    · rintro _ η rfl; exact add_right_comm _ _ _
    · rintro _ η rfl t; exact add_right_comm _ _ _
  target := by
    rintro _ η rfl
    exact congrArg (amp • ·)
      (hv.skim.load.send_phase (hv.cargo hv.skim.toSpan) φ η).symm

theorem Port.reindex_aux (hv : v.Port C e p) (hw : w.Port C' e p')
    {f} (h : Reindex f v w) :
    Related v w (fun θ η => ∀ i, η i = θ (f i)) where
  layout i _ := ⟨f i, by rw [← f.injective.eq_iff, h.zero], h.u i, h.q i⟩
  relation := {
    d0 := by simp [actual, Speed.actual, h.d0]
    omega := by simp [actual, Speed.actual, h.Ω]
    nonempty := ⟨0, 0, fun _ => rfl⟩
    deck := fun he i => congrArg (· + _) (he i)
    flow := fun he t i => by simp [he, actual, Speed.actual, h.ν] }
  target := by
    intro θ η he
    obtain rfl : η = Phase.reindex f h.lifts θ := by ext i a; rw [Phase.reindex_apply, he i]
    exact congrArg (amp • ·) (hv.skim.load.send_reindex f h.lifts hw.skim.valid h.u h.q
      (hv.cargo hv.skim.toSpan) (hw.cargo hw.skim.toSpan) h.x θ).symm

theorem Port.flux_aux (hv : v.Port C e p) (hw : w.Port C' e p')
    (h : Flux v w) :
    Related v w (fun θ η => ∀ i, w.grid.u i ≠ 0 → η i = θ i) where
  layout i hi := ⟨i, .rfl, h.u i hi, h.q i hi⟩
  relation := {
    d0 := by simp [actual, Speed.actual, h.d0]
    omega := by simp [actual, Speed.actual, h.Ω]
    nonempty := ⟨0, 0, fun _ _ => rfl⟩
    deck := fun he i hi => congrArg (· + _) (he i hi)
    flow := fun he t i hi => by simp [he i hi, actual, Speed.actual, h.ν i hi] }
  target := by
    intro θ η he
    unfold target mom
    rw [h.x]
    exact congrArg (amp • ·) (hv.skim.load.send_ghost hw.skim.valid
      (fun i hi => ⟨h.u i hi, h.q i hi⟩)
      (hv.cargo hv.skim.toSpan) (h.x ▸ hw.cargo hw.skim.toSpan) he).symm

theorem Related.drives {r} (h : Related v w r) (hv : v.Admit d C e p) (hw : w.Admit d C' e p') :
    AgreeW r (v.driveAt d v.grid.skim) (w.driveAt d v.grid.skim) := by
  have a := hv.skim
  have b := hw.skim_of h.layout hv.reg
  cases hq : d.pilot with
  | none =>
    rw [hv.bare hq]
    exact (TidyTheory.orbit (hv.door_aux a).openDoor (hw.door_aux b).openDoor
      rfl h.relation h.target).2
  | some q =>
    rw [drive_some hq, drive_some hq]
    exact (PortalTheory.orbit (hv.enable a hq) (hw.enable b hq) rfl h.relation h.target).2.1

end

/-! ## Strip independence -/

theorem Span.across (h : v.Span C e p k m l) {m' l'}
    (h' : v.Span C e p k m' l') {H : Plan → Prop}
    (f : ∀ {a s}, v.Span C e p k a s → H (v.grid.plan C a p s)) :
    Across k (v.grid.plan C m p l) (v.grid.plan C m' p l') H where
  left := h.valid
  right := h'.valid
  retune := ⟨rfl, rfl, rfl, rfl⟩
  all R hR hr _ he := by
    have eq : v.grid.plan C R.ext p R.s = R := by
      have hg : R.g = v.grid := hr.grid
      have hc : R.c = C := hr.tray
      have hp : R.p = p := hr.tier
      have ht : R.heat = none := hr.heat
      unfold Grid.plan
      rw [← hg, ← hc, ← hp, ← ht]
    have he' : e ≤ R.ext := by
      rcases he with he|he
      · rw [he]; exact h.ext
      · rw [he]; exact h'.ext
    exact eq ▸ f ⟨he', eq.symm ▸ hR⟩

variable [ReplayTheory]

namespace Admit

theorem drive_aux (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) :
    v.driveAt d l = v.driveAt d v.grid.skim := by
  have hs := hv.skim.toSpan.mono hb.min
  cases hq : d.pilot with
  | none =>
    rw [hv.bare hq]
    have := ReplayTheory.tidy_across
      (hb.across hs fun h => (hv.door_aux ⟨h, hb.min, hb.max⟩).openDoor)
    exact this
  | some q =>
    rw [drive_some hq, drive_some hq]
    have := ReplayTheory.grow_across
      (hb.across hs fun h => hv.enable ⟨h, hb.min, hb.max⟩ hq)
    exact this

theorem report_aux (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) :
    v.grid.report (v.driveAt d l) = v.G d := by
  rw [hv.drive_aux hb]
  rfl

theorem drive_zero_aux (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) (h : v.G d = 0) :
    v.driveAt d l = 0 := by
  rw [← hv.report_aux hb, Grid.report, smul_eq_zero] at h
  apply hb.load.extract_inj (hv.tender_drive hb) hb.load.tender_zero
  rw [hb.load.extract_zero]
  exact h.resolve_left exact_reportFactor.ne_zero

theorem match_aux (hv : v.Admit d C e p) : Bank.MatchGrid v.grid C e p (v.G d) := by
  cases e
  · rw [← hv.report_aux hv.base]
    exact cargo_report hv.base.load (hv.tender_drive hv.base)
  · exact cargo_report hv.skim.load (hv.tender_drive hv.skim)

variable {w : Boat} {C' : Tray} {p' : ℝ}

theorem phase_aux (hv : v.Admit d C e p) {φ}
    (hw : (v.phase φ).Admit d C' e p') :
    (v.phase φ).G d = Bank.phase φ (v.G d) := by
  have hr := hv.toPort.phase_aux φ
  have b := hw.skim_of hr.layout hv.reg
  have hd : (v.phase φ).driveAt d v.grid.skim = fun η => v.driveAt d v.grid.skim (η + φ) :=
    funext fun _ => (hr.drives hv hw rfl).symm
  have t := hw.tender_drive b
  rw [hd] at t
  rw [← hw.report_aux b, hd]
  have he : (v.phase φ).grid.extract _ = Bank.phase φ (v.grid.extract _) :=
    hv.skim.load.extract_phase b.valid rfl φ (hv.tender_drive hv.skim) t
  rw [Grid.report, he, G, Grid.report]
  funext i j
  simp only [Pi.smul_apply, Bank.phase]
  exact smul_comm _ _ _

theorem reindex_aux (hv : v.Admit d C e p) (hw : w.Admit d C' e p')
    {f} (h : Reindex f v w) (i) :
    w.G d i = v.G d (f i) := by
  have hr := hv.toPort.reindex_aux hw.toPort h
  have b := hw.skim_of hr.layout hv.reg
  rw [← hw.report_aux b]
  exact congrArg (reportFactor • ·) (hv.skim.load.extract_reindex f h.lifts b.valid h.u h.q
    (hv.tender_drive hv.skim) (hw.tender_drive b)
    (fun θ => (hr.drives hv hw (Phase.reindex_apply f h.lifts θ)).symm) i)

theorem flux_aux (hv : v.Admit d C e p) (hw : w.Admit d C' e p')
    (h : Flux v w) :
    w.G d = v.G d := by
  have hr := hv.toPort.flux_aux hw.toPort h
  have b := hw.skim_of hr.layout hv.reg
  have hd : w.driveAt d v.grid.skim = v.driveAt d v.grid.skim :=
    funext fun _ => (hr.drives hv hw (fun _ _ => rfl)).symm
  have t := hw.tender_drive b
  rw [hd] at t
  rw [← hw.report_aux b, hd]
  exact congrArg (reportFactor • ·)
    (hv.skim.load.extract_ghost b.valid (fun i hi => ⟨h.u i hi, h.q i hi⟩)
      (hv.tender_drive hv.skim) t)

end Admit

theorem Trip.arc_G {X R : Type} [Reps X R] {V : X → Boat} {F : Family X} {q M χ}
    (h : Trip F V q M χ) {μ f} (hp : F.paths μ f) :
    Arc (fun t => (V (μ t)).G ⟨q, M, χ (μ t)⟩) :=
  (h.arc hp).congr fun _ ht =>
    have hx := h.valid.mapsTo hp ht
    (h.admits _ hx).report_aux (h.berth hx)

theorem Move.G_aux {V : K → Boat} (h : Move V) {q M} {χ : K → Signal}
    (hχ : Arc χ)
    (ha : ∀ t ∈ delta, (V t).Admit ⟨q, M, χ t⟩ C e p)
    (hq : M ≠ none → Slow V) :
    Arc (fun t => (V t).G ⟨q, M, χ t⟩) := by
  have he t ht := (ha t ht).extend (Bool.le_true _)
  have hp t ht := (he t ht).toPort
  by_cases hm : M = none
  · obtain ⟨f, hf⟩ := Box.MotionTheory.exists_follow (fun t ht => (hp t ht).reg) h.grid
    have hs := h.stage_skim hp hf
    exact (hs.trip_curve hχ he (fun hh => (hh hm).elim)).arc_G Family.curve_path
  · have hs := h.stage_skim_id hp (hq hm)
    exact (hs.trip_curve hχ he (fun _ => rfl)).arc_G Family.curve_path

/-!
# The assembled Ward and Green identities

Transfer across the wall via Load adjunction. Always work with
the same cold plan for both sides of the pairing.
-/

open Bank (pair_bilinear)

/-! ## Ward -/

namespace Admit

theorem ward (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) :
    Ward v.actual v.target (v.driveAt d l) := by
  cases hq : d.pilot with
  | none =>
    rw [hv.bare hq]
    have := ReplayTheory.tidy_ward (hv.door_aux hb).openDoor
    exact this
  | some q =>
    rw [drive_some hq]
    have := ReplayTheory.grow_ward (hv.enable hb hq)
    exact this

end Admit

theorem Admit.ward_aux (hv : v.Admit d C e p) :
    (∀ φ, Bank.pair (v.G d) (Bank.rPhase φ v.x) = 0) ∧
    Bank.pair (v.G d) (Bank.rTime v.grid v.x) = 0 ∧
    (∀ a, cross3 a v.speed.Ω = 0 → Bank.pair (v.G d) (Bank.rTurn a v.x) = 0) := by
  rw [← hv.report_aux hv.skim]
  exact hv.report_ward hv.skim (hv.tender_drive hv.skim) (hv.ward hv.skim)

/-! ## Arcs at fixed speed, plan and screen -/

theorem move_carry (v : Boat) {x : K → Bank} (hx : Arc x) :
    Move (fun t => v.carry (x t)) :=
  ⟨.const _, .const _, hx⟩

theorem slow_carry (v : Boat) (x : K → Bank) :
    Slow (fun t => v.carry (x t)) :=
  fun _ _ => by simp [carry]

theorem Berth.carry (hb : v.Berth C e p k m l) (x : Bank) :
    (v.carry x).Berth C e p k m l :=
  ⟨⟨hb.ext, hb.valid⟩, hb.min, hb.max⟩

theorem Berth.fill (hb : v.Berth C e p k m l) :
    v.Berth C m p k m l :=
  ⟨⟨le_rfl, hb.valid⟩, hb.min, hb.max⟩

structure Trail (v : Boat) (C : Tray) (e : Bool) (p k : ℝ) (l : Strip)
    (x : K → Bank) (q : Option Pilot) (M : Option Marks) (χ : K → Signal) : Prop where
  berth : v.Berth C e p k e l
  arc : Arc x
  tone : Arc χ
  admit (t) : t ∈ delta → (v.carry (x t)).Admit ⟨q, M, χ t⟩ C e p

namespace Trail

variable {x : K → Bank} {q : Option Pilot} {M : Option Marks} {χ : K → Signal}
variable (h : Trail v C e p k l x q M χ)
include h

theorem cargo (t) (ht : t ∈ delta) : (v.grid.plan C e p l).Cargo (x t) :=
  (h.admit t ht).toMatchGrid

theorem solid : Solid (v.grid.plan C e p l).Cargo :=
  Bank.solid_matchGrid e h.berth.valid.tier h.berth.valid.grid

theorem tangent : (v.grid.plan C e p l).Cargo (difZ x 0 1) :=
  h.solid.dif h.arc h.cargo zero_mem_delta

theorem trip :
    Trip (Family.curve k (fun _ => v.grid.plan C e p l) (fun _ => id))
      (fun t => v.carry (x t.val)) q M (fun t => χ t.val) := by
  have hs := (move_carry v h.arc).stage (fun t ht => (h.admit t ht).toPort)
    (fun t _ => h.berth.carry (x t)) (.inr ⟨rfl, slow_carry v x⟩) h.berth.valid.strip.slide
  exact hs.trip_curve h.tone h.admit (fun _ => rfl)

theorem drive_tender (t) (ht : t ∈ delta) :
    (v.grid.plan C e p l).Tender k ((v.carry (x t)).driveAt ⟨q, M, χ t⟩ l) :=
  (h.admit t ht).tender_drive (h.berth.carry _)

theorem drive_arc :
    Arc (fun t => (v.carry (x t)).driveAt ⟨q, M, χ t⟩ l) := by
  obtain ⟨_, hs⟩ := h.trip.signal
  intro θ a
  have := hs.face.arc Family.curve_path θ a
  simp only [Box.turnW_id] at this
  exact this

theorem target_arc (θ a) :
    Arc (fun t => (v.carry (x t)).target θ a) := by
  have := h.trip.use_aux.face.arc Family.curve_path θ a
  simp only [Box.turnW_id] at this
  exact this

theorem dTarget :
    dFace (fun t => (v.carry (x t)).target) = (v.grid.plan C e p l).g.send (amp • difZ x 0 1) := by
  have hs := h.berth.load.dif_send (fun t ht => (h.cargo t ht).smul amp)
    ((Arc.const amp).gsmul h.arc)
  rw [((h.solid.hasDifZ h.arc h.cargo zero_mem_delta).const_smul amp).difZ] at hs
  rw [← hs]
  funext θ a
  apply difZ_congr
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
  rw [h.berth.load.send_smul (h.cargo t ht)]
  rfl

theorem dResponse :
    difZ (fun t => (v.carry (x t)).G ⟨q, M, χ t⟩) 0 1 =
      (v.grid.plan C e p l).g.report (dFace (fun t => (v.carry (x t)).driveAt ⟨q, M, χ t⟩ l)) := by
  have hb := h.berth.load
  have ha := hb.arc_extract h.drive_tender h.drive_arc
  have hs := h.solid.hasDifZ ha (fun t ht => hb.extract (h.drive_tender t ht)) zero_mem_delta
  rw [hb.dif_extract h.drive_tender h.drive_arc] at hs
  refine ((hs.const_smul reportFactor).congr ?_).difZ
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht
  exact (h.admit t ht).report_aux (h.berth.carry _)

theorem pairing {y q' M' χ'} (hy : Trail v C e p k l y q' M' χ') :
    controlFactor * Bank.pair (difZ (fun t => (v.carry (x t)).G ⟨q, M, χ t⟩) 0 1) (difZ y 0 1) =
      pairW (dFace (fun t => (v.carry (x t)).driveAt ⟨q, M, χ t⟩ l))
        (dFace (fun t => (v.carry (y t)).target)) := by
  have ht : (v.grid.plan C e p l).Tender k
      (dFace (fun t => (v.carry (x t)).driveAt ⟨q, M, χ t⟩ l)) :=
    h.berth.load.tender_dif h.drive_tender h.drive_arc
  rw [h.dResponse, hy.dTarget, ← h.berth.load.pair ht (hy.tangent.smul amp),
    Grid.report, pair_bilinear.smul_left, pair_bilinear.smul_right, ← mul_assoc,
    mul_comm controlFactor reportFactor, report_mul_control]

theorem door (t) (ht : t ∈ delta) :
    OpenDoor k (lumen / 2 - PredMeter) (v.grid.plan C e p l) v.actual (v.carry (x t)).target :=
  ((h.admit t ht).door_aux (h.berth.carry _)).openDoor

theorem enabled {q'} (hq : q = some q') (t) (ht : t ∈ delta) :
    Enabled q' k (v.grid.plan C e p l) v.actual (v.carry (x t)).target M (controlFactor • χ t) :=
  (h.admit t ht).enable (h.berth.carry _) hq

end Trail

theorem green_aux (v : Boat) {x y : K → Bank} (hx : Arc x) (hy : Arc y) (h : x 0 = y 0)
    (h₁ : ∀ t ∈ delta, (v.carry (x t)).Admit d C e p)
    (h₂ : ∀ t ∈ delta, (v.carry (y t)).Admit d C e p) :
    Bank.pair (difZ (fun t => (v.carry (x t)).G d) 0 1) (difZ y 0 1) =
      Bank.pair (difZ (fun t => (v.carry (y t)).G d) 0 1) (difZ x 0 1) := by
  obtain ⟨q, M, χ⟩ := d
  have b : v.Berth C true p (c 114) true v.grid.skim :=
    (h₁ 0 zero_mem_delta).skim.fill.carry v.x
  have tx := Trail.mk b hx (.const χ) (fun t ht => (h₁ t ht).extend (Bool.le_true _))
  have ty := Trail.mk b hy (.const χ) (fun t ht => (h₂ t ht).extend (Bool.le_true _))
  have h0 : (v.carry (x 0)).target = (v.carry (y 0)).target := by rw [h]
  apply mul_left_cancel₀ exact_controlFactor.ne_zero
  rw [tx.pairing ty, ty.pairing tx]
  cases q with
  | none =>
    have := ReplayTheory.tidy_green tx.door ty.door tx.target_arc ty.target_arc h0
    exact this
  | some q =>
    have := ReplayTheory.grow_green (tx.enabled rfl) (ty.enabled rfl)
      tx.target_arc ty.target_arc h0
    exact this

section

variable {q : Pilot} {μ : Marks} {κ : Signal} {x : K → Bank}

private theorem scaled {P : Plan} (hκ : μ.Sync P κ) (b : K) : μ.Sync P (b • κ) where
  lifts := (LiftsOn.const b).smul hκ.lifts
  periodic t n hn := congrArg (b • ·) (hκ.periodic t n hn)
  wide t := (Hol.const b).smul (hκ.wide t)

theorem Trail.read_arc (tx : Trail v C e p k l x (some q) (some μ) (fun _ => 0))
    (hκ : μ.Sync (v.grid.plan C e p l) κ) (hp : Price PierceCost (controlFactor • κ)) :
    Arc (fun t => reading q l v.actual (v.carry (x t)).target μ 0 κ) := by
  have price : Price (-(2*lumen) + PierceCost) κ := by
    rw [← inv_smul_smul₀ exact_controlFactor.ne_zero κ]
    exact exact_controlFactor.inv.price.smul hp
  have hg := tx.trip.growth
  simp only [smul_zero] at hg
  have hi := hg.readings rfl (κ := fun _ => κ)
    ⟨hκ.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _), fun _ _ => .const _⟩
    (fun _ _ => ⟨hκ, price⟩)
  exact hi.arc Family.curve_path

theorem insertion_aux (hb : v.Berth C e p k m l)
    (hx : Arc x) (h : x 0 = v.x)
    (h₁ : ∀ t ∈ delta, (v.carry (x t)).Admit (.play q μ 0) C e p)
    (h₂ : ∀ t ∈ delta, v.Admit (.play q μ (t • κ)) C e p)
    (hκ : μ.Sync (v.grid.plan C m p l) κ) (hp : Price PierceCost (controlFactor • κ)) :
    let r := fun t => reading q l v.actual (v.carry (x t)).target μ 0 κ
    Arc r ∧ Bank.pair (difZ (fun t : K => v.G (.play q μ (t • κ))) 0 1) (difZ x 0 1) =
      difZ r 0 1 := by
  intro r
  have tx : Trail v C m p k l x (some q) (some μ) (fun _ => 0) :=
    ⟨hb.fill, hx, .const _, fun t ht => (h₁ t ht).extend hb.ext⟩
  have ty : Trail v C m p k l (fun _ => v.x) (some q) (some μ) (fun t => t • κ) :=
    ⟨hb.fill, .const _, (fun _ => Arc.id.smul (.const _)), fun t ht => (h₂ t ht).extend hb.ext⟩
  have ar : Arc r := tx.read_arc hκ hp
  refine ⟨ar, mul_left_cancel₀ exact_controlFactor.ne_zero ((ty.pairing tx).trans ?_)⟩
  have he := tx.enabled rfl
  simp only [smul_zero] at he
  have ins := ReplayTheory.insertion he tx.target_arc (scaled hκ controlFactor) hp
  simp only [h, smul_comm _ controlFactor, (PortalTheory.reading_linear ..).map_smul] at ins
  refine ins.trans ?_
  exact ((ar.hasDifZ zero_mem_delta 1).const_smul controlFactor).difZ

end

/-! ## Infinitesimal rotational covariance

We do not presume an equivariant filling. Obtain the derivative
from Ward by Green symmetry and by testing arbitrary active cargo.
For each test a tiny straight perturbation suffices: below stability
radius we stay in the domain. -/

namespace Az

variable [Degree.PairTheory]

theorem arc_carry {x : K → Bank} (hx : Arc x)
    (ha : ∀ t ∈ delta, (v.carry (x t)).Admit d C e p) :
    Arc (fun t => (v.carry (x t)).G d) :=
  (move_carry v hx).G_aux (.const d.χ) ha (fun _ => slow_carry _ _)

theorem affine (x y : Bank) : difZ (fun t : K => x + t • y) 0 1 = y := by
  refine HasDifZ.difZ (fun _ => ⟨0, fun t _ ht => ?_⟩)
  simp [ht]

variable {a : Fin 3 → K} {x : K → Bank} {u : K}

-- The linearized Ward test on an affine variation.

theorem reciprocal (hv : v.Admit d C e p) (ha : cross3 a v.speed.Ω = 0)
    {y : Bank} (hy : y.Plain)
    (hw : ∀ t ∈ delta, (v.carry (v.x + t • y)).Admit d C e p) :
    Bank.pair (difZ (fun t : K => (v.carry (v.x + t • y)).G d) 0 1)
        (Bank.rTurn a v.x) =
      Bank.pair (Bank.rTurn a (v.G d)) y := by
  let f := fun t : K => (v.carry (v.x + t • y)).G d
  have f0 : f 0 = v.G d := by dsimp [f]; rw [zero_smul, add_zero]; rfl
  have hf : Arc f := arc_carry ((Arc.const _).gadd (Arc.id.gsmul (.const _))) hw
  let g := fun t : K => Bank.rTurn a v.x + t • Bank.rTurn a y
  have hg : Arc g := (Arc.const _).gadd (Arc.id.gsmul (.const _))
  have ge (t : K) : g t = Bank.rTurn a (v.x + t • y) := by
    have L := Bank.linear_rTurn a
    rw [L.add hv.toMatchGrid.plain (hy.smul t), L.smul hy]
  have hd := Bank.hasDifZ_pair (x := f)
    (fun t ht => (hw t ht).match_aux.plain)
    (show ∀ t ∈ delta, (g t).Plain from fun t ht => ge t ▸ (hw t ht).toMatchGrid.plain.retain.spin _)
    hf hg zero_mem_delta
  have eq := (hd.congr (g := fun _ => 0)
    ((mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)).mono fun t ht => by
      change Bank.pair (f t) (g t) = 0
      rw [ge t]; exact (hw t ht).ward_aux.2.2 _ ha)).difZ
  rw [difZ_const, f0, show g 0 = Bank.rTurn a v.x by simp [g],
    show difZ g 0 1 = Bank.rTurn a y from affine _ _] at eq
  rw [Bank.pair_rTurn_left hv.match_aux.plain hy]
  exact eq_neg_of_add_eq_zero_left eq.symm

theorem test (hv : v.Admit d C e p) (ha : cross3 a v.speed.Ω = 0)
    (hx : Arc x) (h0 : x 0 = v.x) (hxv : ∀ t ∈ delta, (v.carry (x t)).Admit d C e p)
    (hx' : difZ x 0 1 = u • Bank.rTurn a v.x)
    {y} (hy : Bank.MatchGrid v.grid C e p y) :
    Bank.pair (difZ (fun t => (v.carry (x t)).G d) 0 1) y =
      Bank.pair (u • Bank.rTurn a (v.G d)) y := by
  obtain ⟨r, h⟩ := PriceFinite.exists_price (Bank.pair y y)
  let b := mon (life - (r/2-20))
  have hby : Price life (b • y) := by
    simpa [b] using (Price.mon (life - (r/2-20))).smul (hy.plain.price_of_pair h)
  have hw (t) (ht : t ∈ delta) : (v.carry (v.x + t • b • y)).Admit d C e p := by
    have z := (hy.smul b).smul t
    exact hv.stable_aux z.tight z.absent (((mem_delta.mp ht).price.smul hby).mono (by simp))
  have hy' : Arc (fun t : K => v.x + t • b • y) :=
    (Arc.const _).gadd (Arc.id.gsmul (.const _))
  have g := green_aux v hx hy' (by simp [h0]) hxv hw
  apply mul_left_cancel₀ (show b ≠ 0 from (mon_pos _).ne')
  rw [← pair_bilinear.smul_right, ← pair_bilinear.smul_right _ b, pair_bilinear.smul_left]
  rw [affine, hx', pair_bilinear.smul_right _ u, reciprocal hv ha (hy.plain.smul b) hw] at g
  exact g

theorem infinitesimal (hv : v.Admit d C e p) (ha : cross3 a v.speed.Ω = 0)
    (hx : Arc x) (h0 : x 0 = v.x) (hxv : ∀ t ∈ delta, (v.carry (x t)).Admit d C e p)
    (hx' : difZ x 0 1 = u • Bank.rTurn a v.x) :
    difZ (fun t => (v.carry (x t)).G d) 0 1 = u • Bank.rTurn a (v.G d) := by
  have hd := (Bank.solid_matchGrid e hv.tier hv.valid).dif (arc_carry hx hxv)
    (fun t ht => (hxv t ht).match_aux) zero_mem_delta
  have y := hd.sub ((hv.match_aux.retain.spin a).smul u)
  apply sub_eq_zero.mp
  apply y.plain.pair_zero.mp
  rw [pair_bilinear.sub_left, test hv ha hx h0 hxv hx' y, sub_self]

/-! ## Integrating along the axis group -/

variable [ElemTheory]

theorem zero (y : Bank) : y.rotate 0 = y := by
  rw [Bank.rotate, KS3.az_zero, Bank.act_id]

theorem add (y : Bank) (a b : K) : y.rotate (a + b) = (y.rotate a).rotate b := by
  rw [Bank.rotate, Bank.rotate, Bank.rotate, Bank.act_act, add_zero, add_comm a b, KS3.az_add]

noncomputable def step : K := mon (2 * life)

private theorem small (t) (ht : t ∈ delta) : Price (2 * life) (t * step) := by
  unfold step
  zprice [mem_delta.mp ht]

theorem arc {y : Bank} (hy : y.Plain) : Arc (fun t => y.rotate (t * step)) := by
  have hp (t) (ht : t ∈ delta) := (small t ht).mono (show 200 ≤ _ by zprice [])
  refine (Bank.arc_actions (.const y) (fun _ _ => hy)).motion
    (KS3.arc_az (Arc.id.mul (.const _)) (fun t ht => by zprice [hp t ht, hp 0 zero_mem_delta]))
    (.const 0) ?_ ?_
  · intro t ht
    rw [zero_mul, KS3.az_zero]
    exact (KS3.price_az (hp t ht)).high (by norm_num)
  · simp

theorem derivative {y : Bank} (hy : y.Plain) :
    difZ (fun t => y.rotate (t * step)) 0 1 = step • Bank.rTurn (Pi.single 2 1) y := by
  have h := hy.rotation.hasDifZ_az 0
  have z : Bank.rPhase 0 y = 0 := by
    funext i w
    rw [Bank.rPhase, Sheaf.rPhase_eval]
    simp
  simp only [z, smul_zero, add_zero, show arr3 (0:K) 0 1 = Pi.single 2 1 by
    funext i; fin_cases i <;> rfl] at h
  have hd := h.dir_smul step
  rw [smul_eq_mul, mul_one, ← hasDifZ_line_iff] at hd
  simpa only [zero_add, Bank.rotate, smul_eq_mul] using hd.difZ

theorem admit_near (hv : v.Admit d C e p) (t) (ht : t ∈ delta) :
    (v.rotate (t * step)).Admit d C e p := by
  have hs := small t ht
  have hz := KS3.price_az (hs.mono (show 200 ≤ _ by zprice []))
  have hm := hv.toMatchGrid
  have hy : Bank.MatchGrid v.grid C e p (v.x.rotate (t * step) - v.x) :=
    (hm.retain.near (hz.mono (by norm_num)) 0).sub hm
  have hp := (hm.plain.actions hv.x_price).az (by zprice []) hs
  have := hv.stable_aux hy.tight hy.absent (hp.mono (by zprice []))
  rw [add_sub_cancel] at this
  exact this

/-- Local manifest of rotational motion. -/
structure Orbits (x : K → Bank) : Prop where
  plain (t) : (x t).Plain
  lifts : Bank.Joint x Set.univ
  arc (t) : Arc (fun s => x (t + s * step))
  derivative (t) :
    difZ (fun s => x (t + s * step)) 0 1 = step • Bank.rTurn (Pi.single 2 1) (x t)

theorem Orbits.pair [IntegrationTheory] {x y : K → Bank}
    (hx : Orbits x) (hy : Orbits y) (a) :
    Bank.pair (x a) (y a) = Bank.pair (x 0) (y 0) := by
  let f := fun s => Bank.pair (x s) (y s)
  have hf : Lifts f :=
    Bank.liftsOn_pair (fun t _ => hx.plain t) (fun t _ => hy.plain t) hx.lifts hy.lifts
  apply eq_of_hasDifZ_zero (hf.restrict _)
  intro t _
  have hd : HasDifZ f t step 0 := by
    apply hasDifZ_line_iff.mp
    have h := Bank.hasDifZ_pair (fun _ _ => hx.plain _) (fun _ _ => hy.plain _)
      (hx.arc t) (hy.arc t) zero_mem_delta
    rw [hx.derivative t, hy.derivative t, zero_mul, add_zero,
      pair_bilinear.smul_left, pair_bilinear.smul_right,
      Bank.pair_rTurn_left (hx.plain t) (hy.plain t), mul_neg, neg_add_cancel] at h
    exact h
  have h := hd.dir_smul step⁻¹
  rw [smul_zero, smul_eq_mul, inv_mul_cancel₀ (show step ≠ 0 from (mon_pos _).ne')] at h
  exact h

theorem Orbits.unique [IntegrationTheory] {x y : K → Bank}
    (hx : Orbits x) (hy : Orbits y) (h : x 0 = y 0) (t) : x t = y t := by
  apply sub_eq_zero.mp
  apply ((hx.plain t).sub (hy.plain t)).pair_zero.mp
  rw [pair_bilinear.sub_left, pair_bilinear.sub_right, pair_bilinear.sub_right,
    hx.pair hx t, hx.pair hy t, hy.pair hx t, hy.pair hy t, h, sub_self]

theorem orbits {x : Bank} (hx : x.Plain) : Orbits (fun t => x.rotate t) where
  plain _ := hx.act _ _
  lifts := Bank.Joint.act
    (hx.lifts.comp (.snd .id) fun _ h => h.2) KS3.lifts_az (.const 0)
  arc t := by simp only [add]; exact arc (hx.act _ _)
  derivative t := by simp only [add]; exact derivative (hx.act _ _)

theorem rotate_add (v : Boat) (a b : K) :
    v.rotate (a + b) = (v.rotate a).rotate b := by
  simp only [Boat.rotate, add]

theorem response (hv : v.Admit d C e p) (ha : v.Axial)
    (hw : ∀ θ, ∃ C' p', (v.rotate θ).Admit d C' e p') :
    Orbits (fun θ => (v.rotate θ).G d) where
  plain t := by
    obtain ⟨_, _, h⟩ := hw t
    exact h.match_aux.plain
  lifts := by
    have hj : Joint (fun θ => v.rotate θ) Set.univ := {
      speed := .const _
      grid := by exact ⟨hv.reg.lifts_q.comp (.snd .id) (fun _ _ => trivial),
        hv.reg.lifts_u.comp (.snd .id) (fun _ _ => trivial)⟩
      x := (orbits hv.toMatchGrid.plain).lifts }
    refine hj.G_aux (hv.lifts.comp (.snd .id) (fun _ _ => trivial)) (fun t _ => ?_)
    obtain ⟨_, _, h⟩ := hw t
    exact ⟨_, _, _, h⟩
  arc t := by
    obtain ⟨_, _, h⟩ := hw t
    simp only [rotate_add]
    exact arc_carry (arc h.toMatchGrid.plain) (admit_near h)
  derivative t := by
    obtain ⟨_, _, h⟩ := hw t
    simp only [rotate_add]
    exact infinitesimal h ha (arc h.toMatchGrid.plain) (by rw [zero_mul, zero])
      (admit_near h) (derivative h.toMatchGrid.plain)

theorem rotate_G_aux [IntegrationTheory] (hv : v.Admit d C e p) (ha : v.Axial)
    (hw : ∀ θ, ∃ C' p', (v.rotate θ).Admit d C' e p') (θ : K) :
    (v.rotate θ).G d = Bank.rotate θ (v.G d) :=
  (response hv ha hw).unique (orbits hv.match_aux.plain) (by simp only [Boat.rotate, zero]) _

end Az

/-!
# Wave gradient at quartic level

For a compatible strip, solve also at variable small wave amplitude.
This realizes a regular detuned family as used in the obstruction
calculation. The resulting drive starts with a cubic; translating it
back to the packet bank realizes the quartic-level gradient.
-/

variable [SolverOps] [SolverTheory] [Ward.DoseTheory]

theorem Light.open_aux (hv : v.Light w C e p)
    (hw : w ≤ k) (h : v.Span C e p k m l)
    {u} (hu : cap k ≤ u) {a : K} (ha : Price u a) :
    OpenDoor k (u - 10^190 * k) (v.grid.plan C m p l) (dial v.speed a) (a • v.mom) := by
  have ht := h.load.tender_smul (hv.tender h) a
  refine ⟨h.valid, rfl, by zprice [hu, h.valid.lower], ?_, ht.face, ht.signal,
    (ha.smul hv.mom_price).mono (by zprice [hw, h.valid.lower])⟩
  have : Price (2*u) (speedFactor a) := by unfold speedFactor; zprice [ha]
  exact (this.smul hv.speed_price).mono (by zprice [hw, h.valid.lower, hu])

structure Leg (v : Boat) (C : Tray) (p k : ℝ) (m : Bool) (l : Strip) (u : ℝ) : Prop where
  light : v.Light k C m p
  span : v.Span C m p k m l
  big : cap k ≤ u

variable {u : ℝ} {a : K}

theorem Light.leg (hv : v.Light w C e p) (hw : w ≤ k)
    (h : v.Span C e p k m l) (hu : cap k ≤ u) : Leg v C p k m l u :=
  ⟨⟨hv.cargo h, hv.lower.trans hw, hv.reg.mono hw, hv.x_price.mono (neg_le_neg hw),
    hv.speed_price.mono (neg_le_neg hw)⟩, ⟨le_rfl, h.valid⟩, hu⟩

theorem run_of_open {X R : Type} [Reps X R] {F : Family X} {b σ Λ}
    (h : UseOpen F b σ Λ) : F.Run σ :=
  ⟨h.valid, h.speed.mono (by zprice [h.enough, h.valid.lower])⟩

/-- Pathwise regular filling including the background. -/
theorem path_of_open {X R : Type} [Reps X R] {F : Family X} {b σ Λ}
    (h : UseOpen F b σ Λ) {μ} (hμ : F.paths μ (fun _ => id))
    (θ x) (hx : x ∈ kTube) :
    let g := fun t => regular (F.strip (μ t)) (σ (μ t)) (Λ (μ t)) θ x
    Arc g ∧ ∀ t ∈ delta, Price 0 (g t) := by
  intro g
  have hb := (run_of_open h).solver.bg_bulk
  have hd := (TidyTheory.family_metric h).bulk
  let f := fun t => Family.bg σ (μ t) θ x
  constructor
  · have af := hb.arc hμ θ x hx
    have ag := hd.arc hμ θ x hx
    simp only [Box.turnT_id] at af ag
    change Arc (fun t => g t - f t) at ag
    change Arc f at af
    simpa using ag.add af
  intro t ht
  have ht' := h.valid.mapsTo hμ ht
  rw [← sub_add_cancel (g t) (f t)]
  exact ((hd.price _ ht' θ x hx).mono (by zprice [h.enough, h.valid.lower])).add
    (hb.price _ ht' θ x hx)

theorem Port.close_aux (hv : v.Port C false p) {w : Boat} (hw : w.Port C false p)
    {r : ℝ} (hr : c 136 ≤ r) (hn : v.Near w r) : PriceT (r - c 137) (v.reg - w.reg) := by
  obtain ⟨V, rfl, rfl, h, hq, hp⟩ := hv.exists_move hw hr hn
  intro θ x hx
  obtain ⟨ar, p0⟩ := path_of_open (h.stage_base_id hp hq).use_aux Family.curve_path θ x hx
  have ht : mon (r - c 135) ∈ delta := by rw [mem_delta]; zprice [hr]
  exact (ar.price_sub p0 zero_mem_delta ht (q := r - c 135) (by zprice [])).mono (by zprice [])

noncomputable def echo (v : Boat) (l : Strip) (a : K) : WallTen :=
  drive (dial v.speed a) (v.regAt a l)

namespace Leg

variable (h : Leg v C p k m l u)
include h

theorem door (ha : Price u a) :
    OpenDoor k (u - 10^190 * k) (v.grid.plan C m p l) (dial v.speed a) (a • v.mom) :=
  h.light.open_aux le_rfl h.span h.big ha

theorem fill (ha : Price u a) :
    RegularFill k (u - 10^190 * k) (v.grid.plan C m p l) (dial v.speed a) (a • v.mom)
      (v.regAt a l) :=
  TidyTheory.fill (h.door ha)

theorem run (ha : Price u a) :
    (v.grid.plan C m p l).Run k (dial v.speed a) :=
  ⟨h.span.valid, (h.door ha).speed.mono (by zprice [h.big, h.light.lower])⟩

theorem use_path {b} (ha : Arc b) (hp : ∀ t ∈ delta, Price u (b t)) :
    UseOpen (Family.curve k (fun _ => v.grid.plan C m p l) (fun _ => id))
      (u - 10^190 * k)
      (fun t => dial v.speed (b t.val))
      (fun t => b t.val • v.mom) where
  valid := Family.valid_curve.mpr ⟨fun _ _ => h.span.valid, h.span.valid.strip.slide⟩
  cold _ _ := rfl
  enough := (h.door (hp _ zero_mem_delta)).enough
  speed := by
    refine Family.item_curve.mpr ⟨fun t ht => (h.door (hp _ ht)).speed, ?_⟩
    unfold dial
    simp only [div_eq_mul_inv]
    exact arc_speed_smul (((ha.pow 2).mul (.const _)).mul (.const _)) (.const _)
  face := by
    refine Family.face_curve.mpr ⟨fun t ht => (h.door (hp _ ht)).face,
      fun t ht => (h.door (hp _ ht)).cost, ?_⟩
    intro θ x
    simp only [Box.turnW_id]
    exact ha.smul (.const _)
  signal _ ht := (h.door (hp _ ht)).signal

theorem reg_price (ha : Price u a) : PriceT 0 (v.regAt a l) :=
  fun θ x hx => (path_of_open (h.use_path (.const _) fun _ _ => ha) Family.curve_path
    θ x hx).2 0 zero_mem_delta

theorem reg_hol (θ x) (hx : x ∈ kTube) :
    Hol (fun a => v.regAt a l θ x) (disc u 0) :=
  fun _ ha hp => (path_of_open (h.use_path ha fun _ ht => by simpa using (hp ht).price)
    Family.curve_path θ x hx).1

theorem echo_hol (θ x) : Hol (fun a => v.echo l a θ x) (disc u 0) := by
  intro b hb hp
  have h' := h.use_path hb (fun _ ht => by simpa using (hp ht).price)
  have := (TidyTheory.family_drive h').face.arc Family.curve_path θ x
  simp only [Box.turnW_id] at this
  exact this

theorem echo_tender (ha : Price u a) :
    (v.grid.plan C m p l).Tender k (v.echo l a) :=
  (h.fill ha).drive.tender

theorem echo_gain (ha : Price u a) : Price (2*u - 10^191*k) (v.echo l a) := by
  have hf := h.fill ha
  exact fun θ x => ((h.run ha).solver.drive_vac_price (by zprice [h.big, h.light.lower])
    ((h.door ha).speed.mono (by zprice [h.light.lower])) hf.metric hf.vac θ x).mono
    (by zprice [h.light.lower])

theorem echo_price (ha : Price u a) : Price 0 (v.echo l a) :=
  (h.echo_gain ha).mono (by zprice [h.big, h.light.lower])

omit h in
theorem tube {b : K} {x} (hx : x ∈ shell b 1) : x ∈ kTube := by
  change space x ⬝ᵥ space x ≤ 1
  rw [← krad_sq, sq_le_one_iff₀ (krad_nonneg _)]
  exact hx.2

theorem reg_radial (ha : Price u a) :
    Lab.radial (v.regAt a l) (1 - mon u) := by
  intro θ x hx
  apply (h.fill ha).metric.ready.radialCollar θ x (tube hx)
  have hj : Price u (1 - krad (space x)) :=
    (Price.mon u).of_le (sub_nonneg.mpr hx.2) (sub_le_comm.mp hx.1)
  have hZ : Price u (kZ x) := by
    unfold kZ KSph.factor
    rw [← krad_sq]
    rw [div_sub_one (by positivity), show 2 - (1 + krad (space x) ^ 2) =
      (1 - krad (space x)) * (1 + krad (space x)) by ring]
    zprice +sign [hj, h.big, h.light.lower]
  change High _ (_ / l.L _)
  have hf : ∀ t, Price (-k) (l.L t)⁻¹ := h.span.valid.strip.floor
  zprice [hZ, hf (x 0 - K.pi / 2), h.big, h.light.lower]

theorem reg_regular (ha : Price u a) :
    RegularZ u (Function.uncurry (v.regAt a l)) (Set.univ ×ˢ shell 0 1) := by
  have hb := (h.run ha).solver.bg_bulk.regularZ
  have hd := (h.fill ha).metric.bulk.regularZ
  rw [← sub_add_cancel (v.regAt a l) (bgT (dial v.speed a))]
  refine (RegularZ.mono ?_ (Set.prod_mono Set.Subset.rfl fun _ => tube)).weaken
    (show 2*k ≤ u by zprice [h.big, h.light.lower])
  exact ⟨hd.lifts.add hb.lifts, fun x hx => (hd.hol x hx).add (hb.hol x hx)⟩

theorem empty :
    SameT (v.regAt 0 l) (bgT 0) ∧ v.echo l 0 = 0 := by
  have h0 := h.door (a := 0) .zero
  simp [dial] at h0
  simpa [echo, regAt, dial, Grid.plan] using TidyTheory.empty h0

omit h in
theorem bg_zero (θ x) : bgT 0 θ x = kBg x := by
  have s0 (y : Collar.V3 K) : Collar.spin 0 y = 0 := by
    funext i; simp [Collar.spin]
  have t0 (y : Collar.V3 K) : Collar.tilt 0 0 y = 1 := by
    simp only [Collar.tilt, s0, neg_zero, add_zero]
    ext i j
    rw [Collar.block, Matrix.one_apply]
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Collar.put, Matrix.one_apply]
    exact Ne.symm (Fin.succ_ne_zero _)
  change Collar.shift 0 0 x = _
  rw [Collar.shift, t0, Matrix.transpose_one, one_mul, mul_one]
  rfl

theorem flip (ha : Price u a) (θ t y) (hy : ktx t y ∈ shell 0 1) :
    v.regAt (-a) l θ (ktx (t + K.pi) y) = v.regAt a l θ (ktx t y) := by
  let r := fun θ φ : Phase => θ + Phase.deck = φ
  have hr : Relation (dial v.speed (-a)) (dial v.speed a) r := by
    simp only [dial, neg_sq]
    refine ⟨rfl, rfl, ⟨0, _, rfl⟩, ?_, ?_⟩
    · rintro _ _ rfl; rfl
    · rintro _ _ rfl t; exact add_right_comm _ _ _
  have hp := h.door ha
  have eq : AgreeW r (-a • v.mom) (a • v.mom) := by
    rintro θ _ rfl
    rw [neg_smul]
    funext ⟨t, z⟩
    have := hp.signal.deck θ t z
    rw [hp.signal.odd] at this
    exact neg_eq_iff_eq_neg.mpr this.symm
  have ht : ktx (t + K.pi) y ∈ kTube := by
    apply tube (b := 0)
    exact hy
  exact ((TidyTheory.orbit (h.door ha.neg) hp rfl hr eq).1 rfl ht).trans
    ((h.fill ha).metric.ready.deck θ t y hy)

theorem coeff (n) (θ x) :
    driveCoef n v.speed (fun a => v.regAt a l) θ x =
    coeffZ (fun a => v.echo l a θ x) n :=
  Cal.coeffM_zoom ⟨u, h.echo_hol θ x⟩ n

theorem coeff_price (n : ℕ) :
    Price (2*u - 10^191*k - n*u) (driveCoef n v.speed (fun a => v.regAt a l)) := by
  intro θ x
  rw [h.coeff]
  exact (h.echo_hol θ x).price_coeffZ_disc
    (fun t ht => h.echo_gain (by simpa using (mem_disc.mp ht).price) θ x) n

theorem one : driveCoef 1 v.speed (fun a => v.regAt a l) = 0 := by
  apply PriceGroup.sep
  intro r
  let a := max u (r + 10^191*k)
  have g : Leg v C p k m l a := { h with big := h.big.trans (le_max_left _ _) }
  exact (g.coeff_price 1).mono (by
    have : r + 10^191*k ≤ a := le_max_right _ _
    zprice [this])

theorem wave : Load.Waving k v.wave :=
  h.span.load.wave (h.light.cargo h.span)

theorem pos : 0 < u := by zprice [h.big, h.light.lower]

theorem free : FreeArc u v.speed v.wave (fun a => v.regAt a l) where
  pos := h.pos
  speed_price := h.light.speed_price.mono (by zprice [h.big, h.light.lower])
  wave_price := (h.span.load.wave_price (h.light.cargo h.span) h.light.x_price).mono
    (by zprice [h.big, h.light.lower])
  wave_pos := h.wave.wave_pos
  wave_band := h.wave.wave_band u (by zprice [h.big, h.light.lower])
  per := h.wave.per
  wave_lifts := h.wave.wave_lifts
  wave_hol := h.wave.wave_hol u h.pos.le
  fit _ ha := (h.fill ha.price).metric.ready.toFitG
  radial _ ha := h.reg_radial ha.price
  res _ ha θ x hx := (h.fill ha.price).vac.res θ x (tube hx)
  mom _ ha := (h.fill ha.price).mom
  price _ ha θ x hx := (h.reg_price ha.price θ x (tube hx)).mono (neg_nonpos.mpr h.pos.le)
  regular _ ha := h.reg_regular ha.price
  hol θ x hx := h.reg_hol θ x (tube hx)
  flip _ ha := h.flip ha.price
  zero θ x hx := (h.empty.1 θ x (tube hx)).trans (bg_zero θ x)
  drive_one := h.one

theorem drive3_price : Price (-(2*u)) (v.drive3 l) :=
  (h.coeff_price 3).mono (by zprice [h.big, h.light.lower])

theorem zero : driveCoef 0 v.speed (fun a => v.regAt a l) = 0 := by
  funext θ x
  rw [h.coeff, coeffZ_zero, h.empty.2]

theorem approx {s : ℝ} (hs : u < s) (ha : Price s a) :
    Price (4 * (s-u)) (v.echo l a - a^3 • v.drive3 l) := by
  intro θ x
  have := (h.echo_hol θ x).price_sub_sum_range
    (fun _ ht => h.echo_price (by simpa using (mem_disc.mp ht).price) θ x) hs ha 4
  simp [Finset.sum_range_succ, ← h.coeff, h.zero, h.one, Ward.DoseTheory.drive_two h.free] at this
  exact this

theorem scaled_approx {s : ℝ} (hs : u < s) (ha : ExactPrice s a) :
    Price (s - 4*u) ((a^3)⁻¹ • v.echo l a - v.drive3 l) := by
  rw [← inv_smul_smul₀ (pow_ne_zero 3 ha.ne_zero) (v.drive3 l), ← smul_sub]
  have hp : Price (-(3*s)) ((a^3)⁻¹) := by zprice [ha]
  exact (hp.smul (h.approx hs ha.price)).mono (by linarith)

theorem drive3_tender : (v.grid.plan C m p l).Tender k (v.drive3 l) := by
  let a := fun n : ℕ => mon (4*u + n)
  refine h.span.load.tender_convs (Λ := fun n => ((a n)^3)⁻¹ • v.echo l (a n)) ?_ ?_
  · intro n
    exact h.span.load.tender_smul
      (h.echo_tender ((Price.mon _).mono (by linarith [h.pos]))) _
  intro s
  obtain ⟨N, hN⟩ := exists_nat_gt s
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact (h.scaled_approx (by linarith [h.pos]) (.mon _)).mono (by linarith)

end Leg

theorem Light.free_aux (hv : v.Light w C e p) (hw : w ≤ k)
    (h : v.Span C e p k m l) (hu : cap k ≤ u) :
    FreeArc u v.speed v.wave (fun a => v.regAt a l) :=
  (hv.leg hw h hu).free

/-! ## Returning to the bank -/

noncomputable def scale4 : K :=
  (-K.real qDrive) / (2 * K.real qOpt)

theorem scale4_price : Price 0 scale4 := by
  unfold scale4; zprice [OptNorm.pos]

theorem scale4_eq : scale4 = reportFactor * amp^3 := by
  rw [scale4, reportFactor, ← div_div _ _ (amp^3), div_mul_cancel₀ _ (pow_ne_zero _ amp_pos.ne')]

namespace Light

variable (hv : v.Light w C e p)
include hv

theorem drive3_eq (hw : w ≤ k)
    (h : v.Span C e p k m l) {m' l'} (h' : v.Span C e p k m' l') :
    v.drive3 l = v.drive3 l' := by
  have he (a) (ha : Price (cap k) a) : v.echo l a = v.echo l' a := by
    have := ReplayTheory.tidy_across
      (h.across h' fun g => hv.open_aux hw g le_rfl ha)
    exact this
  funext θ x
  rw [drive3, drive3, (hv.leg hw h le_rfl).coeff, (hv.leg hw h' le_rfl).coeff]
  apply coeffZ_congr
  filter_upwards [mem_nhdsZ.mpr (show _ from ⟨cap k, Set.Subset.rfl⟩)] with a ha
  rw [he a (by simpa using (mem_disc.mp ha).price)]

theorem short : Leg v C p (w + 8) true v.grid.skim (cap (w+8)) :=
  hv.leg (by linarith) (hv.span_skim le_rfl) le_rfl

theorem match_G4_aux : Bank.MatchGrid v.grid C e p v.G4 := by
  have skim := hv.span_skim le_rfl
  obtain ⟨l, h⟩ : ∃ l, v.Span C e p (w+8) e l := by
    cases e
    · exact ⟨_, hv.span_base (by linarith)⟩
    · exact ⟨_, skim⟩
  have hw : w ≤ w + 8 := by linarith
  rw [G4, hv.drive3_eq hw skim h]
  exact (h.load.extract (hv.leg hw h le_rfl).drive3_tender).smul _

theorem price_G4_aux : Price (-(10^210 * w)) v.G4 :=
  (scale4_price.smul (hv.short.span.load.extract_price hv.short.drive3_tender
    hv.short.drive3_price)).mono (by zprice [hv.lower])

theorem formula_aux (θ : Phase) {y} (hy : Pack.Pos y) :
    Pack.kip2 y (v.grid.wave (v.grid.divU (v.G4 - v.kg)) θ) =
      Pack.B (v.wave θ) (v.wave θ) y (v.wave θ) := by
  let z := v.grid.wave (Bank.detune v.grid v.speed v.x) θ
  have h := hv.short.span.load
  have c := hv.cargo (hv.span_skim le_rfl)
  have hz : Pack.Pos z := (h.wave (h.detune c v.speed)).wave_pos θ
  have kg : v.grid.wave (v.grid.divU v.kg) θ = KC.I • z :=
    congrFun (h.wave_kg c v.speed) θ
  have pr : Pack.kip2 y (v.grid.wave
        (v.grid.divU (v.grid.extract (v.drive3 v.grid.skim))) θ) = _ :=
    h.probe hv.short.drive3_tender θ hy
  rw [Grid.divU_sub, Grid.wave_sub, Pi.sub_apply, Pack.kip2_sub_right, kg, Pack.kip2_smul_right,
    G4, Grid.divU_smul, Grid.wave_smul, Pi.smul_apply, Pack.kip2_real_right, KC.smul_def, pr]
  exact sub_eq_of_eq_add (Ward.DoseTheory.fee hv.short.free hy hz
    (congrFun (h.send_detune c v.speed) θ))

end Light

/-! ## Cubic comparison at actual amplitude -/

theorem G_eq_echo (v : Boat) :
    v.G .natural = v.grid.report (v.echo v.grid.skim amp) := by
  rw [echo, regAt_amp, dial_amp]
  rfl

theorem Leg.report_drive3 (h : Leg v C p k m v.grid.skim u) :
    (v.grid.plan C m p v.grid.skim).g.report (amp^3 • v.drive3 v.grid.skim) = v.G4 := by
  rw [Grid.report, h.span.load.extract_smul h.drive3_tender, smul_smul, ← scale4_eq]
  rfl

theorem Port.cubic (hv : v.Port C e p) :
    Price (0.49*lumen) (v.G .natural - v.G4) := by
  have h := hv.toLight.short
  have hl := h.span.load
  have hs : cap (c 112 + 8) < lumen/2 := by zprice []
  have hp := h.approx hs exact_amp.price
  have t := h.echo_tender (exact_amp.price.mono hs.le)
  have t' := hl.tender_smul h.drive3_tender (amp^3)
  have := report_price hl (hl.tender_sub t t') hp
  rw [report_sub hl t t', h.report_drive3] at this
  rw [G_eq_echo]
  exact this.mono (by zprice [])

theorem Admit.cubic_aux (hv : v.Admit d C e p) :
    Price (0.49*lumen) (v.G d - v.G4) := by
  rw [← sub_add_sub_cancel (v.G d) (v.G .natural) v.G4]
  exact (hv.sub_reg_aux.mono (by zprice [])).add hv.cubic

theorem Admit.price_G_aux (hv : v.Admit d C e p) : Price (-c 124 : ℝ) (v.G d) := by
  rw [← sub_add_cancel (v.G d) v.G4]
  exact (hv.cubic_aux.mono (by zprice [])).add (hv.price_G4_aux.mono (by zprice []))

/-! ## Assemble -/

variable [IntegrationTheory] [Degree.PairTheory]

public theorem assemble [ElemTheory] : HubTheory where
  open_amp hv := hv.open_aux
  free hv _ _ _ hw h := hv.free_aux hw h
  even hv := hv.short.wave.even
  match_G4 hv := hv.match_G4_aux
  price_G4 hv := hv.price_G4_aux
  formula hv := hv.formula_aux
  target_price hv := hv.price_aux
  door hv := hv.door_aux
  actual h := h.actual_aux
  useOpen h := h.use_aux
  reg_close hv := hv.close_aux
  drive_eq hv := hv.drive_aux
  drive_zero hv := hv.drive_zero_aux
  match_G hv := hv.match_aux
  price_G hv := hv.price_G_aux
  sub_G4 hv := hv.cubic_aux
  sub_reg hv := hv.sub_reg_aux
  sub_pair hv := hv.sub_pair_aux
  G_plain hv := hv.plain_aux
  stable hv := hv.stable_aux
  ward_phase hv := hv.ward_aux.1
  ward_time hv := hv.ward_aux.2.1
  ward_turn hv _ := hv.ward_aux.2.2 _
  green v := green_aux v
  insertion hb _ hx h := insertion_aux hb hx h
  Joint_G h := h.G_aux
  Move_G h := h.G_aux
  phase hv := hv.phase_aux
  G_phase hv := hv.phase_aux
  reindex hv := hv.reindex_aux
  G_reindex hv := hv.reindex_aux
  flux hv := hv.flux_aux
  G_flux hv := hv.flux_aux
  G_rotate hv := Az.rotate_G_aux hv

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Boat.assemble

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat
