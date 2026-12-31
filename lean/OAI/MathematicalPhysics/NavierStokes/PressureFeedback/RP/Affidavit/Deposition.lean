module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Site
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StockForRecognitionAtConstantDepth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Peel.Recognize
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Play
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press

/-! # Depositing a leaf

The EP show has supplied physical information through *all* P angles.
We unwind those stages, on a strip deeper than the last junction.
In particular, momentum with known launch is recognized backwards
**before** using a frozen plan.

Units throughout the affidavit are the strip station's (depth one).
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP

open Analysis.AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase
open SymbolAlgebra DifferentialLayer Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (FinalID GhostID Premiered Opened Semiplay)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (house duo ghost pAng through)
open Playbill.FinalID Playbill.GhostID

variable [Scale] [p : Params]

namespace Affidavit

/-! ## Sparkle

Prices and oscillations taken onto the deeper station. -/

section

section
wvariable Assigned

lemma aperture : desk.L.cap = fun _ => StressInverse.cap (pr 435) (pr 455) := by
  rw [Assigned.assignment]; rfl

end

section
wvariable Hosted

lemma desk_fee : MovingDomain.LineExtensionBound desk.L (now desk.Y) (pr 338) :=
  (climate.belt.position.prod climate.belt.velocity).mono (by rw [Hosted.tier, max_self])

wvariable Anchored

lemma aside_fee : MovingDomain.LineExtensionBound pantry.ledger
    (aside (I := KP) (now desk.Y)) (pr 338) :=
  Anchored.ledger.symm ▸ (Loan.aside (h := desk_fee)) world.da

end

section
wvariable HarmonicTransfer.BufferedCylinder.Day Playbill.FinalID

def offset (x : AsymptoticVector3) (θ : Playbill.pAng) := θ - P.plan.theta x

lemma leaf_show (t x θ) :
    leaf (t, x, θ) = f.yP (offset x θ) nodeStar (t, x) := by
  rw [← f.sample_YP, sample, offset, add_sub_cancel]

wvariable Playbill.Premiered GridOK Depth₁

lemma peel {t} (ht : t ∈ screen) (j) {α β}
    (e : Playbill.Agree (EP.pNode j) α β) :
    Playbill.Near Playbill.duo (f.y α nodeStar) (f.y β nodeStar) t (pr 460 * ‖P.ell j‖) :=
  (Premiered.finale.peel toward j _ _ e t ht).mono (by trop [one_d t])

wvariable HarmonicTransfer.FarApart Assigned

lemma all_near {t} (ht : t ∈ screen) (a) :
    Playbill.Near Playbill.duo (f.yP a nodeStar) desk.Y t (pr 460 / pr 480) := by
  have agree : Playbill.Agree (EP.pNode 0) (pAngles a) 0 := by
    rintro (_ | k) hk
    · rfl
    · exact (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_left (n := 11) hk)).elim
  rw [desk_Y]
  refine ((peel ht 0 agree).mono ?_).through (Premiered.finale.shadow toward 0 t ht)
  rw [P.norm_ell]
  trop [P.rungs 0]

end

wvariable HarmonicTransfer.FarApart GridOK Cadence.Calendar HarmonicTransfer.BufferedCylinder.Dates

lemma width (t) : launch.dial.width t ⊆ Playbill.duo.dial.width t :=
  PortEnvironment.Launch.stepP.width Playbill.duo.dial_ok t

wvariable Assigned Anchored Datebook Depth₁

lemma sight : pantry.ledger.sheet.Sub (Playbill.aisle Playbill.duo nodeStar) := by
  rw [Anchored.ledger, Datebook.da]
  refine VorticityClearance.turn_sub floor.subset ?_ ?_ _
  · rw [clock]
    exact fun _ _ => width _
  · rintro ⟨t, x⟩ _ v hv
    simp only [Ledger.pet, mem_ofPred_eq] at hv ⊢
    refine lt_of_le_of_lt ?_ hv
    rw [aperture]
    change ‖StressInverse.cap (pr 431) (pr 431 * dStar t ^ 3) v‖ ≤ _
    have d := one_d t
    have u := d_price t
    apply StressInverse.cap_mono_both (Real.exp_pos _)
    · exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ d)
    · trop
    · trop
    · trop [d, u]

wvariable Playbill.Premiered Playbill.Semiplay

lemma leaf_hasLineExtensionBound : MovingDomain.HasLineExtensionBound pantry.ledger leaf :=
  (view.filed toward).restrict sight

lemma leaf_vel : MovingDomain.HasLineExtensionBound pantry.ledger (MovingDomain.dot leaf) :=
  leaf_hasLineExtensionBound.cd Anchored.pantry_ok.epoch.ok.sheet _

lemma leaf_pair : MovingDomain.HasLineExtensionBound pantry.ledger (now leaf) :=
  let ⟨_, p⟩ := leaf_hasLineExtensionBound
  let ⟨_, v⟩ := leaf_vel
  ⟨_, p.prod v⟩

wvariable YardLaws

lemma leaf_read {t} (ht : t ∈ screen) {x} (hx : x ∈ Playbill.house) (θ) :
    now leaf (t, x, θ) = now (f.yP (offset x θ) nodeStar) (t, x) := by
  have o := Anchored.pantry_ok.epoch.ok.sheet
  have hp : (t, x, θ) ∈ pantry.ledger.dom := by
    rw [Anchored.pantry_ok.dom]; exact site ht hx _
  have h := (jornada (Affidavit.offset x θ)).euler.move
  exact now_eq ((leaf_hasLineExtensionBound.reg o).regAt (o.open_dom.mem_nhds hp))
    (h.regAt ⟨ht, hx⟩)
    (Filter.Eventually.of_forall fun _ => leaf_show ..)

lemma blind {t} (ht : t ∈ screen) {x} (hx : x ∈ Playbill.house) (off : x ∉ yard 7) (θ φ) :
    now leaf (t, x, θ) = now leaf (t, x, φ) := by
  rw [Affidavit.leaf_read ht hx, leaf_read ht hx]
  have a (θ) := (jornada (offset x θ)).euler.move
  apply now_eq ((a θ).regAt ⟨ht, hx⟩) ((a φ).regAt ⟨ht, hx⟩)
  filter_upwards [(jornada 0).time.isOpen.mem_nhds ht] with s hs
  exact Premiered.finale.blind toward s x ⟨hs, hx⟩ _ _
    (.inr fun mem => off (finale_room mem))

section
wvariable Hosted

/-- Strip through all P angles. -/
lemma shine : MovingDomain.LineExtensionBound pantry.ledger
    (now leaf - aside (now desk.Y)) (pr 460 / pr 480) := by
  have h := Anchored.pantry_ok
  obtain ⟨_, budget⟩ := leaf_pair
  refine (budget.sub aside_fee).filed.improve h.epoch.ok (by unfold pr; positivity) ?_
  rintro ⟨t, x, θ⟩ hp w hw
  rw [h.dom] at hp
  rw [pantry_clock] at hw
  have ht : t ∈ screen := Datebook.U.subset hp.1
  have hx : x ∈ Playbill.house := Datebook.W.subset hp.2.1
  refine ((all_near ht (offset x θ)).pair hx (width t hw)).congr fun _ hz => ?_
  dsimp only
  rw [leaf_read (page ht hw hz) hx]
  rfl

lemma bright : MovingDomain.LineExtensionBound pantry.ledger (now leaf) (pr 460) := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    (shine.add aside_fee).mono (show _ ≤ pr 460 from
      max_le (by trop) (by trop))

end

wvariable Ink

lemma echoes (i) {t x θ} (hp : (t, x, θ) ∈ world.S)
    {w} (hw : w ∈ pantry.ledger.clock.width t) {φ : Playbill.pAng}
    (same : ∀ k, banner.slot k < i → φ k = θ k) :
    Fare (fun z => now leaf (t + z * w, x, θ) - now leaf (t + z * w, x, φ))
      (pr 460 * ‖banner.ell i.castSucc‖) := by
  rw [pantry_clock] at hw
  have ht : t ∈ screen := Datebook.U.subset hp.1
  have hx : x ∈ Playbill.house := Datebook.W.subset hp.2.1
  have e : Playbill.Agree (EP.pNode i.castSucc)
      (pAngles (offset x θ)) (pAngles (offset x φ)) := by
    rintro (_ | k) hk
    · rfl
    · have h : P.slot k < i := Nat.lt_of_add_lt_add_left (n := 11) hk
      change θ k - _ = φ k - _
      rw [same k (by rw [Ink.surface.uses.slot]; exact h)]
  rw [Ink.surface.ell]
  refine ((peel ht i.castSucc e).pair hx (width t hw)).congr fun _ hz => ?_
  rw [leaf_read (page ht hw hz) hx, leaf_read (page ht hw hz) hx]

lemma hush {t x θ} (hp : (t, x, θ) ∈ world.S) (off : x ∉ banner.core) (φ) :
    now leaf (t, x, φ) = now leaf (t, x, θ) :=
  Affidavit.blind (Datebook.U.subset hp.1) (Datebook.W.subset hp.2.1) (Ink.core ▸ off) φ θ

wvariable Hosted

lemma rings : score.Rings pantry leaf (p.B 460) where
  cost := bright.fst
  oscillation i _ _ _ hp _ hw _ same := (echoes i hp hw same).fst
  blind _ _ _ φ hp off := congrArg Prod.fst (hush hp off φ)

lemma rings_vel : score.Rings pantry (MovingDomain.dot leaf) (p.B 460) where
  cost := bright.snd
  oscillation i _ _ _ hp _ hw _ same := (echoes i hp hw same).snd
  blind _ _ _ φ hp off := congrArg Prod.snd (hush hp off φ)

end

/-! ## Prices for peeling -/

abbrev base := p.B 461
abbrev fee := p.B 462

section
wvariable Datebook

lemma dx_norm (j : Fin 3) : ‖world.dx j‖ = if j = 2 then pr 455 else pr 435 := by
  rw [Datebook.dx, norm_spatial]

lemma dx [Separated p] (j) : ‖world.dx j‖ ≤ pr 460 := by
  rw [dx_norm]
  split <;> trop

wvariable Shape

lemma dry : pantry.Dry :=
  ⟨Shape.heading.pantry, fun _ _ => congrFun Datebook.r _, Datebook.q0,
    Datebook.stars, Datebook.tame⟩

wvariable Ink

variable [PantryAPI] [Separated p]

lemma rate {a} (ha : p.B 460 ≤ a) (i) :
    CellLaw pantry.stock (score.cell i) a fee := by
  apply dry.ok.kit.cell Shape.ok _ (fun k j => Shape.heading.grad_ready _ _ _ (dry.all _))
  apply Shape.heading.fits.cost
  · exact Ink.facts.fast_local (by simp) i _ (le_trans (by separate) ha)
  · have hz (j) : ‖Banner.diag 1 j * world.dx j‖ ≤ pr 479 := by
      rw [Banner.diag]
      split <;> trop [dx j]
    have hs := Ink.facts.slow (by simp) hz i
    have le : Real.exp (-P.terms.a i.castSucc) ≤ Real.exp (-p.B 462) := by
      change Real.exp (-P.gap _) ≤ _
      trop [P.rungs i.castSucc]
    exact ⟨p.B_pos _, fun j => (hs.label j).trans le,
      fun k j hk x hx => (hs.earlier k j hk x hx).trans le⟩

wvariable PivotSheet

lemma setup : Peel.Setup score.stack pantry.raw base fee where
  toStructure := Shape.ok.stackLaws
  kit i := {
    toCellLaw := by rw [← dry.flat]; exact rate (by separate) i
    flat := by rw [← dry.flat]; exact dry.ok.kit.stockOK
    positive := p.B_pos _
    room := by unfold tax; separate
    primitive := fun _ _ hx => (dry.ok.kit.prim 0 0 (by decide) hx).mono (by rw [add_zero])
    avg := fun _ _ hx => dry.ok.avg_slot i hx
  }
  curlLift := PivotSheet.curl
  ratio i := by
    rw [Score.ratio, show score.ell = _ from Ink.surface.ell]
    apply dry.test.mpr
    exact (LineExtensionBound.const _ ((P.ell i.castSucc)⁻¹ * P.ell i.succ)).mono (by
      rw [norm_mul, norm_inv, P.norm_ell, P.norm_ell]
      trop [P.step_one i])

end

/-! ## Announced launches, from root to leaf -/

open Screen

section
wvariable BannerID Playbill.FinalID CoupledStages.StageGeometry

/-- Seed plus increments. -/
abbrev lyric := banner.total f.seed f.mP

def note (n) (q : Pt KP) := Affidavit.lyric n q.2 • asymptoticUnitVec (2 : Fin 3)

lemma note_zero : Affidavit.note 0 = fun q => StressInverse.vertical f.seed q.2.1 := by
  funext q
  simp [Affidavit.note, Affidavit.lyric, Banner.total, StressInverse.vertical]

wvariable Calendar

def text (n) := world.vertical (Affidavit.lyric n)
def increment (i) := world.vertical (f.mP i)

end

section

wvariable Playbill.Premiered Playbill.Semiplay

lemma voice (i) : banner.Voice i (f.mP i) := view.loud.voices i i.castSucc_lt_last

section
wvariable Ink HarmonicTransfer.FarApart

lemma overture : banner.Nice (fun z => f.seed z.1) := by
  have cheap := view.base
  have sub : banner.xdirs ⊆ WaveMatch.widths (pr 437) (pr 435) := by
    intro x hx
    refine SupplementaryPaths.cap_widths (Real.exp_pos _) (Real.exp_pos _) (dx := banner.dx) ?_ hx
    intro j
    rw [Ink.surface.uses.dx]
    change SupplementaryPaths.tariffRate _ _ _ ≤ ‖spatial 435 440 j‖
    rw [norm_spatial, SupplementaryPaths.tariffRate]
    split <;> trop
  exact Banner.nice_label (cheap.reg.mono (subset_univ _))
    ⟨_, fun x _ => (cheap.jet x).mono_set sub⟩

end

wvariable Shape

lemma tone (n) : banner.Tone n (banner.chord f.mP n) :=
  (view.loud.voices.mono (Fin.le_last n)).tone Shape.heading.fits.ok

wvariable Ink HarmonicTransfer.FarApart

lemma nice (n) : banner.Nice (Affidavit.lyric n) :=
  overture.add (tone n).toNice

lemma trace (n) : Line (Affidavit.text n) (Affidavit.note n) :=
  fun _ => Shape.heading.fits.vertical_eval (nice n)

lemma static (n) : score.stack.init ∘ Affidavit.text n = Affidavit.text n :=
  funext (Shape.heading.fits.vertical_static (nice n))

lemma pref (n) : DifferentialLayer.VPred (score.stack.pref n) (Affidavit.text n) := by
  refine World.vertical_all ?_ (score.pref_const n 0)
  have fit := Shape.heading.fits
  refine ⟨(fit.early 1 (nice n)).mpr ?_, (fit.gated 1 (nice n)).mpr ?_⟩
  · intro x hx θ θ' hθ
    unfold lyric Banner.total
    rw [(tone n).early x hx θ θ' hθ]
  · intro z hz i a hx
    unfold lyric Banner.total
    rw [(tone n).gated z hz i a hx]

wvariable Datebook

lemma issue [PantryAPI] :
    Peel.Issued score.stack pantry.raw base Affidavit.text Affidavit.increment := by
  have fit := Shape.heading.fits
  exact {
    pref := pref
    static n := funext fun j => (fit.vertical_static (nice n) j).dt
    incr i := by
      apply fit.world.vec_ext
      intro a ha
      rw [A.vec_add, A.vec_smul, Affidavit.trace _ a ha, trace _ a ha, increment,
        fit.vertical_eval (voice i).toNice ha]
      unfold note lyric Banner.total
      rw [Banner.chord_succ _ _ (fit.mem ha), ← add_assoc, add_smul, mul_smul]
      rfl
    compact i := (fit.launch_one (voice i)).1
    silent i := funext fun j => (fit.vertical_static (voice i).toNice j).dt
    mean i := (fit.launch_one (voice i)).2.2
    cost i := by
      refine World.vertical_all (P := fun a => pantry.raw.B a base) ?_ (Gauge.zero _)
      refine Shape.heading.test (voice i).toNice (dry.all _) fun t ht => ?_
      rw [dry.price ht]
      exact fun x hx => (view.loud.bound i i.castSucc_lt_last x hx).trans (by trop)
  }

end

/-! ## The leaf, as a symbol -/

open Glue

section
wvariable Calendar Playbill.FinalID HarmonicTransfer.BufferedCylinder.Day

abbrev top := world.writeV leaf

wvariable BannerID CoupledStages.StageGeometry

abbrev Source := Peel.Origin score.stack pantry.raw fee
    Affidavit.text Affidavit.increment Affidavit.top

end

section
wvariable Playbill.Premiered GridOK YardLaws Datebook

lemma fixed {x} (hx : x ∈ world.W) (θ) :
    leaf (world.start, x, θ) = WindingPlacement.gate₁ nodeStar x := by
  rw [Affidavit.leaf_show, Datebook.start]
  exact (jornada _).anchor (Datebook.W.subset hx)

wvariable Assigned Playbill.Semiplay

lemma active (ξ) :
    Active world.U world.W world.start desk.K (Function.uncurry (f.x.shorter t1 nodeStar))
      (sample banner.theta ξ leaf) 0
      (MovingDomain.freeze (sample banner.theta ξ (note Playbill.through)) world.start) 0 := by
  have j := jornada ξ
  rw [view.launch] at j
  have y : sample banner.theta ξ leaf = _ := f.sect_YP ξ nodeStar
  rw [y, Datebook.U, Datebook.W, Datebook.start, desk_K, Active,
    show MovingDomain.sdivY _ 0 = 0 from funext fun _ => MovingDomain.sdivY_const 0,
    sub_zero, MovingDomain.Starts, MovingDomain.fibre_prod_of_mem j.start]
  exact ⟨j.euler, j.launch⟩

end

section
wvariable Playbill.Premiered Semiplay Shape Ink HarmonicTransfer.FarApart

/-- The momentum criterion simultaneously for root and leaf. -/
lemma rule (n) {y Y r R} (a : Line y Y) (b : Plate r R) :
    (DifferentialLayer.jacobian score.stack.dx y).det = 1 ∧ score.stack.Momentum y r (text n) ↔
      ∀ ξ, Evolves world.U world.W world.start
        (sample banner.theta ξ Y) (sample banner.theta ξ R)
        (MovingDomain.freeze (sample banner.theta ξ (note n)) world.start) 0 := by
  have v : Line (0 : DifferentialLayer.Vec world.Sym) 0 := fun _ _ => rfl
  have key := Shape.ok.mom_iff (static n) (a.sectionAt rfl) (b.sectionAt rfl)
    ((trace n).covector rfl) (v.sectionAt rfl)
  rw [Glue.Mom, Matrix.mulVec_zero,
    show score.stack.prim ∘ (0 : DifferentialLayer.Vec world.Sym) = 0 from funext fun _ => map_zero _,
    add_zero] at key
  exact key

end

wvariable Shape
variable [PantryAPI]

lemma post {Y} (hf : MovingDomain.HasLineExtensionBound pantry.ledger Y)
    (g : banner.Tag (Screen.D world) Y) :
    Line (world.writeV Y) Y ∧ DifferentialLayer.VPred
      (score.stack.pref Playbill.through) (world.writeV Y) := by
  have h := Shape.heading.pantry
  have read : Line (world.writeV Y) Y := .write h.world (h.kit.nice hf (by
    rintro k ⟨t, x, θ⟩ hp
    simpa [ea] using g.loops t x ⟨hp.1, hp.2.1⟩ θ k))
  refine ⟨read, fun j => ⟨score.early_last _, ?_⟩⟩
  rintro ⟨t, x, θ⟩ hp i a ha
  rw [← A.vec_apply, ← A.vec_apply (world.here (t, x, θ)),
    read _ hp, read _ (by exact ⟨hp.1, hp.2.1, trivial⟩)]
  exact congrFun (g.gate t x ⟨hp.1, hp.2.1⟩ θ i a ha) j

wvariable HarmonicTransfer.FarApart GridOK Cadence.Calendar
  HarmonicTransfer.BufferedCylinder.Dates Depth₁
wvariable Playbill.Premiered Semiplay Assigned Anchored Datebook

lemma posted : Line top leaf ∧ DifferentialLayer.VPred (score.stack.pref Playbill.through) top := by
  refine post leaf_hasLineExtensionBound ?_
  rw [Screen.D, Datebook.U, Datebook.W]
  exact view.tag toward

lemma line : Line top leaf := posted.1

wvariable YardLaws

lemma init : DifferentialLayer.VPred (score.stack.pref 0) (score.stack.init ∘ top) := by
  intro j
  have hw := Shape.ok.world
  apply Shape.ok.pref_zero_iff.mpr
  apply hw.early_iff.mpr
  rintro ⟨t, x, θ⟩ hp φ -
  have st := line.start hw
  change (A.start ∘ top) j _ = (A.start ∘ top) j _
  rw [← A.vec_apply, ← A.vec_apply (world.here (t, x, θ)),
    st _ hp, st _ (by exact ⟨hp.1, hp.2.1, trivial⟩)]
  exact congrFun ((fixed hp.2.1 φ).trans (fixed hp.2.1 θ).symm) j

wvariable Ink Hosted PivotSheet

theorem dig [CellTheory] :
    ∃ y z, Source y z := by
  have ok := Shape.ok
  have v := line.vel score ok.world
  have up : p.B 460 + p.B 460 ≤ base := by separate
  have sel : Plate (0 : DifferentialLayer.Mat3 world.Sym) 0 := fun _ _ => rfl
  have solved := (Affidavit.rule through line sel).mpr (fun ξ => (active ξ).evolves ok.world.start)
  exact Peel.factor setup issue {
    pref := posted.2
    init := init
    vol := solved.1
    mom := solved.2
    cost := ⟨(rings.frame line dry ok rfl (rate le_rfl) dx).mono up,
      (rings_vel.frame v dry ok rfl (rate le_rfl) dx).mono up⟩
    osc := fun i => (rings_vel.osc v dry ok i).mono (by separate)
    core := rings_vel.core v ok.world
  }

end Affidavit
end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
