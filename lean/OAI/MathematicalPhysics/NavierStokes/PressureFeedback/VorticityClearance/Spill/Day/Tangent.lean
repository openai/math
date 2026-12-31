module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Spill.Day.Junction
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Campaign.Deployment
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Affidavit.Deposition
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Tangent purchase

The path-zero deployment around the incumbent gives the right
inverse at low vertical frequency (`Bought`). Send an appeal for
a compatible request and late force (`aim`), then differentiate.

Our requested data will be scaled by `μ` at the final tray
radius, so divide by `μ` in all output payments.
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VorticityClearance.Spill.Day

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open Repinning SupplementaryPaths
open PressureFeedback NonlinearStack SymbolAlgebra PolarPhase
open RP RP.Campaign Motor
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (house Backdrop)
open Filter
open scoped Topology

variable [Scale]

lemma ball : ∀ᶠ z : 𝓡 in 𝓝 0, ‖z‖ < 1 :=
  (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)

variable [p : Params] {μ : 𝓡} (price : ‖μ‖ = limit)
wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

/-! ## Appeal

We need the compatibility and compactness of the appeal at
the larger P station, including the early times. Fill with
zero there — extending a field from the dock. -/

/-- Extended by zero (and scaled down). -/
def posted (μ : 𝓡) (g : Film) : Film :=
  fun σ => {p | p.1 ∈ dock}.indicator (μ • g σ)

section

variable {g : Film}

lemma posted_off (σ) {p} (hp : p.1 ∉ dock) : posted μ g σ p = 0 :=
  indicator_of_notMem (show p ∉ {p | p.1 ∈ dock} from hp) _

lemma posted_on (σ) {p} (hp : p.1 ∈ dock) : posted μ g σ p = μ • g σ p :=
  indicator_of_mem (show p ∈ {p | p.1 ∈ dock} from hp) (μ • g σ)

wvariable HarmonicTransfer.FarApart GridOK Depth₁ ReferenceMotion.Days Accepted Hotel Booking
variable (h : Docked RP.low g lowCost)
include h

omit [HarmonicTransfer.FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Base] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking] in
lemma tight (σ) {p} (hx : p.2 ∈ Playbill.house) (n : posted μ g σ p ≠ 0) :
    p.2 ∈ yard 7 := by
  have hd : p.1 ∈ dock := by_contra fun e => n (posted_off σ e)
  rw [posted_on σ hd] at n
  exact (h.inside σ (show p ∈ lodge.S from ⟨sub hd, hx⟩) fun e => n (by rw [e, smul_zero])).2

wvariable Playbill.Theatre

omit [HarmonicTransfer.FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Base] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma posted_here (σ) : EqOn (posted μ g σ) (μ • g σ) lodge.S := by
  intro p hp
  by_cases t : p.1 ∈ dock
  · exact posted_on σ t
  · rw [posted_off σ t, Pi.smul_apply, h.off σ hp t, smul_zero]

wvariable Ink
include price

omit [Depth₁] [Booking] in
/-- The force posted on frozen sections gives a *free-angle* loan
on station. -/
lemma cheap_force :
    Priced (RP.card RP.V RP.low) (posted μ g) (Real.exp kickCost) := by
  have tag : banner.Tag (RP.space dock) (roll banner (posted μ g)) :=
    (h.price.tag.map (μ • ·)).congr fun _ hp => posted_on _ hp.1
  refine extension_price inter_subset_left H_low ⟨tag, ?_⟩ (turn_ok nodeStar H_low) ?_
  · exact (((LineExtensionBound.const _ μ).smul h.price.loan).mono
      (by trop [price, Tray.max_radius .O])).congr
      fun _ hp => posted_on _ hp.1
  · intro σ p hp ht
    by_cases hd : p.1 ∈ dock
    · rw [posted_on σ hd, h.quiet σ p ⟨sub hd, hp.2⟩ ht, smul_zero]
    · exact posted_off σ hd

wvariable Routes Assigned Anchored Datebook Shape
variable [PantryAPI]

omit [Depth₁] [Booking] in
/-- Write to the apron, meeting the specifications (`Kicked`)
of reactivation with the desired force on sections. -/
lemma aim : ∃ j, Kicked j (posted μ g) := by
  have c := cheap_force price h
  have paid : MovingDomain.LineExtensionBound pantry.ledger
    (roll banner (posted μ g)) _ := Campaign.ledger.symm ▸ c.loan
  have d := Affidavit.dry
  obtain ⟨line, pref⟩ := Affidavit.post paid.filed (c.tag.mono fun _ hp =>
    ⟨Datebook.U.subset hp.1, Datebook.W.subset hp.2⟩)
  refine ⟨_, ⟨fun i => ⟨pref i, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro x hx n
    rw [← A.vec_apply, line x hx]
    have v : roll banner (posted μ g) x = 0 := by_contra fun e =>
      n (RP.Ink.core.symm.subset (Day.tight h _ (Datebook.W.subset hx.2.1) e))
    rw [v]; rfl
  · rw [d.flat]
    exact d.testV.mpr (paid.congr fun _ hp => line _ (d.mem.mp hp))
  · intro z σ p hp
    rw [Pi.smul_apply, posted_off, smul_zero]
    · rfl
    · exact fun hd => disjoint_left.mp
        (Routes.routes₁.disjoint (GridOK.star_n.trans GridOK.nj) node) hp.1 hd.2
  · intro z σ p hp
    have m := site hp.1 hp.2 (banner.theta p.2 + σ)
    rw [kickAt, sample, world.padV_smul, Pi.smul_apply, world.padV_apply _ m.2.1, line _ m]
    exact congrArg (z • ·) (congrFun (sect_roll banner σ _) p)

end

/-! ## Launch tangent

Differentiate the launching chord. We keep frequency licenses,
jet prices up to the scale factor, and support. -/

section
wvariable HarmonicTransfer.FarApart Accepted Ink YardLaws

include price in
lemma launch_note {a : 𝓡 → Chord} (pulse : Pulse banner.S a)
    (c : ∀ z, ‖z‖ < 1 → Chime (a z)) :
    ∃ π, Note π pour ∧ ∀ σ, EqOn (π σ) (banner.slice σ (μ⁻¹ • change a)) Playbill.house := by
  have op : OpenRep banner.S := by
    rw [Banner.S, RP.Ink.W]
    exact (YardLaws.region _).prod .univ
  have reg z hz := (c z hz).nice.reg
  have joint := Disc.joint op reg pulse
  have jet x (hx : x ∈ banner.S) :
      JetBound banner.dirs (μ⁻¹ • change a) x pour := by
    have k : JetBound banner.dirs (change a) x (rate 466) := by
      have v := Disc.cjet_deriv op.isOpen joint pulse hx
        (fun z hz => (c z hz).nice.cjet RP.Ink.facts.ok (c z hz).size hx)
        (show ‖(0 : 𝓡)‖ < 1 by simp) (by simp [Banner.dirs, Banner.cap])
      simp [dirDerivWithin_univ] at v
      exact v
    exact ((JetBound.const _).mul k).mono (by rw [norm_inv]; trop [price, Tray.limit_low])
  have nice : banner.Nice (μ⁻¹ • change a) := by
    refine ⟨(RegularOn.const _).smul (Motor.change_reg op.isOpen joint), ?_, _, jet⟩
    exact fun k x hx => congrArg (μ⁻¹ • ·) (EventuallyEq.deriv_eq
      (ball.mono fun z hz => (c z hz).nice.loops k x hx))
  have gated : banner.Gated (μ⁻¹ • change a) :=
    fun x hx i p hp => congrArg (μ⁻¹ • ·) (EventuallyEq.deriv_eq
      (ball.mono fun z hz => (c z hz).gated x hx i p hp))
  have tight x (hx : x ∈ banner.S) : (μ⁻¹ • change a) x ≠ 0 → x.1 ∈ yard 6.28 := by
    contrapose!
    intro hn
    have ev : (fun z => a z x) =ᶠ[𝓝 0] fun _ => 0 :=
      ball.mono fun z hz => not_not.mp (mt ((c z hz).patch x hx) hn)
    rw [Pi.smul_apply, change, ev.deriv_eq, deriv_const, smul_zero]
  exact Accepted.warrant.note_of_nice nice gated tight
    (show 0 ≤ pour by tfast) (fun _ hp => (jet _ hp).norm)

end

/-! ## Velocity price

A free-angle price uses changes of the free-angle motion,
and the incumbent's strain rather than the free-angle
derivative of that motion. This gives exactly the
Eulerian tangent on every frozen section. -/

wvariable BannerID HarmonicTransfer.Material.Farm

abbrev L := manifest RP.J

/-- Free-angle test above the day ledger. -/
structure Rates (w : SheetField) (c : ℝ) : Prop where
  tag : banner.Tag lodge.S w
  ni : NearlyInternalOn w L.dom
  day {t} : t ∈ RP.J → MovingDomain.LineExtensionBound (L.day t) w (c / depthProfile t)

lemma shift (op : OpenRep L.dom)
    (W : 𝓡 → SheetField)
    (tag : ∀ z, ‖z‖ < 1 → banner.Tag lodge.S (W z))
    (reg : ∀ z, ‖z‖ < 1 → RegularOn (W z) L.dom)
    (pulse : Pulse L.dom W)
    (fee : ∀ z, ‖z‖ < 1 → ∀ t ∈ RP.J, MovingDomain.LineExtensionBound (L.day t)
      (W z - W 0) (rate 466 / depthProfile t)) :
    Rates (change W) (rate 466) where
  ni := (pulse.change_reg op reg).ni
  tag := .of_flick (fun _ _ hx _ _ e => EventuallyEq.deriv_eq (ball.mono
    fun z hz => (tag z hz).flick hx e))
  day {t} ht := (Sheet.deriv_lineExtensionBound (S := (L.day t).sheet)
    (fun p hp => pulse p hp.1) (fun z hz => fee z hz t ht)).1

wvariable HarmonicTransfer.FarApart GridOK Depth₁ ReferenceMotion.Days Accepted Hotel Booking

omit [HarmonicTransfer.FarApart] [Encore] [Act] [GridOK] [Depth₁] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Booking] in
lemma door : OpenRep L.dom :=
  (move 0).op.preimage (f := fun x : Pt KP => (x.1, x.2.1)) (by fun_prop)

/-- Strain of incumbent (lifted). -/
abbrev strainLift := roll banner (fun σ => MovingDomain.strainY (Y σ))

/-- Free-angle velocity to be billed, after rescaling back. -/
def amount (μ : 𝓡) (W : 𝓡 → SheetField) : SheetField :=
  fun p => μ⁻¹ • (change (MovingDomain.dot ∘ W) p - strainLift p *ᵥ change W p)

include price in
omit [Encore] [Act] [GridOK] [Depth₁] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Days] in
lemma billed [Ink] {W} (h : Passage RP.J depthProfile W) :
    Rates (amount μ W) pour := by
  have m := Accepted.jacobian
  have x := shift door W (fun _ => h.tag) (fun _ => h.reg) h.pulse
    (fun _ hz _ ht => (h.day hz ht).fst)
  have v : Rates (change (MovingDomain.dot ∘ W)) (rate 466) := by
    refine shift door _ (fun _ hz => (h.tag hz).cd RP.Ink.facts.ok (move 0).op.isOpen
      (fun _ hp => ⟨trivial, RP.Ink.W.symm ▸ hp.2⟩) _) (fun _ hz => ?_) ?_
        (fun _ hz _ ht => (h.day hz ht).snd)
    · exact (h.reg hz).cds_univ door.isOpen [(1, 0)]
    · exact fun _ => Disc.cds_univ door.isOpen (fun _ => h.reg) h.pulse [(1, 0)]
  refine ⟨(v.tag.sub (m.tag.map₂ x.tag _)).map _, ?_, ?_⟩
  · exact (NearlyInternalOn.const _).smul (v.ni.sub (m.loan.ni.mulVec x.ni))
  · intro t ht
    refine ((LineExtensionBound.const _ _).smul
      ((v.day ht).sub ((m.loan.day t).mulVec (x.day ht)))).mono ?_
    rw [norm_inv]
    trop [price, Tray.limit_low, one t]

omit [Encore] [Act] [GridOK] [Depth₁] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Days] in
/-- Read the free-angle price through any family that agrees on
sections; in particular get the right hourly pace with depth. -/
lemma import_price [Playbill.Theatre] {w} (a : Rates w pour)
    {v : Film} (h : ∀ σ, EqOn (v σ) (banner.sect σ w) lodge.S)
    {Z} (hz : slim ≤ Z) :
    Fresh banner (book Z) v ∧ ∀ σ, Hourly (v σ) (fun t => pour / depthProfile t) := by
  have e : EqOn (roll banner v) w L.dom := by
    intro p hp
    conv => rhs; rw [← roll_sect banner w]
    exact h _ hp
  have r : H ≤ RP.rough := by tfast
  have o := turn r
  have nn : 0 ≤ pour := by tfast
  have u := LineExtensionBound.of_days o nn a.ni
    (fun t ht => (a.day ht).mono (div_le_self nn (one t)))
  refine ⟨raise ⟨a.tag.congr e, (u.congr e).filed⟩ r (le_trans (by tfast) hz), ?_⟩
  intro σ t ht y hy
  have m := (a.day ht).congr (fun _ hp => e hp.1)
  exact timely_of_lineExtensionBound_roll (L := (book RP.rough).day t) m (o.day ht) σ
    (t, y) ⟨⟨ht, hy⟩, ok.refl ht⟩

wvariable Playbill.Theatre Ink Playbill.Semiplay

section

variable {g : Film} {q : Pack}
variable {M W x a}
variable (r : Deployment M (posted μ g) (μ • q) W x a)

/-- Tangent velocity, on sections. -/
abbrev velocity (W : 𝓡 → SheetField) : Film := fun σ => tangent (fun z => banner.sect σ (W z))

include r

include price in
omit [Encore] [Act] [GridOK] [Depth₁] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Days] in
lemma earned {Z} (hz : slim ≤ Z) :
    Fresh banner (book Z) (μ⁻¹ • velocity W) ∧
      ∀ σ, Hourly (μ⁻¹ • velocity W σ) (fun t => pour / depthProfile t) := by
  refine import_price (v := μ⁻¹ • velocity W) (billed price r.pass) ?_ hz
  intro σ p hp
  let u := (p.1, p.2, banner.theta p.2 + σ)
  change μ⁻¹ • velocity W σ p =
    μ⁻¹ • (change (MovingDomain.dot ∘ W) u - banner.sect σ strainLift p *ᵥ change W u)
  have center : banner.sect σ (W 0) = Y σ := r.center ▸ Playbill.Show.sect_YP ..
  rw [strainLift, sect_roll, velocity, tangent, center]
  refine congrArg (μ⁻¹ • ·) (congrArg (· - _) (EventuallyEq.deriv_eq (ball.mono (fun z hz => ?_))))
  exact congrArg Prod.snd (now_eq
    ((r.pass.reg hz).regAt (door.isOpen.mem_nhds (show u ∈ L.dom from hp)))
    ((r.run z hz σ).euler.move.regAt hp)
    (Eventually.of_forall (fun _ => rfl))).symm

/-! ## Equations and the matching bill

Use engine linearization on the actual path-zero runs.
At the zero section this also gives the derivative of the
emission charge — so redemption is exact at linear order,
even though the nonlinear response was allowed a constant
error. -/

wvariable YardLaws Playbill.Backdrop Sales
variable [NearlyInternal.ColKernelTheory]
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.FinalID (f)

omit [HarmonicTransfer.FarApart] [Depth₁] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma receipt (h : Docked RP.low g lowCost) {k : Pack} (tan : HasSlope x k) :
    Redeems RP.D k (bill (velocity W) + μ • q.bill) ∧
      (∀ σ, MovingDomain.Delta lodge.S lodge.K (Y σ) (velocity W σ) (incident k σ) (μ • g σ)) ∧
      (∀ σ, MovingDomain.Starts lodge.S (Y σ)
        (velocity W σ) start (vertical (banner.slice σ (change a)))) := by
  have center σ : banner.sect σ (W 0) = Y σ := r.center ▸ Playbill.Show.sect_YP ..
  have linear σ := Linearized.of_run (fun z hz => r.run z hz σ)
    (fun _ hp => r.pass.pulse _ hp)
    (fun _ _ => Disc.id.smul (Disc.const _))
    (fun _ _ => by rw [zero_smul]) (YardLaws.isClopen _).isClosed

  refine ⟨?_, fun σ => ?_, fun σ => ?_⟩
  · have c := (linear 0).charge_deriv (light₁ 0)
      (fun _ ht hl => ⟨ht, Backdrop.light.path Backdrop.roll.laws
        (Nat.zero_le _) hl⟩)
    rw [center] at c
    obtain ⟨b, hb⟩ := r.bill
    have t := (hasSlope_const b).add (c.add (hasSlope_smul (μ • q).bill))
    rw [zero_add] at t
    exact Asymptotic.HasSlope.redeems tan t (ball.mono (hb 0))
  · have d := (linear σ).delta
    rw [center] at d
    refine d.congr (eqOn_refl ..) (eqOn_refl ..)
      (fun _ _ => (Sales.ambient_tangent tan _ _).deriv.symm) ?_
    intro p hp
    have f := hasSlope_hasDerivAt.mp (hasSlope_smul (posted μ g σ p))
    exact (f.deriv.trans (posted_here h σ hp)).symm
  · have pul : Pulse Playbill.house (fun z => f.seed + banner.slice σ (a z)) :=
      fun _ hy => (Disc.const _).add (r.song _ ⟨RP.Ink.W.symm ▸ hy, trivial⟩)
    have j := (linear σ).run_launch (fun z hz => r.run z hz σ) pul
    have e : change (fun z => f.seed + banner.slice σ (a z)) =
        banner.slice σ (change a) :=
      funext fun y => deriv_const_add (f := fun z => banner.slice σ (a z) y) _
    rw [e] at j
    rw [← center]
    unfold MovingDomain.Starts
    rw [MovingDomain.fibre_prod_of_mem start_mem]
    exact j

end

/-! ## Return to unit scale -/

wvariable Routes Assigned Anchored Datebook Shape Pulsation
wvariable YardLaws Playbill.Backdrop Sales Purses
variable [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] [PantryAPI]

include price in
omit [Depth₁] in
lemma purchase : Bought := by
  constructor
  intro Z g q hz h fee
  obtain ⟨j, kicked⟩ := aim price h
  have ask : Fee RP.D (μ • q) (Tier.P.repin * limit) limit limit := by
    rw [mul_comm, ← price]
    simpa only [mul_one] using fee.smul μ
  obtain ⟨M, W, x, a, r⟩ := Pulsation.deliver kicked ask

  obtain ⟨k, tan, cost⟩ := Purses.derive ready.dial r.plot r.fee
  obtain ⟨π, note, start⟩ := launch_note price r.song r.chime
  obtain ⟨fresh, day⟩ := earned price r hz
  obtain ⟨credit, d, launch⟩ := receipt r h tan
  have ne : μ ≠ 0 := norm_pos_iff.mp (price.symm ▸ Tray.O.radius_pos)
  refine ⟨μ⁻¹ • velocity W, π, μ⁻¹ • k, ⟨fresh, day, ?_, ?_⟩, note, ?_, ?_, ?_⟩
  · intro σ
    have e := (d σ).smul μ⁻¹
    simp only [Pi.smul_apply, inv_smul_smul₀ ne] at e
    rw [incident, greedy_smul]
    exact e
  · intro σ
    refine ((launch σ).smul μ⁻¹).congr (eqOn_refl ..) (eqOn_refl ..) ?_
    intro y hy
    rw [rise, vertical, start σ hy.2]
    exact mul_smul ..
  · have e : k.r = μ • q.r := Asymptotic.HasSlope.r_exact tan _ (ball.mono r.repin)
    change μ⁻¹ • k.r = q.r
    rw [e, inv_smul_smul₀ ne]
  · apply (cost.smul _).mono <;>
      rw [norm_inv, price, mul_comm _ limit, inv_mul_cancel_left₀ Tray.O.radius_pos.ne']
    tfast
  · have e := credit.smul μ⁻¹
    rw [smul_add, inv_smul_smul₀ ne] at e
    rw [bill, Pi.smul_apply, bill_smul (d 0).toCurrent]
    exact e

end PressureFeedback.VorticityClearance.Spill.Day

namespace PressureFeedback.VorticityClearance.Spill.Day

open Analysis.AsymptoticField MovingDomain Cadence StressInverse
open PressureFeedback NonlinearStack SymbolAlgebra PolarPhase RP RP.Campaign Motor Repinning

public theorem bought
    [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] [PantryAPI] :
    WStep (HarmonicTransfer.FarApart GridOK Depth₁
      ReferenceMotion.Days Accepted Hotel Booking Playbill.Theatre
      RP.Ink YardLaws Playbill.Semiplay
      Routes Assigned Anchored Datebook Shape Pulsation Playbill.Backdrop Sales Purses)
      (: Bought) := by
  filter_upwards
  intros
  obtain ⟨μ, pay⟩ := NormSurj.exists_eq (K := 𝓡) Tray.O.radius_pos
  exact purchase pay

end PressureFeedback.VorticityClearance.Spill.Day

end

end OAI.MathematicalPhysics.NavierStokes
