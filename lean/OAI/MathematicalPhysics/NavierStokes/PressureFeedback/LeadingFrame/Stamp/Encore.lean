module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Debut
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Calibration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof
import OAI.Analysis.AsymptoticField.JetScale

/-!
# P sales

Check the Epic polar flags at beacon and ordinary prices; they are
cheap even with the extra beacon spatial derivative. Verify spatial
prices through short ceilings and static prices through scan time;
take the pose receipts, clock agreements (with static spin
orthogonal to clock), land and calibration into the general stamps.

* E desk: beacon; also price wider temporal tests for its bias.
* Open the ordinary land of RP for clearance (`welcome`).
* RP desk: beacon and ordinary (after clearance).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

set_option autoImplicit false
open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall)
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale]

/-! ## Shared estimates -/

section
variable [Params]

/-- Aperture for pricing first derivatives on beacon scan spacetime,
a bit larger than needed on the run sheet. -/
def lens (d : ProbeBudget) : Set ST :=
  {v | ‖v.1‖ ≤ price 300 * (rateH d)⁻¹ ∧ ‖v.2‖ ≤ price 300 * d.tier.H⁻¹}

variable {Y Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

structure Shiny (d : ProbeBudget) (S : Set AsymptoticVector3) (f : ST → Y) (A : ℝ) : Prop where
  reg : RegularOn f (scan ×ˢ S)
  jet : ∀ t ∈ scan, ∀ x ∈ S, JetBound (lens d) f (t, x) A
  dh : ∀ t ∈ scan, ∀ x ∈ S, ∀ i, JetBound (lens d) (Geo.dh i f) (t, x) A

variable {d : ProbeBudget} {S : Set AsymptoticVector3} [HarmonicTransfer.FarApart]

theorem Shiny.watch [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    {f : ST → Y} {A} (h : Shiny d S f A) (ha : 0 ≤ A)
    (hg : (fastRun d S).Good) :
    Watch (fastRun d S) bars f A := by
  let k := fastRun d S
  have dil : ∀ x ∈ k.sheet.dom, MovingDomain.Dilates (k.sheet.dir x) (lens d) := by
    intro x hx v hv
    obtain ⟨c, -, hc⟩ := MovingDomain.exists_billet (by tfast : 0 < price 300)
    obtain ⟨tv, lv, -⟩ := Run.rows (hg.ok.ray hx hv)
    refine ⟨c, by rw [hc]; tfast, ?_, ?_⟩
    · rw [Prod.smul_fst, norm_smul, hc]
      exact mul_le_mul_of_nonneg_left (tv.mem_dir hg.time) (by tfast)
    · rw [Prod.smul_snd, norm_smul, hc]
      exact mul_le_mul_of_nonneg_left (cap_hint (lv.mem_dir hg.land)).1 (by tfast)
  refine ⟨hg.ok.of_cjet dil ha h.reg (fun _ hp => h.jet _ hp.1 _ hp.2), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hg.ok.of_cjet dil ha (h.reg.cds_univ hg.ok.open_dom [(0, asymptoticUnitVec i)])
    (fun _ hp => h.dh _ hp.1 _ hp.2 i)

variable {a : Almanac}

theorem Almanac.price_base (a : Almanac) : price 300 ≤ a.posted := by
  unfold posted
  cases a.tier <;> tfast

/-! ### P flag -/

section

open PolarPhase.Polar
open PolarPhase (Kit)

variable [Kit]

/-- The inexpensive Epic flag, also with one spatial derivative.
The beacon watch can thus ask for the derivative without buying it
from much narrower spatial jets. -/
theorem advert {c : 𝓡} (hc : ‖c‖ ≤ 1) (hs : S ⊆ zone) :
    Shiny a.d S (fun p => PolarPhase.P.frame c p.2) a.posted := by
  let disk : Set ST := Metric.closedBall 0 (price 291)⁻¹
  have incl : lens a.d ⊆ disk := by
    intro p hp
    apply mem_closedBall_zero_iff.mpr
    exact max_le (hp.1.trans (by unfold rateH; cases a.d.tier <;> tfast))
      (hp.2.trans (by cases a.d.tier <;> tfast))
  have scatter : MapsTo Prod.snd (scan ×ˢ S) zone := fun _ h => hs h.2
  have jet (t) (x) (hx : x ∈ S) :
      JetBound disk (fun p => PolarPhase.P.frame c p.2) (t, x) (price 291) := by
    have D := Kit.axes.D_price.jet x (hs hx)
    have A := (Kit.axes.R_price.jet x (hs hx)).add D
    have G := A.add (JetBound.const (PolarPhase.P.α • Z))
    have P := D.add (((JetBound.const c).mono hc).smul A)
    have J : JetBound PolarPhase.elbow (PolarPhase.P.frame c) x (price 291) :=
      ((G.prod (JetBound.const Z)).prod P).mono (by
        rw [norm_smul, show ‖Z‖ = 1 from norm_asymptoticUnitVec 2, Kindle.norm_alpha]
        tfast)
    exact J.comp_linear (ContinuousLinearMap.snd ..) (x := (t, x)) fun v hv =>
      mem_closedBall_zero_iff.mpr ((norm_snd_le v).trans (mem_closedBall_zero_iff.mp hv))
  refine ⟨?_, fun t _ x hx => ((jet t x hx).mono_set incl).mono
    (le_trans (by tfast) a.price_base), ?_⟩
  · have D := Kit.axes.D_price.reg
    have A := Kit.axes.R_price.reg.add D
    have G := (A.add (RegularOn.const (PolarPhase.P.α • Z))).prod (RegularOn.const Z)
    have P := D.add ((RegularOn.const c).smul A)
    exact (G.prod P).comp RegularOn.id.snd scatter
  · intro t _ x hx i
    refine (((jet t x hx).dirDerivWithin_ball
      (by tfast) _).mono_set incl).mono (le_trans ?_ a.price_base)
    rw [Prod.norm_mk, norm_zero, norm_asymptoticUnitVec]
    tfast

variable [Material.Farm] [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds]

omit [Kit] [HarmonicTransfer.FarApart] in
lemma polo {x} (hx : x ∈ yard 8) : Carve.Lot x :=
  Carve.epRoom.polar _ (CoupledStages.HasStageBounds.W.symm ▸ hx)

theorem fan_O {x} (hx : x ∈ yard 8) {i j} (hne : i ≠ j) :
    1 ≤ ‖(frameO i x).d ⨯₃ (frameO j x).d‖ := by
  let d k := (frameO k x).d
  have det : Z ⬝ᵥ d i ⨯₃ PolarPhase.P.A x = -1 := by
    have h : (PolarPhase.P.A x + PolarPhase.P.α • Z) ⬝ᵥ Z ⨯₃ d i = -1 := ((polo hx).regular i).angle
    rwa [add_dotProduct, smul_dotProduct, dot_self_cross, smul_zero, add_zero,
      triple_product_permutation] at h
  have Δ : d j - d i = ((i.val : 𝓡) - j.val) • PolarPhase.P.A x := by
    change (D x + (-(j.val : 𝓡)) • _) - (D x + (-(i.val : 𝓡)) • _) = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, neg_sub_neg]
  have e : ‖Z ⬝ᵥ d i ⨯₃ d j‖ = 1 := by
    rw [← sub_add_cancel (d j) (d i), map_add, cross_self, add_zero, Δ,
      map_smul, dotProduct_smul, det, smul_eq_mul, mul_neg_one, norm_neg,
      ← fixed_natCast, ← fixed_natCast, ← fixed_sub]
    exact norm_fixed (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_injective.ne hne)))
  simpa only [show ‖Z‖ = 1 from norm_asymptoticUnitVec _,
    one_mul] using e.symm.trans_le (norm_dotProduct_le _ _)

theorem dress (h : a.Timed) (ht : a.tier ≠ .K) (hp : Plaza a.d S)
    (hs : S ⊆ yard 8) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    a.Box S (PolarPhase.P.frame c) ∧
    Watch (fastRun a.d S) bars (fun p => PolarPhase.P.frame c p.2) a.posted := by
  have hg := h.fast_ok S (petite_lot hp).ok
  have w := (advert (a := a) hc (fun _ hx => (polo (hs hx)).mem)).watch
    (le_trans (by tfast) a.price_base) hg
  obtain ⟨rel, eq⟩ : ((price 360) ^ 100)⁻¹ ≤ a.contrast ∧ a.b = price 360 := by
    unfold Almanac.contrast Almanac.b
    cases e : a.tier with
    | K => contradiction
    | _ => exact ⟨by tfast, rfl⟩
  refine ⟨⟨⟨(w.bill.comp ((fastRun ..).atTime Watch.scan_a)).filed, ?_, ?_⟩, hp⟩, w⟩
  · intro x hx y hy hdir
    have small : ‖y - x‖ ≤ (price 407)⁻¹ :=
      (cap_hint hdir).1.trans (by cases a.d.tier <;> tfast)
    exact ⟨((polo (hs hx)).shift_garb hc small).trans rel,
      ((polo (hs hy)).frame hc).tilt.trans (((polo (hs hx)).frame hc).tilt).symm⟩
  · intro x hx
    exact eq.symm ▸ ((polo (hs hx)).frame hc).toTilt.more a.price_base

end

section
variable [Material.Farm]

omit [Params] [HarmonicTransfer.FarApart] in
lemma ground_O : landO ⊆ yard 8 := yard_mono (by norm_num)

lemma plaza_O [YardLaws] (era : yard 8 ⊆ d.era) : Plaza d landO :=
  ⟨ground_O.trans era, fun _ hx _ hy => YardLaws.stable hx
    (((cap_means _).mp hy).1.trans (by cases d.tier <;> tfast))⟩

variable [Badge] [Lamp]

omit [HarmonicTransfer.FarApart] in
lemma ground_I : landI ⊆ yard 8 := fun _ hx => (Glow.shore hx).1

theorem dress_I [PolarPhase.Kit] [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds] [Badged]
    (h : a.Timed) (ht : a.tier ≠ .K) (era : yard 8 ⊆ a.d.era) :
    a.Box landI frameI ∧
    Watch (fastRun a.d landI) bars (fun p => frameI p.2) a.posted := by
  have bright := Lamp.gloss Badged.stationP
  exact dress h ht ⟨ground_I.trans era, fun _ hx _ hy => bright.stable hx (broad_of_cap hy)⟩
    ground_I (by simp)

end

/-! ### Through pose caps -/

namespace Almanac

omit [HarmonicTransfer.FarApart] in
theorem Timed.lens_cone (h : a.Timed) {t} (ht : t ∈ scan)
    {p u} (hp : 0 < p) (margin : p * price 300 ≤ a.tag)
    (hu : price 300 * a.d.tier.H⁻¹ ≤ u) :
    lens a.d ⊆ Geo.cone 1 (Ports.reach t / p) u := by
  intro v hv
  have a0 : 0 < a.tag :=
    (mul_pos hp (Real.exp_pos _)).trans_le margin
  refine ⟨hv.1.trans ((le_div_iff₀ hp).mpr ?_), hv.2.trans hu, ?_⟩
  · rw [mul_comm _ p, ← mul_assoc, mul_comm (p * _)]
    exact (mul_le_mul_of_nonneg_left margin (inv_nonneg.mpr (by
      unfold rateH; cases a.d.tier <;> exact (Real.exp_pos _).le))).trans
        ((le_div_iff₀ a0).mp (h.for_scan _ ht))
  · rw [one_pow, div_one]
    exact (norm_le_pi_norm _ _).trans (hv.2.trans hu)

lemma Timed.cap_box (h : a.Timed) {u} (hu : a.d.tier.H⁻¹ ≤ u)
    (hm : a.d.tier.payZ⁻¹ * a.short ^ 3 ≤ u)
    {x v} (hv : v ∈ (lot a.d S).dir x) {t} (ht : t ∈ a.c.U') :
    v ∈ Geo.box (a.shallow t) u := by
  have range := h.part.range ht
  have pos := zero_lt_one.trans_le range.1
  refine ⟨(cap_hint hv).1.trans hu, (le_div_iff₀ (by positivity)).mpr (le_trans ?_ hm)⟩
  exact mul_le_mul (cap_hint hv).2 (pow_le_pow_left₀ pos.le range.2 _) (by positivity)
    ((norm_nonneg _).trans (cap_hint hv).2)

end Almanac

end

/-! ## Beacon run in E -/

namespace Baseline

open ReferenceMotion (Plate)

wvariable TimeStamps Plate JoinedLayer.Page

abbrev program := bookE cargoE

abbrev long := line program.d.Y

abbrev short (x : AsymptoticVector3) : Path := fun t => Plate.pose shortE (t, x)

lemma timed : program.Timed := TimeStamps.e

wvariable Plate.Receipt HarmonicTransfer.FarApart Lamp

section
wvariable ShortGates

lemma sight : program.visits (lot program.d landI) short := by
  have lic : shortE ≤ t1.m := ShortGates.nearE.lt.le
  refine timed.station (fee := Source.base.fee) (y := 1) (contrast := Source.base.contrast)
    (by tfast) (by tfast) (by change _ ≤ price 306.6; tfast) (by tfast)
    (fun x hx => Plate.Receipt.receipt lic x (ground_I hx) program.postcard Subset.rfl
      (fun _ _ _ hw => (Almanac.postcard_reach hw (by tfast)).le))
    ((Plate.Receipt.pose_reg lic).mono
      (prod_mono Subset.rfl (ground_I.trans yard8_band))).ni
    (fun t ht => Plate.Receipt.filed lic t ht _ ground_I (fun x _ v hv =>
      timed.cap_box (by tfast)
        (by change (price 409)⁻¹ * _ ≤ _; tfast) hv ht)) ?_
  intro x hx w _ hw t ht
  exact Plate.Receipt.neighbors lic t ht x (ground_I hx) w
    (timed.cap_box (by tfast)
      (by change (price 409)⁻¹ * _ ≤ _; tfast) hw ht)

end

wvariable GridOK Plate.Turns

lemma spot (good : (fastRun program.d landI).Good) :
    Watch (fastRun program.d landI) bars (fun p => long p.2 p.1) program.posted := by
  have day : scan ⊆ (LaunchDepth.Track.screen t1) nodeN := timed.in_long
  have depth : ∀ t ∈ scan, d₁ nodeN t = 1 := fun _ ht => timed.scan_depth ht
  have lic := GridOK.n.lt.le
  have tag : Plate.tag ≤ program.posted := by change _ ≤ price 306.6; tfast
  have incl : ∀ t ∈ scan, lens program.d ⊆ ReferenceMotion.cone t 1 :=
    fun _ ht => timed.lens_cone ht (by tfast) (by change _ ≤ price 306.6; tfast) (by tfast)
  have beam : Shiny program.d landI (Plate.pose nodeN) program.posted := by
    refine ⟨(Plate.Receipt.pose_reg lic).mono
      (prod_mono day (ground_I.trans yard8_band)), ?_, ?_⟩
    · intro t ht x hx
      have h := Plate.Receipt.jet lic t (day ht) x (ground_I hx)
      rw [depth _ ht, one_pow, mul_one] at h
      exact (h.mono_set (incl _ ht)).mono tag
    · intro t ht x hx i
      have h := Plate.Receipt.watch lic t (day ht) (depth t ht) x (ground_I hx) i
      exact (h.mono_set (incl _ ht)).mono tag
  have watch := beam.watch (le_trans (by tfast) tag) good
  have eq : EqOn (fun p => long p.2 p.1) (Plate.pose nodeN) (scan ×ˢ landI) :=
    fun _ hp => Noon.plate lic (day hp.1) (ground_I hp.2)
  exact ⟨watch.bill.congr eq, fun v hv => (watch.space v hv).congr fun _ hz =>
    MovingDomain.dirDerivWithin_congr (eq.eventuallyEq_of_mem (good.ok.open_dom.mem_nhds hz)) _⟩

variable [PolarPhase.Kit]
wvariable Badged CoupledStages.HasStageBounds Plate.SpinLaw ThruAgreement ShortGates

lemma agenda :
    program.Duo landI frameI long short ∧ program.Beam (fastRun program.d landI) frameI long := by
  obtain ⟨box, flag⟩ := dress_I timed (by intro h; cases h)
    (fun _ hx => ⟨timed.launch_mem, hx⟩)
  have play x hx := timed.firstClass (box.tilt x hx) (Noon.pre_E cargoE (ground_I hx))
    (by tfast) (by tfast) (by change _ ≤ price 306.6; tfast)
  refine ⟨⟨box, play, sight, ?_⟩, flag, spot (box.fast timed).good⟩
  intro x hx
  refine Almanac.fellow timed ?_ (play x hx).toInitial (sight.runs x hx)
    (n := 127) (ThruAgreement.law x (ground_I hx)) ?_
  · change _ * price 306.6 ≤ _
    tfast
  · rw [Plate.SpinLaw.impulse, Plate.spin, dotProduct_smul,
      show O2.spin x = _ from (Carve.axis_I x).symm, GramTriple.ky_d, smul_zero]

wvariable CoupledStages.Assigned MeterLaw

/-- Temporal caps for beacon bias. -/
lemma vintage : WideP := by
  have m := MeterLaw.get timed
  have p x hx := agenda.1.long x hx
  have proto x hx := m.proto rfl (p x hx).toInitial (p x hx).deluxe
  constructor <;> simp only [CoupledStages.Assigned.assignment]
  · intro x hx
    exact (TimeStamps.duo (m.measured (p x hx).toInitial)).2 x
  · intro x hx t ht w hw
    exact (proto x hx t ht w hw).glass
  · intro x hx b hb t ht w hw
    exact (proto x hx t ht w hw).thirsty _
      (((Lamp.menuI 0).fees b hb x (ground_I hx)).1.2.trans (by tfast))

wvariable MeasureP

theorem stamped : StampI (CoupledStages.desk .duo) := by
  have g := MeasureP.e
  rw [CoupledStages.Assigned.assignment] at g ⊢
  exact Almanac.beacon agenda.1 timed (fun _ h => (TimeStamps.duo h).1)
    ground_I (fun x hx => (g x hx).calendar) agenda.2

end Baseline

/-! ## P: opening, beacon, ordinary land -/

namespace Return

open Playbill.GhostID
open Geo.Ghost (path)

wvariable TimeStamps Playbill.GhostID

lemma timed : registerP.Timed := TimeStamps.p

omit [WindingPlacement.Interlude] [Badge] [TimeStamps] in
lemma tier : registerP.tier ≠ .K := by intro h; cases h

lemma era : yard 8 ⊆ registerP.d.era := fun _ hx => ⟨timed.launch_mem, hx⟩

abbrev short := path shortP 0
abbrev long := path nodeStar 0

section

/-! ### Short receipts and opening -/

wvariable Playbill.Opened Playbill.Semiplay

/-- Use the ghost yaw receipts through section. -/
abbrev label (i : ℕ) := Playbill.seat (price 431) Playbill.ghost i

omit [Act] [Encore] [WindingPlacement.Interlude]
  [BufferedCylinder.Appointment] [Badge] [TimeStamps] in
lemma seating {i} (hi : i ≤ nodeN) : (label i).OK ∧
    MovingDomain.HasLineExtensionBound (label i) (Geo.reel (g.y 0 i)) := by
  have view := Playbill.Semiplay.ghost Playbill.Opened.ghost
  have ok := view.seat_ok hi
  have joint := view.sectionFiled hi 0
  have frame := frame_hasLineExtensionBound ok.sheet joint
  have next := frame_hasLineExtensionBound ok.sheet (joint.cd ok.sheet (1, 0))
  exact ⟨ok, (frame.loan.prod next.loan).filed⟩

wvariable ShortGates HarmonicTransfer.FarApart

variable {S : Set AsymptoticVector3}

lemma filed (hs : S ⊆ yard 8) :
    MovingDomain.HasLineExtensionBound (Run.sheet ⟨registerP.postcard, lot registerP.d S⟩)
      (fun p => short p.2 p.1) := by
  obtain ⟨ok, both⟩ := seating ShortGates.p_n.le
  refine both.restrict ⟨prod_mono Subset.rfl hs, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ v (⟨h, h₀⟩ | ⟨h, hv⟩)
  · exact .inl ⟨h, (show v.1 = 0 from h₀) ▸ ok.clock.zero ht⟩
  refine .inr ⟨h, ?_⟩
  let d := registerP.shallow t
  have lb : 1 ≤ d := (timed.part.range ht).1
  have pos := zero_lt_one.trans_le lb
  change ‖cap (price 431) (price 431 * d ^ 3) _‖ < 1
  rw [cap_lt (by tfast) (le_mul_of_one_le_right (by tfast) (one_le_pow₀ lb)),
    mul_inv, ← div_eq_mul_inv]
  have box := timed.cap_box (u := (price 433)⁻¹) (by tfast)
    (by change (price 440)⁻¹ * _ ≤ _; tfast) hv ht
  exact ⟨box.1.trans_lt (by tfast), box.2.trans_lt
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < d ^ 3)).mpr (by tfast))⟩

wvariable Geo.Ghost.Invoices

lemma shutter (hs : S ⊆ yard 8) : Early (lot registerP.d S) := by
  have lic := ShortGates.p_n.le
  have tk : Geo.Ghost.Ticket shortP registerP.postcard :=
    ⟨Subset.rfl, fun _ _ _ hw => (Almanac.postcard_reach hw (by tfast)).le⟩
  have seed := Geo.Ghost.Invoices.path lic tk 0
  exact ⟨(fun _ hx => seed _ (hs hx)), filed hs, fun x hx y hy hv t ht =>
    Geo.Ghost.Invoices.near lic 0 t ht x (hs hx) y (hs hy)
      (timed.cap_box (by tfast) (by change (price 440)⁻¹ * _ ≤ _; tfast) hv ht)⟩

variable [PolarPhase.Kit]
wvariable CoupledStages.HasStageBounds RP.Assigned YardLaws

/-- Open the door for clearance on ordinary land in P. -/
lemma welcome : Foyer := by
  have d : RP.desk = registerP.d := RP.Assigned.assignment
  have plaza := plaza_O era
  refine ⟨timed, d, ?_, ground_O, d.symm ▸ plaza, ?_, ?_⟩
  · rw [d]; rfl
  · intro i
    unfold foyer; rw [d]
    exact (dress timed tier plaza ground_O (Carve.norm_index i)).1.ordinary timed (by
      intro h; cases h)
  · unfold lotO; rw [d]; exact shutter ground_O

end

/-! ### Beacon

Read the static spin through the zero-offset section.
At scan it vanishes by the premium.
-/

section

wvariable Geo.Ghost.Premium GridOK Lamp HarmonicTransfer.FarApart

omit [TimeStamps] [WindingPlacement.Interlude] [BufferedCylinder.Signal] in
lemma ferrule {t x} (ht : t ∈ scan) (hx : x ∈ landI) :
    Geo.Ferrule 330.1 (g.y 0 nodeStar) t x :=
  Geo.Ghost.Premium.ferrule GridOK.star_n.le _ t
    (Watch.scan_exposed ht) x (Glow.shore hx)

wvariable Playbill.Opened

section
wvariable Playbill.Semiplay

lemma spot :
    Shiny registerP.d landI (Geo.reel (g.y 0 nodeStar)) registerP.posted := by
  have lic := GridOK.star_n.le
  obtain ⟨ok, both⟩ := seating lic
  have day : scan ⊆ (LaunchDepth.Track.screen t1) nodeStar := timed.scan_active.trans timed.in_long
  refine ⟨(both.reg ok.sheet).mono (prod_mono day ground_I), ?_, ?_⟩
  · intro t ht x hx
    have h := (Geo.Ghost.Premium.price.slice lic 0 t (day ht)).frame x (ground_I hx)
    rw [show d₁ nodeStar t = 1 from timed.scan_depth ht] at h
    simp only [Geo.Fees.bar₂_one] at h
    exact (h.mono_set (timed.lens_cone ht (by tfast)
      (by change _ ≤ price 330.2; tfast) (by tfast))).mono
        (by change _ ≤ price 331; tfast)
  · intro t ht x hx i
    exact ((ferrule ht hx).first i).mono_set (timed.lens_cone ht
      (by tfast) (by change _ ≤ price 330.2; tfast) (by tfast))

end

wvariable Playbill.Playback GhostAgreement

lemma turn {x} (hx : x ∈ landI) :
    Agreement pairP.comparison 128 0
      (fun t => (long x t).1) (fun t => (short x t).1) := by
  have zero := (ferrule Watch.scan_a hx).blank
  have v := ground_I hx
  have day := timed.in_long (timed.scan_active Watch.scan_a)
  have spin := Carve.axis_spin (Playbill.Playback.quill Playbill.Opened.ghost)
    GridOK.star_n.le day v
  rw [← spin.symm.trans zero]
  simp only [Playbill.Show.spin, sub_self]
  exact GhostAgreement.law Playbill.Opened.ghost 0 x v

variable [PolarPhase.Kit]
wvariable Playbill.Semiplay Geo.Ghost.Invoices CoupledStages.HasStageBounds MeasureP RP.Assigned
wvariable MeterLaw Badged ShortGates

lemma stamped : StampI RP.desk := by
  have d : RP.desk = registerP.d := RP.Assigned.assignment
  have glow := MeasureP.p
  rw [d] at glow ⊢
  obtain ⟨box, flag⟩ := dress_I timed tier era
  refine Almanac.beacon (P₂ := short) ?_ timed (fun _ h => (TimeStamps.strip h).1)
    ground_I (fun x hx => (glow x hx).calendar)
    ⟨flag, spot.watch ((by tfast : 0 ≤ price 300).trans registerP.price_base) (box.fast timed).good⟩
  have tk : Geo.Ghost.Ticket nodeStar registerP.silk :=
    ⟨Subset.rfl, fun _ ht _ hw => timed.silk_reach ht hw⟩
  have throne x hx := timed.firstClass (box.tilt x hx)
    (Geo.Ghost.Invoices.path GridOK.star_n.le tk 0 x (ground_I hx))
    (by tfast) (by tfast) (by change _ ≤ price 331; tfast)
  have visit : registerP.visits (lot registerP.d landI) short := by
    have v := shutter ground_I
    exact timed.station (by tfast) (by tfast) (by change _ ≤ price 331; tfast) (by tfast)
      v.seed v.filed.ni
      (fun _ ht => v.filed.comp (Run.atTime _ ht)) v.shift
  refine ⟨box, throne, visit, ?_⟩
  intro x hx
  exact Almanac.fellow timed (by change _ * price 331 ≤ _; tfast) (throne x hx).toInitial
    (visit.runs x hx) (n := 127) (turn hx) (by rw [dotProduct_zero])

end

/-! ### Ordinary: the stage after clearance -/

variable [PolarPhase.Kit]
wvariable Foyer Guests MeterLaw CoupledStages.Calendar
  HarmonicTransfer.FarApart Lamp CoupledStages.HasStageBounds

/-- Fill the remaining ordinary clauses of StampsP. -/
lemma fill (e : StampI (CoupledStages.desk .duo)) (p : StampI RP.desk) : StampsP := by
  obtain ⟨P, h⟩ := Guests.short
  unfold foyer lotO at h
  rw [Foyer.desk] at h
  have session i := (h i).1
  have hall i := (session i).hall timed (h i).2
  have trough i x hx := (TimeStamps.strip ((hall i).measured x hx)).2
  refine ⟨e, p, Foyer.plaza,
    ⟨?_, Guests.first, Guests.next, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  · unfold pierO seatO
    rw [Foyer.desk]
    intro i
    refine Almanac.ordinary timed (by intro h; cases h) (hall i) ?_
      (fun x hx => (trough i x hx).stamp)
    exact fun _ hb =>
      (Broad.menu (Lamp.menuO 0) ground_O (by tfast) hb).mono (by
        change _ ≤ price 354; tfast)
  · unfold pierO fanO seatO
    rw [Foyer.desk]
    exact (MeterLaw.get timed).fan session fun _ hx _ _ hn =>
      le_trans (by change (price 331)⁻¹ ≤ _; tfast) (fan_O (ground_O hx) hn)
  · unfold pierO seatO
    rw [Foyer.desk]
    exact fun i x hx => (trough i x hx).reaches

end Return

end

/-! ## Assembly -/

open HarmonicTransfer
open ReferenceMotion (Plate)

public theorem welcome [PolarPhase.Kit] :
    WStep (FarApart YardLaws ShortGates RP.Assigned CoupledStages.HasStageBounds Playbill.Opened
      Playbill.Semiplay Geo.Ghost.Invoices TimeStamps)
      (: Foyer) := by
  filter_upwards with p
  intros
  exact Return.welcome

public theorem applause [PolarPhase.Kit] :
    WStep (FarApart GridOK ShortGates Badged Lamp CoupledStages.Assigned RP.Assigned
      Plate.Turns Plate.SpinLaw Plate.Receipt
      Playbill.Opened Playbill.Playback Playbill.Semiplay
      Geo.Ghost.Invoices Geo.Ghost.Premium
      ThruAgreement GhostAgreement
      MeasureP CoupledStages.HasStageBounds TimeStamps Foyer Guests MeterLaw)
      (WideP : StampsP) := by
  filter_upwards with p
  intros
  exact ⟨Baseline.vintage, Return.fill Baseline.stamped Return.stamped⟩

end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
