module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Hotel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Screen
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Spill.Day

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

open ReferenceMotion (Days)
open BufferedCylinder (Signal)

-- Arguments are in a common setting.

variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart GridOK Depth₁ ReferenceMotion.Days Accepted Hotel Booking

abbrev Y := incumbent.Y
abbrev F (σ : Pitch) := MovingDomain.frame (Y σ)
abbrev F' (σ : Pitch) := MovingDomain.frame (MovingDomain.dot (Y σ))
abbrev curl (σ : Pitch) := MovingDomain.curlY (Y σ) (MovingDomain.dot (Y σ))

section

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Repinning.Base] [Accepted] [Booking]

lemma ready : lodge.Ready Y Signal.shutter slim := Hotel.ready le_rfl

lemma ok : lodge.clock.OK := ready.record.ledger.clock

lemma move (σ) : MovingDomain.Move lodge.S (Y σ) := ready.move σ

end

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [Hotel] [Booking] in
lemma legacy (σ) : LegacyAt (Y σ) := Accepted.legacy.each σ

/-! ## Dates -/

abbrev start := t1.launch
abbrev gate := t1.gate nodeJ

variable {t : 𝓡}

omit [FarApart] [Depth₁] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma start_mem : start ∈ J := by
  have c := Days.card (Nat.zero_le _)
  unfold start
  exact GridOK.timed₁.laws.start_zero ▸ c.stage_subset c.launch_stage

omit [FarApart] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma node : nodeJ ≤ t1.m := GridOK.j.lt.le

omit [FarApart] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma early : start < gate := GridOK.timed₁.laws.launch_lt node

section

omit [FarApart] [Depth₁] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
    [Repinning.Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
    [RP.BannerID] [Accepted] [Hotel] [Booking]

lemma anchor : gate ∈ dock := (Days.card node).common_gate

lemma after_gate (h : t ∈ J) (ht : gate ≤ t) : t ∈ dock :=
  (Days.card node).common_after h.1 ht

lemma early_of (h : t ∈ J) (ht : t ∉ dock) : t < gate :=
  lt_of_not_ge fun e => ht (after_gate h e)

lemma sub : dock ⊆ J :=
  (Days.nest (Nat.zero_le _) node).trans (Days.card (Nat.zero_le _)).common_subset

end

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm]
    [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline]
    [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma ord : dock.OrdConnected :=
  Ports.hours_ord.inter (LaunchDepth.Track.ord_suffixBand t1 _)

omit [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base] [Accepted]
    [Booking] in
lemma air_ok : air.OK := by
  refine ready.dial.clock.restrict (Days.card node).common_open inter_subset_left
    (fun {t s} ht hs => ⟨ready.dial.same_hours ht.1 hs, ?_⟩)
  exact mem_thicken_of_close ht.2
    (lt_of_le_of_lt hs ((ready.dial.span_small ht.1).trans (by tfast)))

-- State with the dial span directly, to cross between restricted clocks
-- without expensive defeq comparisons of restrictions.
omit [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base] [Accepted]
    [Booking] in
lemma dock_mem {s : 𝓡} (ht : t ∈ dock) (hs : ‖s - t‖ ≤ RP.D.span t) : s ∈ dock :=
  air_ok.mem ht hs

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Repinning.Base] [Accepted] [Booking] in
lemma span (ht : t ∈ J) : RP.D.span t ≤ 1 :=
  (ready.dial.span_small ht.1).le.trans Ports.sharpMargin_lt_one.le

/-! ## Depth -/

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days]
    [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline]
    [Accepted] [Hotel] in
lemma one (t) : 1 ≤ depthProfile t := Booking.one t

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days]
    [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline]
    [Accepted] [Hotel] in
lemma pos (t) : 0 < depthProfile t := one_pos.trans_le (one t)

omit [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma depth (ht : t ∈ dock) : depthProfile t ≤ rate 358 :=
  (Depth₁.line.suffixBand (Nat.zero_le _) node ht.2).trans
    (GridOK.j.hi.trans (by tfast))

abbrev cheap := rate 454.99

omit [JoinedLayer.Page] [Days] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
    [Repinning.Base] [Return.Baseline] [Accepted] [Hotel] in
lemma fine (ht : t ∈ dock) : band t ≤ cheap := by
  trop [one t, depth ht]

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Accepted] [Hotel] in
lemma band_ge (t) : H ≤ band t := by
  trop [one t]

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]
    [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma low_le : RP.low ≤ slim := by tfast

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]
    [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma H_low : H ≤ RP.low := by tfast

/-! ## Ledgers -/

abbrev book := lodge.book

/-- Keep the ledger, just apply it over the dock. -/
abbrev part (Z) := (book Z).restrict (RP.space dock)

wvariable Playbill.Theatre
variable {Z V A : ℝ}

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [Hotel] [Booking]
    [Playbill.Theatre] in
lemma angle (i) : RP.banner.da i ≠ 0 :=
  norm_pos_iff.mp ((Accepted.warrant.yaw i).symm ▸ Real.exp_pos _)

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] in
lemma book_ok (hz : H ≤ Z) : (book Z).OK :=
  Playbill.Theatre.fixed .Strip 0 (by tfast) hz

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal]
    [Repinning.Base] [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry]
    [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma piece : RP.space dock ⊆ lodge.S := prod_mono sub subset_rfl

omit [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days] [Hotel] [Booking] in
lemma turn (hz : H ≤ Z) : (Ledger.turn (book Z) RP.banner.da).OK :=
  Ledger.OK.turn (book_ok hz) angle

omit [Depth₁] [Booking] in
lemma part_ok (hz : H ≤ Z) : (Ledger.turn (part Z) RP.banner.da).OK := by
  apply Ledger.OK.turn _ angle
  exact (book_ok hz).restrict piece (fun _ _ hp hq =>
    ⟨dock_mem hp.1 hq.1, ((book_ok hz).mem (piece hp) hq).2⟩)

section

open PolarPhase (KP)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Reel KP E}

omit [FarApart] [Depth₁] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base]
    [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking]
    [Playbill.Theatre]

omit p [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]
    [JoinedLayer.Page] [Days] [Material.Farm] in
lemma Priced.mono {L B} (h : Priced L f A) (ab : A ≤ B) : Priced L f B :=
  ⟨h.tag, h.loan.mono ab⟩

lemma Priced.cut (h : Priced (book Z) f A) : Priced (part Z) f A :=
  ⟨h.tag.mono piece, h.loan.restrict ⟨fun _ hp => piece hp, fun _ => subset_rfl⟩⟩

omit [Encore] [Act] [GridOK] [JoinedLayer.Page] [Days] in
lemma raise (hf : Fresh RP.banner (book Z) f) (hz : H ≤ Z) (hv : Z ≤ V) :
    Fresh RP.banner (book V) f :=
  hf.mono subset_rfl (fun _ _ => subset_rfl) fun _ _ v hva =>
    (cap_mono (Real.exp_pos _) hz hv v).trans_lt hva

end

/-! ## Fields on the dock -/

section

variable {f : Film}

omit [Depth₁] [Booking] in
/-- Extend a price on the dock to any other screen.
For NI use the open collar of quiet. -/
lemma extension_price {U} (sub : U ⊆ Ports.hours)
    (hz : H ≤ Z) (price : Priced (part Z) f A)
    (ok : (Ledger.turn (RP.card U Z) RP.banner.da).OK)
    (quiet : ∀ σ p, p ∈ RP.space U → p.1 ≤ gate → f σ p = 0) :
    Priced (RP.card U Z) f A := by
  have early (t) (ht : t ∈ U) (e : t ∉ dock) : t < gate :=
    lt_of_not_ge fun h => e ((Days.card node).common_after (sub ht) h)
  refine ⟨.of_flick ?_, price.loan.refill (part_ok hz).sheet ok.sheet
    (fun _ _ _ => subset_rfl) ?_
    (fun _ hp e => quiet _ _ hp (early _ hp.1 (fun h => e ⟨h, hp.2⟩)).le)⟩
  · intro t x hp θ a ha
    by_cases ht : t ∈ dock
    · exact price.tag.flick ⟨ht, hp.2⟩ ha
    · exact (quiet _ _ hp (early t hp.1 ht).le).trans (quiet _ _ hp (early t hp.1 ht).le).symm
  · exact niOn_of_pull_cover₂ NearlyInternalOn.id.fst air_ok.openRep (.Iio gate)
      (fun _ hp => or_iff_not_imp_left.mpr (early _ hp.1))
      (price.loan.ni.mono fun _ hp => ⟨hp.2, hp.1.2⟩)
      ((NearlyInternalOn.const 0).congr fun _ hp => quiet _ _ hp.1 (le_of_lt hp.2))

end

/-- A compact quiet field; price tests only over the dock. -/
structure Docked (Z : ℝ) (f : Film) (A : ℝ) : Prop where
  inside (σ) : MovingDomain.Inside lodge.S lodge.K (f σ)
  quiet (σ) : ∀ p ∈ lodge.S, p.1 ≤ gate → f σ p = 0
  price : Priced (part Z) f A

namespace Docked

variable {f : Film}

omit [Depth₁] [Booking]

omit [FarApart] [Encore] [Act] [GridOK] [JoinedLayer.Page] [Days] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [Accepted] [Hotel] [Playbill.Theatre] in
lemma mono (hf : Docked Z f A) {B} (h : A ≤ B) : Docked Z f B :=
  { hf with price := hf.price.mono h }

omit [FarApart] [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base]
    [Return.Baseline] [Playbill.FinalID] [CoupledStages.StageGeometry] [Accepted] [Hotel]
    [Playbill.Theatre] in
lemma off (hf : Docked Z f A) (σ) {p} (hp : p ∈ lodge.S) (ht : p.1 ∉ dock) :
    f σ p = 0 :=
  hf.quiet σ p hp (early_of hp.1 ht).le

section

/-- Through the day. -/
lemma extend (hf : Docked Z f A) (hz : H ≤ Z) :
    Priced (book Z) f A :=
  extension_price inter_subset_left hz hf.price (turn hz) hf.quiet

lemma fresh (hf : Docked Z f A) (hz : H ≤ Z) :
    Fresh RP.banner (book Z) f :=
  (hf.extend hz).fresh

lemma hourly (hf : Docked Z f A) (hz : H ≤ Z)
    (B : 𝓡 → ℝ) (hb : ∀ t ∈ J, 0 ≤ B t) (ha : ∀ t ∈ dock, A ≤ B t)
    (σ) : Hourly (f σ) B := by
  have h := timely_of_lineExtensionBound_roll (hf.extend hz).loan (turn hz) σ
  intro t ht x hx w hw
  by_cases hd : t ∈ dock
  · exact (h (t, x) ⟨ht, hx⟩ w hw).mono (ha _ hd)
  refine LineExtensionBound.of_zero (hb t ht) fun s hs => ?_
  have same := ok.same_slit ht hw hs
  exact hf.off σ ⟨ok.mem ht same, hx⟩ fun hq => hd (dock_mem hq (ok.symm ht same))

end

end Docked

/-! ## Frame prices

Through Z as low as the cheap rate (slightly beyond rate of
the journal, here at shallow depths). No need for the recording
calculus at these rates.
-/

open PolarPhase (KP)

omit p [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK]
    [Depth₁] [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma Priced.transpose {L} {M : Reel KP AsymptoticMatrix3} (h : Priced L M A) :
    Priced L (fun σ p => (M σ p)ᵀ) A :=
  ⟨.of_flick fun _ _ hp _ _ ha => congrArg Matrix.transpose (h.tag.flick hp ha),
    h.loan.transpose⟩

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]
    [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma H_cheap : H ≤ cheap := by tfast

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]
    [JoinedLayer.Page] [Days] [Material.Farm] [LaunchLabels.Address] [ReferenceMotion.Plate]
    [Signal] [Repinning.Base] [Return.Baseline] [Playbill.FinalID]
    [CoupledStages.StageGeometry] [RP.BannerID] [Accepted] [Hotel] [Booking] [Playbill.Theatre] in
lemma cheap_low : cheap ≤ RP.low := by tfast

lemma assembled {M : Reel KP AsymptoticMatrix3} (hz : cheap ≤ Z)
    (hf : Fresh RP.banner journal M)
    (hp : ∀ σ i, Hourly (fun p => (M σ p).col i)
      (fun t => rate 364 * lengthOf i t)) :
    Priced (part Z) M (rate 365) := by
  have cut : Fresh RP.banner (part Z) M :=
    hf.mono piece (fun _ _ => subset_rfl) (fun _ hq v hv =>
      (cap_mono (Real.exp_pos _) (band_ge _) ((fine hq.1).trans hz) v).trans_lt hv)
  have pos : 0 ≤ rate 365 := (Real.exp_pos _).le
  refine ⟨cut.tag, cut.improve (part_ok (H_cheap.trans hz)) pos ?_⟩
  rintro σ ⟨t, x⟩ ⟨ht, hx⟩ w hw
  have h (i) : Fare (fun s => (M σ (t + s * w, x)).col i) (rate 365) :=
    (hp σ i _ (sub ht) x hx w hw).mono (by
      unfold lengthOf
      split <;> trop [one t, depth ht])
  exact (LineExtensionBound.pi pos h).matrix_of.transpose

lemma cheap_F (hz : cheap ≤ Z) : Priced (part Z) F (rate 365) :=
  assembled hz Hotel.frame (fun σ => (legacy σ).adj)

lemma cheap_F' (hz : cheap ≤ Z) : Priced (part Z) F' (rate 365) :=
  assembled hz Hotel.rate (fun σ => (legacy σ).adjVel)

lemma cheap_inv (hz : cheap ≤ Z) :
    Priced (part Z) (fun σ p => (F σ p)⁻¹) (rate 366) := by
  have h := cheap_F hz
  refine ⟨.of_flick (fun _ _ hp _ _ ha => congrArg Inv.inv (h.tag.flick hp ha)),
    (h.loan.adjugate.mono (by tfast)).congr ?_⟩
  intro q hq
  unfold roll F
  simp [Matrix.inv_def, (move _).vol _ (piece hq)]

/-! ## Changes of coordinates -/

omit [FarApart] [Encore] [Act] [GridOK] [Depth₁] [JoinedLayer.Page] [Days]
    [LaunchLabels.Address] [ReferenceMotion.Plate] [Signal] [Repinning.Base] [Return.Baseline]
    [Playbill.FinalID] [CoupledStages.StageGeometry] [Accepted] [Hotel] [Booking]
    [Playbill.Theatre] in
lemma Docked.mat {f : Film} {M : Reel KP AsymptoticMatrix3} {C}
    (hf : Docked Z f A) (h : Priced (part Z) M C) :
    Docked Z (fun σ p => M σ p *ᵥ f σ p) (C * A) where
  inside σ p hp ne := hf.inside σ hp (fun e => ne (by simp [e]))
  quiet σ p hp ht := by rw [hf.quiet σ p hp ht, Matrix.mulVec_zero]
  price :=
    ⟨.of_flick (fun _ _ hp _ _ ha =>
        congrArg₂ Matrix.mulVec (h.tag.flick hp ha) (hf.price.tag.flick hp ha)),
      h.loan.mulVec hf.price.loan⟩

/-! ## Bookkeeping on the whole day -/

/-- Any one piece of the solution being assembled. Combine by
ordinary addition; use the final price throughout. -/
structure Piece (Z : ℝ) (v h f : Film) (l : Bud) : Prop where
  fresh : Fresh RP.banner (book Z) v
  price (σ) : Hourly (v σ) (fun t => pour / depthProfile t)
  delta (σ) : MovingDomain.Delta lodge.S lodge.K (Y σ) (v σ) (h σ) (f σ)
  begins (σ) : MovingDomain.Starts lodge.S (Y σ) (v σ) start (l σ)

abbrev bill (v : Film) := Repinning.emit (RP.fade (Y 0) (v 0))

/-- Allowance forwarded from Picard to the split. -/
abbrev balance := (rate 488.4)⁻¹

/-- Allowance after the split. -/
abbrev lowCost := (rate 488)⁻¹

/-! ## Low spill (delivered by the RP purchase) -/

open Repinning

abbrev incident (x : Pack) : Film := fun σ => greedy (Y σ) x
abbrev rise (π : Mint) : Bud := fun σ => vertical (π σ)

/-- Whole-day lift for a late compact forcing at the low vertical rate.
This also prescribes repinning and bill. In the spigot assembly
this bill will carry, in particular, a charge from the Picard
phase. See `Day.Tangent` for implementation; this rate is low enough
to be admissible as P input. -/
class Bought : Prop where
  low {Z g q} : slim ≤ Z → Docked RP.low g lowCost → Fee RP.D q Tier.P.repin 1 1 →
    ∃ v π x, Piece Z v (incident x) g (rise π) ∧
      Note π pour ∧ x.r = q.r ∧ Fee RP.D x Tier.P.repin pour Tier.P.diagnose ∧
      Redeems RP.D x (bill v + q.bill)

end PressureFeedback.VorticityClearance.Spill.Day

end

end OAI.MathematicalPhysics.NavierStokes
