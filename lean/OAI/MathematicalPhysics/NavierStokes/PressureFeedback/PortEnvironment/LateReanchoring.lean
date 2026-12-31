module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.ReceiptProof
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Bearing.SymbolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Post
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch.LateAperturesAndDepthGauges

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## The K sky and ribbons

We take a sky system as input with its Sun (heavy color), each
optional Moon (purely temporal dwell color), and Sun Awakening for
the motion. We can supply Awakening for each Moon: the Moon period
lies in the deep region, so `dawn` gives us cheap Catch rates.
Then using `ReceiptProof` build the day geometry and epoch colors.
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [GridOK]

open Launch

variable [WindingPlacement.Interlude]
variable [FarApart] [BufferedCylinder.Dates] [Calendar]
variable [Material.Farm] [LaunchLabels.Address]
variable [ReferenceMotion.Plate] [Repinning.Base] [BufferedCylinder.Appointment]
variable {Y : StressInverse.Vec} {ψ x} (h : Bearing.K Y ψ x)
include h

lemma Bearing.K.lunar [Depth₁] [Depth₂] [Routes]
    {c} (m : Era.Moon c) : Awake (Era.moon c) Y := by
  have box {t} (ht : t ∈ c.period) :
      t ∈ Launch.K.clock.dom ∧ MovingDomain.fibre Launch.K.domain t = Era.yardD := by
    have e := era_lot (m.start.ge.trans ht.1) (ht.2.trans m.stop.le)
    exact ⟨e.1, e.2.1⟩
  refine Lunar.awake (S := Launch.K.domain) (r := Era.low) (B := Real.exp (-p.S 208))
    (P := Real.exp (p.S 208.6)) ⟨rfl, m.dwell, by tfast, (Real.exp_pos _).le,
      by tfast, fun _ hp => (box hp.1).2.ge hp.2,
      h.law.move.isOpen, h.law.move.reg, fun t ht => h.dawn t (box ht).1 ?_⟩
  have le : t ≤ t1.gate nodeQ := ht.2.trans (m.stop.le.trans Era.map.pier.1.le)
  have act : t ≤ Launch.K.activate :=
    le.trans (GridOK.timed₁.laws.gate_lt GridOK.q_act GridOK.actQ.lt.le).le
  exact le_trans (by tfast) (floor_K (act.trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) StressInverse.tick_pos.le))))

variable [BufferedCylinder.Signal] [YardLaws]

variable [Routes] [Depth₁] [Depth₂] [EpochAPI]

lemma ribbon_K {sun moon}
    (hs : Era.Sun sun) (hwa : Awake (Era.sun sun) Y) (hm : ∀ c ∈ moon, Era.Moon c) :
    (K.desk (cargoK Y ψ sun moon)).Ribbon := by
  let c := cargoK Y ψ sun moon
  let d := K.desk c
  have map : K.SkyMap c :=
    (ite_eq_left rfl).mpr ⟨_, _, hs, hm, rfl⟩
  have awake : ∀ k ∈ d.stars, Awake k Y := by
    rintro _ (rfl | ⟨c, hc, rfl⟩)
    · exact hwa
    · exact h.lunar (hm _ hc)
  have recpt := h.receipt
  have g : Real.exp (p.B 356) ≤ StressInverse.Tier.K.G := by tfast
  have q : Real.exp (p.B 811.8) ^ 2 ≤ StressInverse.Tier.K.resolution := by tfast
  have l := recpt.lips g
  have glob := recpt.ribbon g q
  have sub : d.eraLedger.sheet.Sub d.L.sheet :=
    ⟨fun _ hp => (K.increase hp.1 left_mem_uIcc).1 hp.2, fun _ => Subset.rfl⟩
  exact {
    move := h.law.move
    geometry := fun t _ =>
      ⟨glob.position.day t, glob.velocity.day t, glob.accel.day t, glob.grad.day t,
        glob.dotGrad.day t, glob.curl.day t, glob.jac.day t, glob.inv.day t,
        fun _ _ _ ha hb => glob.slip ha.1 hb.1⟩
    inside := ink h.law
    lips := fun t _ => ⟨l.nonneg, fun _ _ _ ha hb => l.fare ha.1 hb.1⟩
    awake := awake
    skew := fun k hk =>
      season map.epoch h.law sub.dom
        (glob.position.filed.restrict sub) (glob.curl.filed.restrict sub)
        hk (awake k hk).lit
    tallP := fun e => by cases e
  }

end

/-!
## Fastening the late frame

Work with any clock on which we have a Charge at broad widths and
pointwise anchor-frame bound (`lock`), plus both boxes. We get:

* cheap prices on the reanchored frame and its inverse;
* Lips (chord bounds through temporal widths) for prongs
  (horizontal columns) and their time derivatives.

As in `ReceiptProof`, the temporal prices are tested at strictly
larger widths, label fixed; here they concern a frame applied to a
time-independent basis, so we can use Catch's sharp frame prices
and then algebra.
-/

namespace Bearing

variable [Scale] [p : Params]

local notation "ST" => 𝓡 × AsymptoticVector3
variable [Material.Farm]

/-- Day-funding certificate on an entire clock of late times. -/
structure Fasten (c : MovingDomain.Clock) (Y : ST → AsymptoticVector3)
    (ψ : AsymptoticVector3 → AsymptoticVector3) (r : 𝓡 → ℝ)
    (P C : ℝ) : Prop extends Charge (book c) Y r P C where
  fee : P ≤ late
  box : Box ψ
  reverse : Box (undo ψ)
  lock : ∀ q ∈ (book c).dom, ‖anchored Y ψ q‖ ≤ late
  change : ∀ t ∈ c.dom, IsChange (yard 8) (MovingDomain.freeze Y t)

/-- Temporal jets at the Catch widths. -/
def Wind (c : MovingDomain.Clock) (r : 𝓡 → ℝ) (A : ST → AsymptoticMatrix3) (G : ℝ) :=
  ∀ q ∈ (book c).dom, JetBound {w | ‖w‖ ≤ r q.1} (fun s => A (s, q.2)) q.1 G

namespace Fasten

variable {c : MovingDomain.Clock} {Y : ST → AsymptoticVector3}
  {ψ : AsymptoticVector3 → AsymptoticVector3} {r P C}
variable (h : Fasten c Y ψ r P C)
include h

local notation "F" => anchored Y ψ
local notation "F'" => anchored (MovingDomain.dot Y) ψ

lemma wind : Wind c r F late :=
  fun q hq => (Geo.Catch.frame_mul (q := q) (h.catchJets _ hq.1) hq (h.det _ hq)
    (basis ψ q.2)).mono (h.lock _ hq)

lemma shear {q} (hq : q ∈ (book c).dom) :
    F' q = Geo.strain Y q * F q := by
  unfold Geo.strain anchored
  rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (by simp [h.det _ hq])]

open Filter

lemma wind' : Wind c r F' (P * late) :=
  fun q hq => (((h.catchJets _ hq.1).grad _ hq).matMul (h.wind q hq)).congr <|
    eventually_of_mem (h.ok.clock.openRep.isOpen.mem_nhds hq.1) (fun _ hs => h.shear ⟨hs, hq.2⟩)

variable [FarApart] [YardLaws]

lemma locked : MovingDomain.LineExtensionBound (book c) F late :=
  h.toCharge.earn ((h.toCharge.jac.matMul
    (h.box.basis_hasLineExtensionBound.loan.comp (from_broad c))).filed) warm.le h.wind

lemma locked' : MovingDomain.LineExtensionBound (book c) F' (P * late) :=
  (h.toCharge.grad.matMul h.locked).congr (fun _ => h.shear)

lemma unlocked : MovingDomain.LineExtensionBound (book c) (fun q => (F q)⁻¹) (late ^ 2) := by
  have k := (h.box.density_price.comp (from_broad c)).smul h.locked.adjugate
  rw [one_mul] at k
  refine k.congr fun q hq => ?_
  rw [Matrix.inv_def]
  simp [anchored, Matrix.det_mul, Matrix.det_nonsing_inv, h.det q hq]

lemma prong_dot {q} (hq : q ∈ (book c).dom) (i) :
    MovingDomain.dot (prong ψ Y i) q = prong ψ (MovingDomain.dot Y) i q := by
  have n := h.ok.open_dom.mem_nhds hq
  have a := h.reg.regAt n
  let v := fun q : ST => axis ψ i q.2
  have b : RegularAt v q :=
    (((h.box.basis_hasLineExtensionBound.loan.comp (from_broad c)).mulVec
      (.const _ _)).reg h.ok.sheet).regAt n
  have z : dirDerivWithin univ (1, 0) v q = 0 :=
    (b.dirDerivWithin_left (x := q.1) (y := q.2) 1).symm.trans (dirDerivWithin_const (v q) 1)
  have e (f) : prong ψ f i = (fun q => MovingDomain.frame f q *ᵥ v q) :=
    funext fun _ => (Matrix.mulVec_mulVec ..).symm
  rw [e, e, MovingDomain.dot, a.frame.cdr.dirDerivWithin_mulVec b.cdr, z,
    Matrix.mulVec_zero, add_zero, MovingDomain.dirDerivWithin_frame a]

variable [Geo.CollarTheory]
variable {i : Fin 3}

private lemma stiff {f : ST → AsymptoticVector3} (hi : i ≠ 2)
    (hf : RegularOn f (book c).dom)
    (ha : MovingDomain.LineExtensionBound (book c) (anchored f ψ) (late ^ 2))
    {t} (ht : t ∈ c.dom) :
    Geo.PairBound (yard 8) (MovingDomain.freeze Y t)
      (MovingDomain.freeze (prong ψ f i) t) StressInverse.Tier.K.G :=
  h.box.pairs i (h.change t ht)
    (fun _ hx => (h.unlocked.bound ⟨ht, hx⟩).trans (by tfast))
    (by simpa only [leaf ht] using hf.freeze t)
    (fun _ hx => ⟨(ha.reg h.ok.sheet).regAt (h.ok.open_dom.mem_nhds ⟨ht, hx⟩),
      (ha.bound ⟨ht, hx⟩).trans (by tfast),
      ((tilt_lineExtensionBound h.ok h.box h.reverse hi ha).bound ⟨ht, hx⟩).trans (by tfast)⟩)

/-- Real chord bounds by `Box.pairs`, entirely spatial.
To pay for them through temporal width, interpolate again. -/
lemma stiff_lips {f : ST → AsymptoticVector3} (hi : i ≠ 2)
    (hf : RegularOn f (book c).dom)
    (ha : MovingDomain.LineExtensionBound (book c) (anchored f ψ) (late ^ 2))
    {A} (windy : Wind c r (anchored f ψ) A) :
    (book c).Lips Y (prong ψ f i) StressInverse.Tier.K.G where
  nonneg := (Real.exp_pos _).le
  fare {t x y} hx hy w hw := by
    have g := h.toCharge.gust hx.1 hw
    obtain ⟨d, u, v⟩ := MovingDomain.exists_dilator g.width
    have reg : RegularOn (prong ψ f i) (book c).dom :=
      (ha.reg h.ok.sheet).mulVec (.const _)
    have light {x} (hx : (t, x) ∈ (book c).dom) :
        Geo.Gleam d (fun z => prong ψ f i (t + z * w, x)) := by
      have stay := h.toCharge.stay hx hw
      refine Gust.gleam (P := A * ‖asymptoticUnitVec i‖) stay reg u v fun z hz => ?_
      rw [← h.day _ hx.1 _ (h.ok.clock.same_slit hx.1 hw hz)]
      exact (windy _ (stay z hz)).mulVec (.const _)
    have a := h.toCharge.stay hx hw
    have b := h.toCharge.stay hy hw
    exact g.fare_bound a b (Real.exp_pos _).le ((light hx).sub (light hy))
      fun z hz => h.stiff hi hf ha (a z hz).1 x hx.2 y hy.2

lemma lips (hi : i ≠ 2) :
    (book c).Lips Y (prong ψ Y i) StressInverse.Tier.K.G :=
  h.stiff_lips hi h.reg (h.locked.mono (by tfast)) h.wind

lemma lips_dot (hi : i ≠ 2) :
    (book c).Lips Y (MovingDomain.dot (prong ψ Y i)) StressInverse.Tier.K.G :=
  have k := h.stiff_lips hi (h.reg.timeDot h.ok.open_dom)
    (h.locked'.mono (by rw [sq]; exact mul_le_mul_of_nonneg_right h.fee warm.le)) h.wind'
  ⟨k.nonneg, fun _ _ _ hx hy w hw => (k.fare hx hy w hw).congr (fun _ hz =>
    congrArg₂ (· - ·) (h.prong_dot (h.toCharge.stay hx hw _ hz) i)
      (h.prong_dot (h.toCharge.stay hy hw _ hz) i))⟩

end Fasten
end Bearing

/-!
## Late anchor geometry in K

Apply with the clock restricted to active days. We can repackage
`receipt` on even the broad cap there: need only renew its qualitative
spatial filing (`epochRoom`); no need to renew the joint-shift estimates,
since we are not trying to get slip for that broad loan.

So we have paid for the anchored geometry even with the broad cap.
Pay the extra tilt prices as required (they're cheap at this cap),
then restrict to the actual day ledgers. For key properties of the
fixed anchor chart we even get loans across the whole K run
(at actual widths).
-/

section

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

namespace Bearing

section Rates

variable [FarApart] [GridOK] [Material.Farm]
  [LaunchLabels.Address] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]

lemma cap_paid {c t v} (h : ‖(Launch.K.desk c).L.cap t v‖ ≤ 1) : ‖paid v‖ ≤ 1 :=
  (StressInverse.cap_mono Launch.K.tier.H_pos Launch.K.tier.H_payZ (Launch.K.payZ_le _) v).trans h

lemma chart_maps (c) : (Launch.K.desk c).L.sheet.Maps broad Prod.snd :=
  to_broad (fun _ h => h.2.1) (fun _ _ h => paid_broad (cap_paid h.le))

end Rates

variable [Material.Farm] [LaunchLabels.Address]
  [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar] [Routes] [BufferedCylinder.PaidOK]

local notation "desk" => Launch.K.desk

lemma sundial_ok (c) : (desk c).sundial.OK :=
  have ok := Launch.K.clock_ok
  ok.restrict (ok.openRep.inter (StressInverse.openRep_after _)) inter_subset_left fun ht e =>
    ⟨ok.mem ht.1 e, ((Launch.K.timing c).same_active ht.1 e).mpr ht.2⟩

lemma book_day {c t} (ht : t ∈ (desk c).days) :
    ((desk c).L.day t).sheet.Sub (book (desk c).sundial).sheet where
  dom _ h := ⟨(sundial_ok c).mem ht h.2, (Launch.K.dom.mp h.1).2.1⟩
  dir _ _ h := h.imp id fun k => ⟨k.1, paid_broad (cap_paid k.2.le)⟩

variable [WindingPlacement.Interlude] [YardLaws]
variable [ReferenceMotion.Plate] [Repinning.Base]

namespace K

variable {Y : StressInverse.Vec} {ψ x} (h : Bearing.K Y ψ x)
include h

lemma fasten (c) :
    Fasten (desk c).sundial Y ψ (fun t => reach t / Real.exp (p.B 356))
      (Real.exp (p.B 356)) (Real.exp (p.B 811.8)) := by
  have k := h.receipt
  have full {t} (ht : t ∈ (desk c).days) : MovingDomain.fibre Launch.K.domain t = yard 8 :=
    (Launch.K.days ht).1
  have sub : (book (desk c).sundial).dom ⊆ Launch.K.domain := fun _ m => (full m.1).ge m.2
  refine {
    ok := book_ok (sundial_ok c)
    reg := k.reg.mono sub
    det := fun _ m => k.det _ (sub m)
    pos := k.pos
    cost := k.cost
    small := fun _ ht => k.small _ ht.1
    span := fun _ ht => k.span _ ht.1
    day := fun _ ht => k.day _ ht.1
    catchJets := fun t ht => by
      rw [leaf (c := (desk c).sundial) ht, ← full ht]
      exact k.catchJets t ht.1
    filed := ?_
    bound := fun _ m => k.bound _ (sub m)
    fee := by tfast
    box := h.box
    reverse := h.reverse
    lock := fun _ m => h.after _ (sub m)
      ((Launch.K.pier c).symm.trans_le ((Launch.K.timing c).pier_active m.1.2).le)
    change := fun t ht => full ht ▸ h.law.move.slice t
  }
  obtain ⟨A, g⟩ := h.epochRoom
  exact ⟨A, fun _ m => (g _ (sub m) m.1.2).mono_set (fun _ => widths.mp)⟩

variable [Geo.CollarTheory]

lemma anchor (sun moon) :
    (Launch.K.desk (cargoK Y ψ sun moon)).AnchorK :=
  let c := cargoK Y ψ sun moon
  have k := h.fasten c
  have g : late ≤ StressInverse.Tier.K.G := by tfast
  have r : Real.exp (p.B 356) * late ≤ StressInverse.Tier.K.G := by tfast
  have sub {t} := book_day (c := c) (t := t)
  { basis := fun _ hi => (h.box.axis_price h.reverse hi).comp (chart_maps c)
    div := fun _ hi => ((h.box.divergence h.reverse hi).mono g).comp (chart_maps c)
    frame := fun _ ht => (k.locked.mono g).restrict (sub ht)
    inv := fun _ ht =>
      (k.unlocked.mono (show _ ≤ StressInverse.Tier.K.G by tfast)).restrict (sub ht)
    lip := fun _ ht _ hi => ⟨(k.lips hi).nonneg, fun _ _ _ ha hb =>
      (k.lips hi).fare ((sub ht).dom ha) ((sub ht).dom hb)⟩
    lipDot := fun _ ht _ hi => ⟨(k.lips_dot hi).nonneg, fun _ _ _ ha hb =>
      (k.lips_dot hi).fare ((sub ht).dom ha) ((sub ht).dom hb)⟩
    grad := fun _ ht _ hi =>
      ((tilt_lineExtensionBound k.ok h.box h.reverse hi k.toCharge.grad).mono r).restrict (sub ht)
    gradDot := fun _ ht _ hi =>
      ((tilt_lineExtensionBound k.ok h.box h.reverse hi k.toCharge.dotGrad).mono r).restrict (sub ht)
    change := by rw [Launch.K.omega]; exact h.box.change
    image := by rw [Launch.K.omega]; exact h.box.onto.image_eq
    last := by rw [Launch.K.omega]; exact h.box.vertical
    size := by rw [Launch.K.omega]; exact fun _ => h.box.paid_size
    sizeInv := by
      rw [Launch.K.omega]
      exact fun _ hx => (h.reverse.paid_size hx).mono_set
        (fun _ hv => paid_le.mpr ⟨hv.1, by
          rw [hv.2, norm_zero]
          exact inv_nonneg.mpr (Real.exp_pos _).le⟩)
  }

end K
end Bearing

end

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
