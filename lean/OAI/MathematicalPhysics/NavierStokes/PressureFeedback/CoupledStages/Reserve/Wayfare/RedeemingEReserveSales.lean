module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Wayfare.WayfareBooking
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.EReserve
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.ChangeOfChart
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve.Wayfare

open PressureFeedback PolarPhase Journey Pulse Analysis.AsymptoticField MovingDomain Set Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open Material (Farm)
open BufferedCylinder (Day Hall Appointment Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

open NonlinearStack StressInverse
open JoinedLayer (Page)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Days)
open HarmonicTransfer (FarApart)
open BufferedCylinder (Dates)

/-! ## Station -/

attribute [local instance] Recipe.plan

section
variable [Scale] [p : Params]
wvariable BufferedCylinder.Day BufferedCylinder.Hall BufferedCylinder.Appointment
  ReferenceMotion.Plate Material.Farm JoinedLayer.Page

/-- A station on the long journey. -/
structure Stationed (d : ProbeBudget) : Prop extends d.Climate where
  Y : d.Y = Plate.y nodeN
  tier : d.tier = .E
  U : d.U = full.U
  D : d.D = full.U ×ˢ Journey.W
  body : d.body = yard 2
  K : full.U ×ˢ yard 6.05 ⊆ d.K
  circle : d.circleS = (Plate.play nodeN).circle
  pier : d.pier = Wayfare.pier
  depth_eq : d.depth = full.depth
  act : d.act = activate
  widths (t) : d.clock.width t ⊆ tight.width t

section
wvariable Assigned

private lemma dial (s : Stage) : (desk s).dial = s.launch.dial := by
  rw [Assigned.assignment]; rfl

lemma uses_tight {s} (h : s ≠ Stage.duo) : (desk s).dial = tight := by
  rw [dial]; cases s; rfl; rfl; exact (h rfl).elim

wvariable FarApart GridOK Cadence.Calendar BufferedCylinder.Dates

private lemma included (s) (t) : (desk s).clock.width t ⊆ tight.width t := by
  have e : (desk s).dial.Sub tight := by
    rw [dial]
    cases s
    · exact .refl _
    · exact Ports.Dial.Sub.refl tight
    · exact PortEnvironment.Launch.step₂
  exact e.width tight_ok t

lemma station [Return.Baseline] [Hosted] (s) : Stationed (desk s) := by
  refine' { (Hosted.desk_world s).toClimate with
    tier := Hosted.tier s
    widths := included s
    pier := by rw [ProbeBudget.pier, dial]; cases s <;> exact add_sub_cancel_right _ _
    K := by
      rw [Assigned.assignment]
      have e := prod_mono_right (yard_mono (show (6.05 : ℝ) ≤ 6.28 by norm_num))
        (s := full.U)
      cases s; exact Subset.rfl; exact e; exact e
    .. }
  all_goals rw [Assigned.assignment]; cases s <;> rfl

end

wvariable FarApart GridOK Cadence.Calendar BufferedCylinder.Dates
variable {d : ProbeBudget}

lemma Stationed.small (hd : Stationed d) {t w} (ht : t ∈ Ports.hours)
    (hw : w ∈ d.clock.width t) :
    ‖w‖ < span t :=
  (tight_ok.clock.norm_le ht (hd.widths t hw)).trans_lt (tight_small t)

lemma Stationed.step (hd : Stationed d) {t w z} (ht : t ∈ Ports.hours)
    (hw : w ∈ d.clock.width t) (hz : z ∈ MovingDomain.slit) : ‖t + z * w - t‖ ≤ span t :=
  room_step (hd.small ht hw).le hz

end

theorem track :
    WStep (HarmonicTransfer.FarApart GridOK Cadence.Calendar BufferedCylinder.Dates
      Designed Assigned Anchored Datebook) (: Tracks) := by
  filter_upwards with p
  intros
  obtain ⟨r, rfl⟩ := Designed.eq
  exact {
    U := Datebook.U
    start := Datebook.start
    depth := rfl
    anchor := fun x hx θ t ht => by
      have e := congrArg Prod.fst (Anchored.reads .ghost t
        (by rw [Datebook.U]; exact ht) x (by rw [Datebook.W]; exact hx) θ)
      rw [Assigned.assignment] at e
      exact e
    widths := fun s t _ => by
      rw [Anchored.ledger]
      exact included s t }

/-! ## Sale

Bills file and fit on the desk. Use them both for sales and
for our orders. -/

variable [Scale] [p : Params]

structure Bill (d : ProbeBudget) (f : Stress) : Prop where
  filed : MovingDomain.HasLineExtensionBound d.L f
  inside : MovingDomain.Inside d.D d.K f

namespace Bill
variable {d : ProbeBudget} {f g : Stress}

private lemma reg (hf : Bill d f) (h : d.L.OK) : RegularOn f d.D := hf.filed.reg h.sheet

private lemma zero : Bill d 0 := ⟨(LineExtensionBound.zero _).filed, .zero⟩

private lemma add (hf : Bill d f) (hg : Bill d g) : Bill d (f + g) :=
  ⟨(hf.filed.loan.add hg.filed.loan).filed, hf.inside.add hg.inside⟩

private lemma sub (hf : Bill d f) (hg : Bill d g) : Bill d (f - g) :=
  ⟨(hf.filed.loan.sub hg.filed.loan).filed, hf.inside.sub hg.inside⟩

lemma smul (hf : Bill d f) (c : 𝓡) : Bill d (c • f) :=
  ⟨((LineExtensionBound.const _ c).smul hf.filed.loan).filed,
    hf.inside.smul (fun _ => c)⟩

private lemma dev (hf : Bill d f) : Bill d (deviator ∘ f) :=
  ⟨(Loan.deviator hf.filed.loan).filed,
    hf.inside.of_imp fun _ _ e => (congrArg deviator e).trans deviator_zero⟩

private lemma sum {ι : Type*} {s : Finset ι} {f : ι → Stress}
    (h : ∀ i ∈ s, Bill d (f i)) : Bill d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Bill d) (fun _ _ => add) zero h

end Bill

omit [Scale] in
private lemma paid_pos : 0 < speed := by unfold speed pr; positivity

section
variable [StageGeometry] [CoupledStages.Calendar]

omit p in
private lemma ratchet (s : Stage) {i x} (h : banner.Ratchet i x) :
    (flag s).Ratchet i x :=
  ⟨⟨h.reg, h.loops, h.jet⟩, h.gated, h.early⟩

section
wvariable Shape Hosted Motor.Canteen

private lemma audible (s : Stage) {v u} (h : Isle.Audible (flag s) (pantry s) v u) :
    Bill (desk s) (world.draw v) := by
  have H := ((Shape.matched s).service (Hosted.desk_world s).toClimate).rough
    (Hosted.tier s) (fun i j => (h.loc i j).2) h.bound
  exact ⟨H.loan.filed, H.inside⟩

end

wvariable Circle

def gross := world.draw (isle.lot banner slots 0)

/-- Shell-carrying a regular stress via an affordable sale. -/
abbrev Rebate [Return.Baseline] (s : Stage) :=
  isle.Sells banner slots (desk s) (fun _ => speed)

wvariable Sold Isle.Theory

private lemma slot_facts (s : Stage) {i} (hi : i ∈ slots) :
    isle.Facts (flag s) (pantry s) terms i :=
  (Sold.deployment.ready s).slot (by rw [Sold.deployment.start]; exact Fin.zero_le _)
    (Finset.mem_filter.mp hi).2

/-- To add receipts under the standard banner, use readiness
at the Proto venue (flag matches banner there). -/
lemma portfolio : isle.Portfolio banner slots (fun _ => speed) where
  facts := ⟨pantry .proto, terms, fun _ hi => slot_facts .proto hi⟩
  paid _ _ := paid_pos.le

wvariable Hosted Shape Motor.Canteen

private lemma bill_gross (s) : Bill (desk s) gross := by
  rw [gross, Isle.lot, map_sum]
  refine Bill.sum (fun i hi => ?_)
  rw [map_smul]
  exact (audible s ((slot_facts s hi).offer (.zero))).smul _

private lemma bill_refund (s) {x} (hx : banner.Affordable slots (fun _ => speed) x) :
    Bill (desk s) (world.draw (isle.returnLot banner slots x)) := by
  rw [Isle.returnLot, map_sum]
  refine Bill.sum (fun i hi => ?_)
  rw [map_smul]
  apply Bill.smul
  refine audible s ((slot_facts s hi).reply (p := Real.log speed)
    (ratchet s (hx i hi).1) (fun z hz => ?_))
  rw [Real.exp_log paid_pos]
  exact (hx i hi).2 z hz

end

/-! ## Redemption

To pay a stress f with response g, we want

* after gate: f matches g, mod isotropic term;
* before gate: f (mod isotropic) already meets the price;
* through pier: f is a circle, to pay for the much stronger weighted bill.

Dynamics in this section are temporal; once the bills work out,
filing automatically upgrades to the full price.
-/

abbrev changeDue := (pr 311.9)⁻¹

omit [Scale] in
lemma change_nonneg : 0 ≤ changeDue := (inv_pos.mpr (Real.exp_pos _)).le

omit p in
private lemma dev_dev (A : AsymptoticMatrix3) : deviator (deviator A) = deviator A := by
  rw [deviator, trace_deviator]
  simp

wvariable BufferedCylinder.Day BufferedCylinder.Hall ReferenceMotion.Plate Material.Farm

/-- Match measuring over desk arcs in synchronized time. -/
def Matches (d : ProbeBudget) (f : Stress) (g : AsymptoticVector3 → Pulse.Path) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ suffix, ∀ w ∈ d.clock.width t,
    Fare (fun z => deviator (g x (t + z * w) - f (t + z * w, x))) changeDue

def Discount (d : ProbeBudget) (f : Stress) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ full.U, t ≤ sync → ∀ w ∈ d.clock.width t,
    Fare (fun z => deviator (f (t + z * w, x))) changeDue

def Quiet (f : Stress) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ full.U, t ≤ pier → f (t, x) = 0

wvariable FarApart ReferenceMotion.Days BufferedCylinder.Appointment
  JoinedLayer.Page ClockAgreement.ShortGates
variable {d : ProbeBudget} {f G : Stress} {g : AsymptoticVector3 → Pulse.Path}

section
wvariable GridOK Cadence.Calendar BufferedCylinder.Dates

private lemma Quiet.discount (h : Quiet f) (hd : Stationed d) : Discount d f := by
  intro x hx t ht he w hw
  refine ((LineExtensionBound.zero _).mono change_nonneg).congr (fun z hz => ?_)
  have hs := hd.step ht.1 hw hz
  refine (congrArg deviator ?_).trans deviator_zero
  exact h _ hx _ (screen_move GridOK.n.lt.le ht hs)
    ((sync_pier.left ((Fringe.ball (hs.trans_lt
      ((span_collar ht.1).trans PortEnvironment.snow))).trans_le he)).1.le)

end

wvariable Depth₁ Recipe

private lemma collection (hd : Stationed d) (hG : Bill d G) (hf : Bill d f)
    (pays : Pays G g) (match_f : Matches d f g) (disc : Discount d f) :
    MovingDomain.LineExtensionBound d.L (deviator ∘ (G - f)) changeDue := by
  refine (hG.sub hf).dev.filed.improve hd.ok change_nonneg ?_
  rintro ⟨t, x⟩ h w hw
  obtain ⟨ht, hx⟩ := show t ∈ full.U ∧ x ∈ Journey.W from
    (hd.D ▸ h : (t, x) ∈ full.U ×ˢ Journey.W)
  rcases le_total t sync with he | he
  · have pG := pays.price x hx t ht w (hd.widths t hw)
    have b : pr 401 / long.depth t ^ 4 ≤ changeDue := by
      change _ / d₁ nodeN t ^ 4 ≤ (pr 311.9)⁻¹
      trop [sync_deep n_le he]
    refine ((Loan.deviator (pG.mono b)).sub_same (disc x hx t ht he w hw)).congr ?_
    exact fun _ _ => deviator_sub ..
  · have hc := reaches_suffix ht.1 he
    have a := pays.accuracy x hx t hc he w (hd.widths t hw)
    have b : (pr 320)⁻¹ ≤ changeDue := by unfold changeDue; tfast
    refine ((Loan.deviator (a.mono b)).add_same (match_f x hx t hc w hw)).congr ?_
    intro z _
    simp only [Function.comp_apply, Pi.sub_apply, ← deviator_add, sub_add_sub_cancel]

wvariable GridOK

private lemma redeem (hd : Stationed d) (hG : Bill d G) (hf : Bill d f)
    (pays : Pays G g) (match_f : Matches d f g) (disc : Discount d f)
    {e c : 𝓡} {r : ℝ} (hc : ‖c‖ ≤ pr 401) (hr : ‖e‖ * (pr 311.9)⁻¹ ≤ r)
    (early : ∀ x ∈ Journey.W, ∀ t ∈ full.U, t ≤ pier → f (t, x) = c • d.circleS (t, x)) :
    d.Rough (deviator ∘ (e • (G - f))) (e * c) r where
  alpha := ⟨by rw [norm_mul]; trop [hc, hr], fun h => (h hd.tier).elim⟩
  loan := by
    have h := collection hd hG hf pays match_f disc
    refine (((LineExtensionBound.const _ e).smul h).mono hr).congr ?_
    exact fun _ _ => deviator_smul ..
  inside := ((hG.sub hf).smul e).dev.inside
  late h := (h hd.tier).elim
  small h := by rw [hd.tier] at h; cases h
  weighted _ := by
    rw [hd.pier, hd.D, hd.depth_eq]
    rintro ⟨t, x⟩ ⟨ht, hx⟩ he
    rw [deviator_add, Function.comp_apply, dev_dev, ← deviator_add, Pi.smul_apply,
      Pi.sub_apply, mul_smul, early _ hx _ ht he, ← smul_add, sub_add_cancel]
    refine (norm_deviator_le _).trans ?_
    have hw : 0 ∈ d.clock.width t := hd.clock.zero (hd.U.ge ht)
    have h := (pays.price x hx t ht 0 (hd.widths t hw)).bound MovingDomain.zero_mem_slit
    rw [mul_zero, add_zero] at h
    rw [norm_smul]
    change _ ≤ pr 401 / d₁ nodeN t ^ 4 at h
    change _ ≤ weight / d₁ nodeN t ^ 4 * r
    trop [h, hr, (full_depth t).1]

-- Two uses of `redeem`. For startup we rescale and use the circle;
-- for ordinary/beacon tickets neither is needed.
wvariable Shape Hosted Motor.Canteen Circle Isle.Theory
variable [Sold]

open Slot (tau)
open Tension

def claim (d : ProbeBudget) := fund • d.circleS

lemma startup [Slot.Stress] [Program.Percent] [SetUp] {s}
    (hd : Stationed (desk s)) (hf : Bill (desk s) (claim (desk s)))
    (disc : Discount (desk s) (claim (desk s)))
    (h : Matches (desk s) (claim (desk s))
      (foundation + response false (fixedBill false))) :
    (desk s).Rough (deviator ∘ (gross - Slot.tau • (desk s).circleS))
      Slot.tau Stage.ghost.radius := by
  have r : ‖(freq ^ 2)⁻¹‖ * (pr 311.9)⁻¹ ≤ Stage.ghost.radius := by
    rw [norm_inv, norm_pow, norm_cpowN, Stage.radius]
    trop []
  have hc : ‖fund‖ ≤ pr 401 := by rw [norm_cpowN]; tfast
  have a := redeem hd ((bill_gross s).smul _) hf Sold.bias h disc hc r
    (fun _ _ _ _ _ => rfl)
  have e : freq ^ 2 ≠ 0 := pow_ne_zero _ (cpowN_pos _).ne'
  rw [smul_sub, inv_smul_smul₀ e, claim, smul_smul] at a
  rw [SetUp.tau, div_eq_inv_mul]
  exact a

wvariable Cadence.Calendar BufferedCylinder.Dates Law

lemma ticket {s k v} (hd : Stationed (desk s)) (hf : Bill (desk s) f)
    (q : Quiet f) (hv : Allows k v) (h : Matches (desk s) f (response k v)) :
    Rebate s f := by
  obtain ⟨x, hx, pays⟩ := Sold.sells hv
  have b := bill_refund s hx
  have reg := hf.reg hd.ok
  have off := (Hosted.desk_world s).office
  refine ⟨reg, x, hx, Motor.Carry.dev off (b.reg hd.ok) reg (Motor.Covered.rough off ?_)⟩
  have r := redeem (e := 1) (r := 1 / 2) (c := 0) hd b hf pays h (q.discount hd)
    (by rw [norm_zero]; exact (Real.exp_pos _).le)
    (by
      rw [norm_one, one_mul, one_div]
      apply inv_anti₀ (by norm_num)
      exact le_trans (by tfast) (Real.add_one_le_exp _))
    (fun _ hx _ ht he => by rw [q _ hx _ ht he, zero_smul])
  simpa only [one_smul, mul_zero] using r

end PressureFeedback.CoupledStages.Reserve.Wayfare

end

end OAI.MathematicalPhysics.NavierStokes
