module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FuseFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Engine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse.UncutChargeEstimates
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House

/-!
# Exact recovery through the chamber edit

Burn the supplied anchor (with no constraint on which of many possible
anchors was chosen). Establish qualifications and recoveries for both
pieces at the **actual input**, so all seam rules, through reports and
probe guarantees apply.

The error margin between the stages pays both the edits and the
reinsertion before high-accuracy recovery through the second stage.
The exit agreement to high order used on physical preload is with
the supplied payload itself, not just its raw vorticity cargo.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse

open Packet Set Metric Analysis.AsymptoticField
open scoped Analysis.VectorCalculus.FastVector ContDiff

open MemoryGeometry PhysicalCascade CapsuleExposure

section

-- Fixed chamber, well stocked and seated.
attribute [local instance] Stock.fees
variable [Scale] [p : Params] [Separated p] [Rental] {i : ℕ} [Funded i] [Stock i]
variable [Width] [Roster] [MemoryGeometry.Fleet] [Markers] [Entered]
variable [Halves] [Overture] [Wound i]

/-! ## Joint qualification and recovery -/

namespace Request
variable (r : Request i)

omit [Stock i] [Markers] [Entered] in
lemma inside : Shield.Stage (cap i) r.after.s (root i).afterSeat where
  performs := Wound.fixed.post
  seat := after_home.trans home_small
  duration := setup_coda.length.2

omit [Markers] [Entered] in
lemma ingress_receipt :
    (Board.Receipt (stage i).ingress) (cap i) r.ingress (home i) :=
  Board.Loose.receipt ingress_loose r.ingress_has (fun _ => real_complexify _) ingress_within

/-- Keep an anchor pad payload in view. -/
abbrev Ember (a : Anchor i) :=
  r.braze.Heat (showWire a.y) a.J a.K

omit [Markers] [Entered] in
lemma Lit.ember {r : Request i} {a} (h : r.Lit a) : ∃ z, r.Ember a z :=
  Braze.warm h.active r.ingress_has (grant_has h.admit) (grant_small h.admit)

end Request

variable [KernelTheory] [Chamber.ViscousTheory]

namespace Request
namespace Ember

variable {r : Request i} {a : Anchor i} {z} (h : r.Ember a z)
include h

omit [Markers] [Entered] in
lemma pre : r.before.Paid a.J :=
  Cup.certify setup_prelude slack.pre h.fuel_fit h.active.pre h.active.pace
    h.claim.toRecovered
    ((h.fuel_fee (by decide) (by bank []) h.active.arrival).weaken (by bank []))
    r.ingress_receipt rfl

omit [Markers] [Entered] in
lemma offered_real (j) : RealVF (r.braze.offered j) :=
  h.pre.terminal_real _ j

omit [Markers] [Entered] in
lemma offered_receipt : (Board.Receipt (pads i)) (cap i) r.braze.offered (home i) :=
  Board.Loose.receipt pads_loose h.offered_has h.offered_real pads_within

omit [Markers] [Entered] in
lemma restart_receipt : (Board.Receipt (pads i)) (cap i) r.braze.restart (home i) :=
  Board.Loose.receipt pads_loose h.restart_has (fun j => (h.offered_real j).add (grant_real r j))
    pads_within

omit [Markers] [Entered] in
lemma post : r.after.Paid a.K :=
  Cup.certify setup_coda slack.post h.charge_fit h.active.post h.active.pace
    h.finds.toRecovered
    ((h.charge_fee (by decide) (by bank []) h.active.arrival
      (h.active.pace.weaken (by bank [])) h.small).weaken (by bank []))
    h.restart_receipt rfl

omit h [Stock i] [Markers] [Entered] [Halves] [Overture] [Wound i] [KernelTheory]
  [Chamber.ViscousTheory] in
lemma aperture (j : (Width.table i).Husk) : (exits i).rad j ≤ radius .send i := by
  have := show 2 * (root i).exitRad ≤ (root i).N ^ (0.26 : ℝ) by bank []
  cases j <;> exact this

omit [Markers] [Entered] [KernelTheory] [Chamber.ViscousTheory] in
lemma output_has : (exits i).Has r.braze.outLoad := h.finds.has

omit [Markers] [Entered] in
lemma output_real (j) : RealVF (r.braze.outLoad j) :=
  h.post.terminal_real _ j

omit [Markers] [Entered] in
lemma output_receipt : (Board.Receipt (exits i)) (cap i) r.braze.outLoad (home i) :=
  Board.Loose.receipt exits_loose h.output_has h.output_real exits_within

omit [Markers] [Entered] in
lemma output : showWire r.response.y = r.braze.outLoad :=
  funext fun j => Pkt.serve_cell ((h.output_has j).mono (Ember.aperture j)) (h.output_real j)

omit h [Scale] [Separated p] [Rental] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves]
  [Overture] [KernelTheory] [Chamber.ViscousTheory] p in
lemma actual_add {ι : Type} [Fintype ι] (A : Board ι) (x y : ι → VF) :
    (Board.actual A) (x + y) = (Board.actual A) x + (Board.actual A) y := by
  unfold Board.actual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext z
  simp [Helm.Cargo.plant, reVF]

lemma jump (x) : ‖r.after.tank.q 0.027 x - r.before.tank.q 0.027 x -
    ∑ j ∈ Markers.donors i, r.add j x‖ ≤ receiptErr i := by
  have he := h.post.ingress h.restart_receipt (by rfl)
  rw [r.edit, Braze.restart, actual_add] at he
  rw [← Finset.sum_apply, donated_as, he, Pi.add_apply, sub_right_comm, add_sub_cancel_right,
    ← r.split]
  exact h.pre.terminal h.offered_receipt h.claim.residual x

end Ember
end Request

open Analysis.IncompressibleFlow.Vorticity.Chamber

/-! ## Guards -/

omit [Separated p] [Rental] [Funded i] [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered]
  [Halves] [Overture] [Wound i] [KernelTheory] [ViscousTheory] in
lemma gain_price : Well.gain i = Real.exp (scalePower (p.S 165 * 0.11) i) :=
  congrArg Real.exp (cash_rpow ..)

omit [Funded i] [Stock i] [Halves] [Overture] [Wound i] [KernelTheory] [ViscousTheory] in
lemma off_core {x} (hx : x ∉ eclipse i) (j : (stage i).Pad) :
    (stage i).slip.eclipse (cap i) ≤ dist x ((stage i).mid j) := by
  apply le_trans (b := ((stage i).mark j).r)
  · change (root i).h (root i).Ei * (cap i).N ^ (0.10 : ℝ) ≤ _
    bank []
  · apply not_lt.mp
    intro e
    apply hx
    refine ⟨(stage i).mark j, ?_, e⟩
    rw [Entered.receipt, Studio.member]
    exact ⟨_, rfl⟩

omit [Separated p] [Funded i] [Stock i] [Markers] [Entered] [Halves] [Overture] [Wound i]
  [KernelTheory] [ViscousTheory] in
lemma goal_center : (stage i).slip.q = subreserve i := by
  change recipient i + (gift i / 8) • unitVec 1 = _
  rw [(root i).reserve_width]; rfl

/-- Footprint through which departure vorticity is captured. -/
abbrev inner (i : ℕ) := 0.141 * gift i

omit [Rental] [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture]
  [Wound i] [KernelTheory] [ViscousTheory] in
lemma seat_close : (root i).afterSeat ⊆ clean i 0.001 :=
  closedBall_subset_closedBall (by bank [])

omit [Rental] [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture]
  [Wound i] [KernelTheory] [ViscousTheory] in
lemma seat_core : (root i).afterSeat ⊆ closedBall (recipient i) (inner i) :=
  closedBall_subset_closedBall (by bank [])

omit [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture] [Wound i]
  [KernelTheory] [ViscousTheory] in
lemma reserve_in {y} (hy : y ∈ protectedBall i 0.004) :
    y ∈ perBox (cap i).L := by
  apply ball_subset_perBox
  rw [mem_ball_zero_iff]
  refine ((norm_triangle y (subreserve i)).trans (add_le_add
    (mem_closedBall.mp hy) (norm_triangle _ (recipient i)))).trans_lt ?_
  rw [(root i).reserve_dist]
  bank [recipient_small (i := i)]

omit [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture] [Wound i]
  [KernelTheory] [ViscousTheory] in
lemma collar_small : 10 * Shield.collar (cap i) ≤ 0.001 * gift i := by bank []

omit [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture] [Wound i]
  [KernelTheory] [ViscousTheory] in
lemma reserve_gap {y} (hy : y ∈ protectedBall i 0.004) (x) (hx : x ∈ (root i).afterSeat) :
    10 * Shield.collar (cap i) ≤ dist y x := by
  have g := dist_triangle4 (subreserve i) y x (recipient i)
  rw [(root i).reserve_dist, dist_comm _ y] at g
  linarith only [g, mem_closedBall.mp hy, mem_closedBall.mp (seat_close hx),
    collar_small (i := i), show 0 < gift i by bank []]

omit [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves] [Overture] [Wound i]
  [KernelTheory] [ViscousTheory] in
lemma reserve_guard {y} (hy : y ∈ protectedBall i 0.004) :
    closedBall y (Shield.collar (cap i)) ⊆ protectedBall i 0.009 := by
  apply closedBall_subset_closedBall'
  linarith only [mem_closedBall.mp hy, collar_small (i := i), show 0 < gift i by bank []]

namespace Cup

abbrev test (P : Fuse.Cup i) (d : Flow) :=
  VorticityPreparation.LocalizedVorticity.probe (cap i).toRoom P.s P.e P.f (complexify d) P.s.b

omit [Separated p] [Funded i] [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves]
  [Overture] [Wound i] [KernelTheory] [ViscousTheory] in
lemma ink_le (P : Fuse.Cup i) (d : Flow) (y) :
    ‖P.ink d P.s.b y‖ ≤ ‖P.test d y‖ := norm_reVec_le _

end Cup

namespace Request.Ember
variable {r : Request i} {a : Anchor i} {z} (h : r.Ember a z)
include h

omit [Stock i] [Overture] [Wound i] [KernelTheory] [ViscousTheory] in
lemma guard_pre : r.before.Protects (Well.beforeDonation i) := by
  intro d hd hsol hle τ hτ clean
  have lo : ((cap i).j 5000)⁻¹ ≤ τ :=
    le_trans (by rw [j_price]; bank []) hτ.1
  have prot := h.claim.protect (well_complexify hd hsol) (fun y => complexify_le (hle y)) lo
    (fun y hy => complexify_le (clean y hy))
  constructor
  · intro y hy
    have hx := prot.2 y hy.1 (off_core hy.2)
    refine (r.before.ink_le d y).trans (hx.trans ?_)
    rw [gain_price, Rental.currency]
    bank [hτ.1]
  · intro y hy
    have hx := prot.1 y (by rw [goal_center]; exact hy)
    exact (r.before.ink_le d y).trans (hx.trans (by bank [hτ.1]))

omit [Markers] [Entered] in
lemma guard_post : r.after.Protects (Well.afterDonation i) := by
  intro d hd hsol hle τ hτ
  have prot := Stock.library.interior r.inside h.post.busy.toSolo
    (well_complexify hd hsol) (fun y => complexify_le (hle y))
  constructor
  · intro clean y hy
    have p : ‖recipient i‖ ≤ (cap i).L / 8 := recipient_small.trans (by bank [])
    have step : inner i + (cap i).V ^ (-0.5 : ℝ) ≤ 0.18 * gift i := by
      unfold inner
      linarith only [show (cap i).V ^ (-0.5 : ℝ) ≤ 0.039 * gift i by bank []]
    have hx := prot.capture h.finds.gain p (by bank []) step (by bank []) seat_core
      (fun x hx => complexify_le (clean x hx)) y hy
    refine (r.after.ink_le d y).trans (hx.trans ?_)
    rw [budget, Rental.currency, gain_price, Cup.Paid.shield_rewrite]
    bank [hτ.1]
  · intro clean y hy
    have hx := prot.protect (reserve_in hy) (reserve_gap hy)
      (fun x hx => complexify_le (clean x (reserve_guard hy hx)))
    refine (r.after.ink_le d y).trans (hx.trans ?_)
    rw [Cup.Paid.shield_rewrite]
    bank [hτ.1]

end Request.Ember

/-! ## Strong agreement on actual deliveries -/

omit [Scale] [Separated p] [Rental] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves]
  [Overture] [KernelTheory] [ViscousTheory] p in
lemma difference_fee {k} {f g : Flow} {D}
    (h : Jets k D (complexify f - complexify g)) :
    JetBoundOn k 1 1 (f - g) univ D := by
  have : reVF (complexify f - complexify g) = f - g := by
    funext y; simp [reVF, complexify]
  exact this ▸ jet_reVF h

omit [Scale] [Separated p] [Rental] [Width] [Roster] [Fleet] [Markers] [Entered] [Halves]
  [Overture] [KernelTheory] [ViscousTheory] p in
lemma real_fee {k} {f : Flow} {D} (h : Jets k D (complexify f)) :
    JetBoundOn k 1 1 f univ D :=
  (reVF_complexify f) ▸ jet_reVF h

omit [Separated p] [Rental] [Funded i] [Stock i] [Width] [Roster] [Fleet] [Markers] [Entered]
  [Halves] [Overture] [Wound i] [KernelTheory] [ViscousTheory] in
lemma salt_exp : salt i = Real.exp (-scalePower (p.S 265 * 0.45) i) :=
  congrArg (Real.exp ∘ Neg.neg) (cash_rpow ..)

omit [Funded i] [Stock i] [Markers] [Entered] [Halves] [Overture] [Wound i] [KernelTheory]
  [ViscousTheory] in
lemma fuel_hot {r : Request i} (hb : ‖r.b.order 1000011‖ ≤ 1) :
    Hot (stage i) 1000011 (weather r.b) :=
  fun t _ => (jet_complexify (SolX.norm_le_iff.mp (SmTime.norm_le_iff.mp hb t))).weaken
    (by bank [])

namespace Request.Ember
variable {r : Request i} {a : Anchor i} {z} (h : r.Ember a z)
include h

omit [Markers] [Entered] in
lemma close : ‖r.response.y - a.y‖ ≤ salt i := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro j
  apply (Sm.norm_le_iff _).mpr
  have match_fee := h.matches_output (by constructor <;> decide) h.active.pace j
  rw [← h.output] at match_fee
  exact (difference_fee match_fee).weaken (by rw [accuracy, Rental.currency, salt_exp]; bank [])

omit [Markers] [Entered] in
lemma hot (hb : ‖r.b.order 1000011‖ ≤ 1) (j) :
    bcNorm (m + 11) (r.response.y j) ≤ high 930 i := by
  have fee := h.reset (by constructor <;> decide) (fuel_hot hb) j
  rw [← h.output] at fee
  exact ((real_fee fee).sup_le univ_nonempty).trans (by bank [])

omit [Markers] [Entered] in
lemma report : ‖(show Feedback.Fax (cap i) from r.response.proxy) -
    (Feedback.send (cap i) r.before.s a.J + Feedback.send (cap i) r.after.s a.K)‖ ≤ salt i := by
  change ‖(show Feedback.Fax (cap i) from r.before.report) + r.after.report - _‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add h.pre.compatible h.post.compatible).trans
    (by rw [Rental.currency, salt_exp]; bank []))

set_option synthInstance.maxSize 1000 in
open scoped RegularStages.Arrow.RawVS in
omit [Markers] [Entered] in
lemma accurate : ‖r.response.data - a.data‖ ≤ salt i := by
  apply max_le
  · exact h.report
  · change ‖depart i r.response.y - depart i a.y‖ ≤ _
    rw [← map_sub, (depart i).norm_map]
    exact h.close

/-! ## Both charges -/

omit h [Separated p] [Funded i] [Stock i] [Markers] [Entered] [KernelTheory] [ViscousTheory] in
lemma separate_times {t} (ha : t ∈ r.before.s.J) (hb : t ∈ r.after.s.J) : False := by
  apply ha.2.not_ge
  rw [r.split, ← r.edit]
  exact hb.1

omit h [Separated p] [Funded i] [Stock i] [Markers] [Entered] [Overture] [Wound i] [KernelTheory]
  [ViscousTheory] in
lemma emission (r : Request i) (t) :
    r.response.proxy t = r.before.report t + r.after.report t := rfl

lemma bill : Bill r r.response where
  pre := by
    rw [← r.begins, ← r.split]
    apply h.pre.charged h.guard_pre Wound.pre
    intro t ht
    rw [emission, h.post.spanFee.off _ (separate_times ht), add_zero]
  post := by
    rw [← r.edit, ← r.finish]
    apply h.post.charged h.guard_post Wound.post
    intro t ht
    rw [emission, h.pre.spanFee.off _ (fun ha => separate_times ha ht), zero_add]
  clipped t ht := by
    rw [emission, h.pre.spanFee.off, h.post.spanFee.off, add_zero]
    · rw [r.edit, r.finish]
      exact fun ha => ht (Ico_subset_Ico_left (by norm_num) ha)
    · rw [r.begins, r.split]
      exact fun ha => ht (Ico_subset_Ico_right (by norm_num) ha)
  jump := h.jump
  marker hb := by
    rw [← r.split]
    exact (h.pre.holder.subset (donor_band hb)).weaken (by bank [])
  begin := by
    rw [← r.begins, accepted_as]
    exact h.pre.ingress r.ingress_receipt rfl
  exit := by
    rw [← r.finish, sent_as, h.output]
    exact h.post.terminal h.output_receipt h.finds.residual
  hot := h.hot

end Request.Ember

/-! ## Packaging at the step layer -/

lemma works : letI : Server := ⟨Request.response⟩; Concrete i ∧ Ready i := by
  let : Server := ⟨Request.response⟩
  refine ⟨⟨‹_›, ‹_›, fun _ => rfl, ?_⟩, ?_⟩
  · intro r a h
    obtain ⟨z, h⟩ := h.ember
    exact ⟨h.pre.spanFee, h.post.spanFee, h.output⟩
  · refine ⟨?_, Request.determined⟩
    intro r a h
    obtain ⟨z, h⟩ := h.ember
    exact ⟨h.bill, h.accurate⟩

end

public theorem prepare [KernelTheory] [Chamber.ViscousTheory] :
    WStep (Rental.Sound Crate Roster.Sound Entered
      CavityDisplay.Deals Feedback.Granted Acts)
      (Server Embodied : Online) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let engine : Server := ⟨Request.response⟩
  suffices h : Ev i, Concrete i ∧ Ready i from
    ⟨engine, ⟨h.mono fun _ t => t.1⟩, ⟨h.mono fun _ t => t.2⟩⟩
  filter_upwards [eventually_funded, Rental.Sound.depth 1000011, Rental.Sound.funds,
    Crate.library, Crate.scissors, Feedback.Granted.grants, CavityDisplay.Deals.good,
    Roster.Sound.booked, Acts.fixed, Acts.wave]
    with i hi depth fees lib scs feedback deal booked fix wave
  have : Stock i := ⟨depth, fees .late, lib .late, scs .late, feedback .late, deal⟩
  have : Wound i := ⟨booked, fix, wave.1, wave.2⟩
  exact works

end OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse
