module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Program
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Replay.ReserveReplay
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Replay.PricingESequence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Issue
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Stake.AngularPaving
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Offer

/-!
# Paying the E reserve

Paper III §§RO, RE.

The cast of E slots issued using `Paver`. For every trade, including
the static one:

* Add up the bills for the seats in that slot (`invoice`).
* Verify this pays for the trade exactly.
* Sell `order`s on the island produced by `Replay`.

Thus after adopting the aperture (`Grant`, `Hung`), we have the
deployment and responses promised by `Sold`.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo NonlinearStack
open Role (mark blank chop)
open Replay

section

variable [Scale] [p : Params] [Farm] [Plan]

/-- Wiring certificate: remember which paving produced
the aperture, from construction to deployment. -/
public class Grant [Garland] : Prop where
  witness : ∃ g, layout.Paves g ∧ wick = g.garland layout

variable {g : Paver} {q : Trade} {d : Tag} {x : AsymptoticVector3} {t : 𝓡}

/-! ## The E slots follow their scripts -/

section
variable [Planned] [Separated p] [SectorTheory] [Kit] [YardLaws]

namespace Role

def shear (r : Role) (g : Paver) (d : Tag) (b : 𝓡) : Shear :=
  ⟨r.key d b, r.amp g d b⟩

theorem fees (hg : layout.Paves g) (hd : d.Here) (r : Role) {b} (hb : b ∈ r.room) :
    Fees r.slot (r.shear g d b) where
  strong h := by
    cases r with
    | band n => exact (latch_band n h).elim
    | blank => exact (latch_blank h).elim
    | chop i => exact hd.strong i
    | mark => exact ⟨Key.firm_keys grid_good.zero,
      (LineExtensionBound.zero _).mono (Real.exp_pos _).le⟩
  weak h _ hx := by
    have hfee := (r.key d b).fee_one (r := 1) le_rfl
    have ha := (r.amp_cost hd hg hb).bound hx
    rw [headroom, ite_eq_right h] at ha
    exact (le_div_iff₀ (zero_lt_one.trans_le hfee)).mp ha

variable {c : Seat} (g : Paver)

theorem license (hd : (tag c).Here) (r : Role) (hb : job c ∈ r.room) :
    License (signal g r.slot) c (r.shear g (tag c) (job c)) ((tag c).F r.tier long) where
  wave _ _ := by simp [signal, song, shear]
  launch _ _ := by simp [signal, shear]
  good := (r.fits hd hb).toGood
  track := (hd.far _).narrow
  clear _ hx := r.clear hd _ hx

def PathTo (c) (i n) :=
  Trail (signal g) c i ((tag c).F n long) ((tag c).pull n long)

variable (hd : (tag c).Here)
include hd

theorem step (r : Role) (i : ES) (hi : r.slot.val + 1 = i.val)
    (h : PathTo g c r.slot r.tier) : PathTo g c i r.exit := by
  let c' : Seat := (c.1, c.2.1, 0)
  have h' : (tag c').Here := hd
  have hb : job c' ∈ irange 0 0 := ⟨cInt.zero_mem, le_rfl, le_rfl⟩
  cases r with
  | blank => exact Trail.skip h hi latch_blank
  | band n => exact Trail.skip h hi (latch_band n)
  | mark =>
    -- License independent of tag (zero amplitude and tier 0)
    obtain ⟨-, -, k, t, u⟩ := mark.license g h' hb
    exact Trail.idle (mark.shear g (tag c) 0) h hi latch_mark
      ⟨fun _ _ => rfl, fun _ _ => rfl, k, t, u⟩ rfl
  | chop j =>
    unfold PathTo
    rw [exit, (tag c).F_succ, (tag c).pull_succ]
    refine Trail.latch ((tag c).stroke j) h hi (latch_chop j) ?_
    rw [prior, ite_eq_right (chop_ne j)]
    exact (chop j).license g h' hb

theorem path (i : ES) : PathTo g c i (role i).tier := by
  induction i using Fin.induction with
  | zero => exact Trail.root
  | succ i h =>
    rw [succession]
    apply step g hd
    · rw [slot_role]; rfl
    · rwa [slot_role]

end Role

theorem performance (hg : layout.Paves g) (i) (c) (hc : c ∈ layout.seats i) :
    Script (signal g) i c (script i c) := by
  have hd := tag_here hc
  have license := (role i).license g hd (seat_job hc)
  have fees := (role i).fees hg hd (seat_job hc)
  rw [slot_role] at license fees
  exact ⟨_, _, _, Role.path g hd i, license, fees, rfl⟩

end

/-! ## Invoices

Here is the exact bookkeeping. Even before replay in
the actual slots, we have stress scripts for the seats.
Put multipliers on these and sum: they must pay the
entire claim (through the trade payout theorem). -/

/-- Job's earnings. -/
def Role.award (r : Role) (g q x t) (d : Tag) (b) :=
  (wage r.slot ^ 2 * r.bid g q d b x * r.amp g d b x ^ 2 * g.mass r.slot) • r.item d b x t

/-- Sum for one tag. -/
def Role.receipt (r : Role) (g q x t d) :=
  isum r.lo r.hi (r.award g q x t d)

/-- On actual seats (the marker uses fewer tags). -/
def invoice (g : Paver) (q) (i : ES) (x t) :=
  (layout.table i).total (fun c =>
    g.share (signal g) i x (fun c => wage i ^ 2 * bid g q i c x) c • script i c x t)

theorem Role.receipt_mark (g q x t d) : mark.receipt g q x t d = 0 := by
  unfold receipt award
  simp [amp]

theorem Role.receipt_blank (g q x t d) : blank.receipt g q x t d = 0 := by
  unfold receipt award
  simp [amp]

theorem invoice_eq (g q i x t) :
    invoice g q i x t = total ((role i).receipt g q x t) := by
  unfold invoice total
  apply Finset.sum_congr rfl
  intro k _
  have receipt (e) :
      (role i).receipt g q x t ⟨k, e⟩ = isum (layout.lo i) (layout.hi i) fun b =>
        g.share (signal g) i x (fun c => wage i ^ 2 * bid g q i c x) (k, e, b) •
        script i (k, e, b) x t := by
    unfold Role.receipt Role.award
    rw [slot_role]
    rfl
  dsimp only [Layout.table, subtotal]
  simp only [← receipt]
  by_cases h : i = 0
  · subst i
    simp [show role 0 = mark from rfl, Role.receipt_mark]
  rw [card_pos h]

theorem invoice_zero (g) (hq : q.principal = 0) (i) (hi : latch i) (x t) :
    invoice g q i x t = 0 := by
  apply Table.eq_zero
  intros
  simp [Paver.share, latch_bid g q i hi, hq]

/-- What a band yields beyond the circular component. -/
def Tag.surplus (d : Tag) (g q n x t) :=
  (gardenA x ^ 2 * (d.special g n).ask q x) • d.atomPay n (d.spot n) long x t

theorem Tag.surplus_last :
    d.surplus g q 4 x t = q.rider long d x t := rfl

omit p [Farm] [Plan] in
/-- Wage, amp and mass cancel the bid scaling exactly. -/
private theorem price_eq {w f k r a v m : 𝓡}
    (hk : 0 < k) (h : w ^ 2 * m * r ^ 2 = 1) :
    w ^ 2 * (f / k) * (r * a * v * csqrt k) ^ 2 * m = a ^ 2 * (v ^ 2 * f) := by
  rw [mul_pow, sq_csqrt hk.le, mul_pow, mul_pow]
  rw [mul_right_comm, mul_right_comm (w ^ 2), mul_right_comm, mul_assoc, mul_assoc _ k,
    mul_comm k, div_mul_cancel₀ _ hk.ne']
  simp only [mul_assoc]
  rw [← mul_assoc, ← mul_assoc, h, one_mul]

omit [Farm] in
theorem Wish.ask_secure (w : Wish) (n b a) :
    (w.secure n b a).ask q x =
      q.principal * payment n b + rim n b ^ 2 * a * w.ask q x := by
  dsimp only [ask, secure, payment]
  rw [mul_add, mul_left_comm _ q.principal]
  simp only [mul_assoc]

section
variable [Planned]

namespace Role
variable (hd : d.Here) (hx : x ∈ Journey.W)
include hd hx

/-- Here the spend of a strong slot and the cost charged against its
net correction cancel out, leaving payment for the correction itself. -/
theorem surplus_cast (i : Step) :
    d.surplus g q i.castSucc x t + (chop i).receipt g q x t d =
      q.share x • d.feePay i x t := by
  rw [receipt]
  dsimp only [lo, hi]
  rw [isum_singleton cInt.zero_mem]
  rw [Tag.surplus, d.special_cast, d.spot_cast, Tag.feePay]
  dsimp only [Wish.ask, award, amp, bid, item, tier, key, Trade.share]
  rw [hd.amp i hx, mul_pow, ← add_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [Pi.one_apply, one_pow, one_mul,
    mul_right_comm, mul_right_comm (wage _ ^ 2), mul_comm _ q.principal,
    mul_mul_mul_comm q.principal, ← mul_assoc, mul_comm _ q.principal, mul_sub]
  exact sub_add_cancel ..

end Role

variable [Separated p] [SectorTheory] [Kit] [YardLaws]
variable (hg : layout.Paves g) (hx : x ∈ Journey.W) (ht : t ∈ long.U)

namespace Role
variable (hd : d.Here)
include hg hx hd

theorem band_award {n b} (hb : b ∈ slopes n) :
    (band n).award g q x t d b =
      q.share x • payment n b • d.atomPay n (plain b) long x t +
        if b = d.attach n then d.surplus g q n x t else 0 := by
  dsimp only [award, item, tier, key, bid, amp, slot, Wish.bid]
  rw [price_eq ((hd.funded hg hb).pos hx) (reward_eq hg _),
    ← Wish.ask, Tag.pick, Tag.wish, Tag.surplus, Trade.share,
    mul_comm q.principal, smul_smul, mul_assoc]
  by_cases e : b = d.attach n
  · subst b
    simp only [true_and, ↓reduceIte]
    split
    · rename_i hc
      have hzero : rim n (radius n) = 0 := (range_ok n).rim_zero
      rw [Tag.attach, ite_eq_right hc, payment, hzero]
      simp
    · rename_i hc
      replace hc := not_not.mp hc
      have key : plain (d.spot n).j = d.spot n := by rw [plain, ← hc]
      rw [Wish.ask_secure, Tag.attach, ite_eq_left hc, key, rim_key n (hd.spot_keys n),
        one_pow, mul_one, one_mul, mul_add, add_smul]
  · simp [e, Wish.ask_secure]

include ht

theorem band_receipt (n) :
    (band n).receipt g q x t d = q.share x • d.shelf n x t + d.surplus g q n x t := by
  let f b := payment n b • d.atomPay n (plain b) long x t
  have shelf := hd.shelf hx n
  have hf : NearlyInternalOn f (slopes n) := shelf.slice ht
  let spot b := if b = d.attach n then d.surplus g q n x t else 0
  have hs : NearlyInternalOn spot (slopes n) := NearlyInternalOn.ite_int_eq .id (.const _)
    (fun _ h => h.1) (fun _ _ => (hd.attach n).1) (.const _) (.const 0)
  rw [shelf.eq t ht, ← isum_smul hf, ← (isum_eq_single (f := spot) (hd.attach n)
    (fun _ _ e => ite_eq_right e)).trans (ite_eq_left rfl),
    ← isum_add ((NearlyInternalOn.const _).smul hf) hs]
  exact isum_congr (fun _ hb => band_award hg hx hd hb)

theorem tag_total :
    ∑ i, (role i).receipt g q x t d = q.due d x t := by
  rw [sum_slots (fun r => r.receipt g q x t d), receipt_mark, receipt_blank, zero_add, zero_add,
    Trade.due, hd.inventory hx ht, smul_add]
  simp only [band_receipt hg hx ht hd, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [add_assoc, add_assoc, add_right_inj, Fin.sum_univ_castSucc,
    show Fin.last 4 = (4 : Tier) from rfl, Tag.surplus_last,
    add_right_comm, ← Finset.sum_add_distrib]
  simp only [surplus_cast hd hx, ← Finset.smul_sum]

end Role

include hg in
theorem Trade.Good.pays_of_invoice (hq : q.Good) {f}
    (hf : ∀ x ∈ Journey.W, ∀ t ∈ long.U, f (t, x) = ∑ i, invoice g q i x t) :
    Pays f q.claim := by
  refine hq.pays (fun x hx t ht => ?_)
  have ni (r : Role) : Joint (r.receipt g q x t) := by
    intro k
    apply NearlyInternalOn.isum
    let h : Fleet ((book k).tags ×ˢ r.room) r :=
      ⟨⟨k, Prod.fst, NearlyInternalOn.id.fst, fun _ h => h.1⟩, fun _ => x, Prod.snd,
        ⟨.const _, fun _ _ => hx⟩, NearlyInternalOn.id.snd, fun _ h => h.2⟩
    exact ((((NearlyInternalOn.const _).mul (h.bid hg hq)).mul ((h.amp g).pow 2)).mul
      (.const (g.mass r.slot))).smul (h.item ht)
  simp only [hf x hx t ht, invoice_eq]
  rw [← total_sum (fun i => ni (role i))]
  exact total_congr (fun _ hd => Role.tag_total hg hx ht hd)

end

end

/-! ## Selling

A successful performance is billed by the island replay theorem.
Thus both the static and variable dials pay out on their invoices. -/

theorem group : slots = Finset.univ.image embE := by
  ext i
  simp only [slots, Finset.mem_filter_univ, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hi
    obtain ⟨j, rfl⟩ := below_cut hi
    exact ⟨j, rfl⟩
  · rintro ⟨i, rfl⟩; exact post_le i

theorem sum_group {X : Type} [AddCommMonoid X] (f : Slot 16 → X) :
    ∑ i ∈ slots, f i = ∑ i, f (embE i) := by
  rw [group]
  exact Finset.sum_image (Fin.castAdd_injective ..).injOn

section
variable [Scale] [p : Params]

section
wvariable HasStageBounds

theorem wage_formula (i) :
    Tension.freq ^ 2 * banner.ell (embE i).castSucc ^ 2 = wage i ^ 2 := by
  rw [HasStageBounds.surface.ell]
  change _ * EP.terms.ell _ ^ 2 = _
  rw [EP.ell_E, wage, mul_pow]

end

wvariable Farm StageGeometry Calendar Plan BufferedCylinder.Day BufferedCylinder.Hall

variable {g : Paver} {q : Trade} {d : Tag} {x : AsymptoticVector3} {t : 𝓡}

/-- A successful performance. -/
structure Company (g : Paver) (u : Isle world 16) : Prop where
  cast : Cast layout g (signal g) script
  staged : Show layout g (signal g) script u

namespace Company

variable {u : Isle world 16}

variable (h : Company g u)
include h

theorem ready : u.Ready banner (pantry .proto) terms (p.B 330) cut :=
  h.staged.ready .proto

theorem heard (i : ES) : g.Heard layout (signal g) banner i :=
  h.cast.heard .proto i

theorem begin_slot (i) : u.start ≤ (embE i).castSucc :=
  h.staged.start.le.trans (Fin.zero_le _)

wvariable Datebook Tracks
variable [Isle.Theory]

/-- The invoice is paid by the slot's leading stress, provided
dial values are set as multiples of the bids. -/
theorem pay (hx : x ∈ Journey.W) (ht : t ∈ long.U)
    (i : ES) (z y : 𝓡) (e : z * y = wage i ^ 2)
    {f} (hf : banner.Ratchet (embE i) f)
    (hp : g.Pays layout (signal g) i x f (fun c => y * bid g q i c x)) :
    z • world.draw (u.blast (embE i) f) (t, x) = invoice g q i x t := by
  have hx' : x ∈ world.W := Datebook.W.symm ▸ hx
  have ht' : t ∈ world.U := Tracks.U.symm ▸ ht
  have fit := (h.ready _ (h.begin_slot i) (post_le i)).issue.fits
  have bk := h.ready.book (h.begin_slot i) (post_le i) hx'
  rw [← Pi.smul_apply, ← map_smul, ← u.blast_smul fit hf]
  rw [world.draw_apply _ (show (t, x).2 ∈ world.W from hx')]
  have nice := (hf.smul z).toNice
  exact bk.collect nice (h.staged.bill i hx nice (fun c θ hc he => by
    rw [Pi.smul_apply, hp c θ hc he, smul_eq_mul, ← mul_assoc, e])) 0 ht'

variable [HasStageBounds] [Planned] [Separated p] [SectorTheory] [Kit] [YardLaws]

theorem bias :
    Pays (Tension.freq ^ 2 • world.draw (u.lot banner slots 0)) Trade.static.claim := by
  refine Trade.static_good.pays_of_invoice h.cast.paver (fun x hx t ht => ?_)
  rw [Pi.smul_apply, Isle.lot, sum_group, map_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, map_smul, Pi.smul_apply, smul_smul, wage_formula,
      (h.ready.slot (h.begin_slot i) (post_le i)).offer_zero]
  refine h.pay hx ht i _ 1 (mul_one _) Banner.Ratchet.one ?_
  intro _ _ hc _
  simp [static_bid h.cast.paver hx hc.1]

/-- Selling any trade without principal. -/
theorem sale (hq : q.Good) (free : q.principal = 0) :
    ∃ r, banner.Affordable slots (fun _ => speed) r ∧
      Pays (world.draw (u.returnLot banner slots r)) q.claim := by
  let y := Tension.freq ^ 2
  let d i c x := y * bid g q i c x
  let r i := g.mix layout i (d i)
  have hs i : layout.Smooth banner i (d i) speed := by
    have a : ‖y‖ = pr 430 ^ 2 := by rw [norm_pow, norm_cpowN]
    simpa only [speed, d, a] using bids HasStageBounds.W HasStageBounds.surface h.cast.paver hq i y
  have money i := (h.heard i).mix (hs i)
  refine ⟨PolarPhase.append r 0, ?_, hq.pays_of_invoice h.cast.paver ?_⟩
  · rw [group]
    intro i hi
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
    rw [append_embE]
    exact ⟨(money i).1, (money i).2.1⟩
  intro x hx t ht
  rw [Isle.returnLot, sum_group, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, append_embE, Isle.reply, h.staged.weak]
  split
  · exact h.pay hx ht i _ y ((mul_comm ..).trans (wage_formula _))
      (money i).1 ((money i).2.2 x (HasStageBounds.W.symm ▸ hx))
  · rename_i hi
    rw [invoice_zero g free i (by simpa using hi), map_zero, Pi.zero_apply, smul_zero]

end Company

end

public section

theorem mkWick :
    WStep (YardLaws HarmonicTransfer.FarApart Planned) (Garland WickOK : Grant) := by
  filter_upwards
  intros
  let g := Stake.plan layout
  have hg : layout.Paves g := Stake.paves layout_valid
  let : Garland := ⟨g.garland layout⟩
  refine ⟨inferInstance, ⟨fun _ => rfl, Weaving.good layout_valid hg⟩, ⟨?_⟩⟩
  exact ⟨g, hg, rfl⟩

theorem deploy [Kit] [Geo.SectorTheory]
    [Isle.Theory] [Chamber.Theory] :
    WStep (YardLaws HarmonicTransfer.FarApart Planned Grant Hung
      HasStageBounds Datebook Shape Tracks Anchored) (Circle : Sold) := by
  filter_upwards
  intros
  obtain ⟨g, hg, e⟩ := Grant.witness
  have cast : Cast layout g (signal g) script := by
    refine ⟨hg, ?_, performance hg⟩
    intro s
    have hs := Shape.surface s
    have hw : (flag s).W = yard 8 := HasStageBounds.W
    have core : yard 6.05 ⊆ (flag s).core := by
      simp only [flag]; split
      · rw [Datebook.core]
      · rw [HasStageBounds.core]
        exact yard_mono (by norm_num)
    refine Weaving.hear layout_valid hg hw hs.uses core (Kit.ep hs).ok ?_ (sends hw hs hg)
    rw [← e]
    exact Hung.uses
  obtain ⟨u, hu⟩ := Replay.replay cast
  let : Circle := ⟨u⟩
  have h : Company g isle := ⟨cast, hu⟩
  exact ⟨inferInstance, {
    deployment := hu.toDeployment
    bias := Trade.static_claim ▸ h.bias
    bias_extra := Trade.static_good.extra
    extra := wide
    sells {k v} hv := Trade.order_claim k v ▸ h.sale (Trade.order_good hv) rfl
  }⟩

end
end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
