module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.CircularReserveThroughTag
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.EReserve

/-!
# Payouts

Paper III §§RO, RE. Pricing to verify the E sales contract
(`Sold`) through exact **long** invoices. What must be
delivered per tag is a share of the circular reserve
plus the payout of the pulse with the specified weights.

At each tag:
* long payout due = shared reserve plus weighted pulse
* short claim = close to same, but with
  a perfect circle in place of the reserve

Sum over tags:
* long bound as required
* closeness to the overall short claim
* short claim = foundation plus pulse responses
  (as scaled for this trade)

The short responses of the slow book also file
with the extra halo of time width.

### Trade convention

Same calculation for

* the static bill (the `bias` in `Sold`),
* dial responses (`sells`).

Principal buys foundation; the pulse bill buys the pulse responses.
The static purchase has unit principal and the full static pulse bill.
We work in units of the bill, i.e. **after** multiplying
by λ². Thus in selling dial responses in ordinary units
we will just inflate the dials by λ².
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

open Journey Pulse Material Geo

variable [Scale] [Plan]

/-! ## Sum over tags -/

section

def subtotal (k : Bool) (f : Tag → AsymptoticMatrix3) :=
  isum 0 ((book k).size - 1) (fun e => f ⟨k, e⟩)

def total (f : Tag → AsymptoticMatrix3) := ∑ k, subtotal k f

def Joint (f : Tag → AsymptoticMatrix3) :=
  ∀ k : Bool, NearlyInternalOn (fun e => f ⟨k, e⟩) (book k).tags

variable {f g : Tag → AsymptoticMatrix3}

theorem total_congr (h : ∀ d : Tag, d.Here → f d = g d) : total f = total g :=
  Finset.sum_congr rfl fun _ _ => isum_congr (fun _ h' => h _ h')

theorem total_sub (hf : Joint f) (hg : Joint g) :
    total (fun d => f d - g d) = total f - total g := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => isum_sub (hf k) (hg k)

theorem total_add (hf : Joint f) (hg : Joint g) :
    total (fun d => f d + g d) = total f + total g := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => isum_add (hf k) (hg k)

theorem total_sum {ι : Type} {f : ι → Tag → AsymptoticMatrix3}
    (h : ∀ i, Joint (f i)) (s : Finset ι) :
    total (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, total (f i) := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => isum_finsetSum fun i _ => h i k

variable [p : Params] [Farm] [Planned]

theorem size_tags (k) :
    isize 0 ((book k).size - 1) = (book k).size :=
  isize_zero (Planned.valid k).integer (Planned.valid k).pos.le

theorem total_const (v : AsymptoticMatrix3) : total (fun _ => v) = count • v := by
  simp only [total, subtotal, Fintype.sum_bool, isum_const, size_tags]
  rw [add_comm, count, add_smul]

variable [Separated p] {A : ℝ}

theorem lineExtensionBound_subtotal (k : Bool)
    {S : MovingDomain.Sheet 𝓡} {f : Tag → 𝓡 → AsymptoticMatrix3}
    (hn : NearlyInternalOn (fun p => f ⟨k, p.2⟩ p.1) (S.dom ×ˢ (book k).tags))
    (ha : 0 ≤ A) (hf : ∀ d : Tag, d.fast = k → d.Here → MovingDomain.LineExtensionBound S (f d) A) :
    MovingDomain.LineExtensionBound S (fun z => subtotal k (fun d => f d z)) (pr 330 * A) := by
  refine (LineExtensionBound.isum (f := fun z e => f ⟨k, e⟩ z) hn ha
    (fun _ h => hf _ rfl h)).mono ?_
  rw [size_tags]
  trop [ha, (Planned.valid k).size]

theorem total_fare {f : Tag → 𝓡 → AsymptoticMatrix3}
    (hn : ∀ k, NearlyInternalOn (fun p => f ⟨k, p.2⟩ p.1) (MovingDomain.slit ×ˢ (book k).tags))
    (ha : 0 ≤ A) (hf : ∀ d : Tag, d.Here → Fare (f d) A) :
    Fare (fun z => total (fun d => f d z)) (pr 330 * A) :=
  LineExtensionBound.sum (by trop [ha]) fun k _ =>
    lineExtensionBound_subtotal k (hn k) ha (fun d _ => hf d)

end

/-! ## Bills -/

structure Trade where
  principal : 𝓡
  bill : Bool → Weights

namespace Trade

def static : Trade := ⟨1, fixedBill⟩

def order (k : Bool) (v : Weights) : Trade := ⟨0, fun k' => if k' = k then v else 0⟩

end Trade

variable [Farm] {x : AsymptoticVector3}

def tagList (k) : Tags (book k).tags :=
  ⟨k, id, .id, fun _ h => h⟩

theorem single (k) (hx : x ∈ Journey.W) : Labels (book k).tags (fun _ => x) :=
  ⟨.const _, fun _ _ => hx⟩

namespace Tag
variable (d : Tag)

abbrev taper := Reserve.taper d.fast
abbrev bill (q : Trade) := q.bill d.fast d.index

def portion (q : Trade) (x) := d.taper x ^ 2 * d.bill q x
def weight (q : Trade) (x) := gardenA x ^ 2 * d.portion q x

theorem weight_eq (q : Trade) (x) :
    d.weight q x = multiplier d.fast x * d.bill q x := by
  simp only [weight, portion, taper, multiplier, mul_pow]
  rw [← mul_assoc, mul_comm (gardenA x ^ 2)]

end Tag

variable [p : Params]

namespace Trade
variable (q : Trade)

structure Good : Prop where
  price : ‖q.principal‖ ≤ 1
  pulse (k) : Allows k (q.bill k)

private theorem free (k) : Allows k 0 := by
  refine ⟨⟨.const _, fun _ _ => (LineExtensionBound.zero _).mono
    (Real.exp_pos _).le⟩, ?_⟩
  intros; simp only [Pi.zero_apply, norm_zero]; positivity

theorem static_good [Planned] [Separated p] : static.Good := by
  refine ⟨norm_one.le, fun k => ?_⟩
  have h := Planned.paid k
  change Allows k (fixedBill k)
  exact {
    paid := ⟨h.ni, fun _ hi => (h.loan _ hi).restrict ⟨.rfl, fun _ => tips_ball⟩⟩
    relative _ _ _ _ _ := by trop
  }

theorem order_good {k v} (h : Allows k v) : (order k v).Good := by
  refine ⟨by simp [order], ?_⟩
  intro k'
  simp only [order]
  split
  · subst k'; exact h
  exact free _

def share (x) := q.principal * gardenA x ^ 2

/-- Total claim on the short journey. -/
def claim (x) (t) :=
  q.principal • foundation x t + ∑ k, response k (q.bill k) x t

def rider (j : Journey) (d : Tag) (x) (t) := d.weight q x • d.pulse j x t

/-- Long amount due, per tag. -/
def due (d : Tag) (x) (t) :=
  q.share x • d.reserve 0 long x t + q.rider long d x t

def backing (x) (t) := q.share x • pot 0 • short.circle x t

/-- Short claim, per tag. -/
def aim (d : Tag) (x) (t) := q.backing x t + q.rider short d x t

theorem response_zero (k x t) : response k 0 x t = 0 := by
  simp [response, Book.response]

theorem order_claim (k v) : (order k v).claim = response k v := by
  funext x t
  cases k <;> simp [claim, order, response_zero]

variable [Planned]

theorem static_claim :
    static.claim = foundation + response false (fixedBill false) := by
  funext x t
  simp [claim, static, Planned.blank, response_zero]

theorem combine (x t) : count • q.backing x t = q.principal • foundation x t := by
  rw [backing, smul_smul, smul_smul, mul_comm count, mul_assoc, pot_root,
    mul_div_cancel₀ _ count_pos.ne', share, mul_assoc, foundation, smul_smul,
    mul_comm (gardenA x ^ 2)]

end Trade

section
variable [Separated p]

omit [Plan] in
theorem Ticket.book {j : Journey} {l : Line} {r} (h : Ticket j true l r) (d : Tag) :
    Ticket j d.fast l r := by
  cases d.fast
  · exact h.widen
  · exact h

theorem Stamp.book {l : Line} {r : ℝ} (h : Stamp true l r) (d : Tag) :
    Stamp d.fast l r :=
  ⟨h.ticket.book _, h.after, h.fixed⟩

omit [Plan] in
theorem Ticket.arc_ni {j : Journey} {fast : Bool} {l : Line} {r : ℝ}
    {D : Set 𝓡} {f : 𝓡 → History}
    (k : Ticket j fast l r) (h : PathsNI j D (fun _ => l.x) f) :
    NearlyInternalOn (fun p => f p.2 l.x (l.T p.1)) (MovingDomain.slit ×ˢ D) := by
  refine h.ni.comp (f := fun q : 𝓡 × 𝓡 => (q.2, l.T q.1)) ?_
    (fun _ h => ⟨h.2, k.in_time h.1⟩)
  unfold Line.T
  fun_prop

end

variable [Planned]

namespace Trade.Good
variable {q : Trade} (hq : q.Good) {d : Tag}
include hq

theorem share (hx : x ∈ Journey.W) : ‖q.share x‖ ≤ 1 := by
  unfold Trade.share
  trop [Planned.garden.bound hx, hq.price]

theorem weight (hd : d.Here) (hx : x ∈ Journey.W) : ‖d.weight q x‖ ≤ pr 365.5 := by
  have a := Planned.garden.bound hx
  have b := (Planned.taper_price d.fast).bound hx
  rw [Tag.weight_eq, multiplier, Tag.bill]
  trop [a, b, ((hq.pulse d.fast).paid.loan d.index hd).bound hx]

end Trade.Good

/-! ## Joint regularity -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X} {x : X → AsymptoticVector3}

namespace Tags
variable {q : Trade}
variable (d : Tags D) (hx : Labels D x)
include hx

theorem taper : NearlyInternalOn (fun i => (d i).taper (x i)) D :=
  (Planned.taper_price d.fast).ni.comp hx.ni hx.mem

omit [Planned] in
theorem bill (hq : q.Good) : NearlyInternalOn (fun i => (d i).bill q (x i)) D :=
  d.flow hx (hq.pulse d.fast).paid.ni

theorem weight (hq : q.Good) : NearlyInternalOn (fun i => (d i).weight q (x i)) D :=
  ((Planned.garden.ni.comp hx.ni hx.mem).pow 2).mul
    (((d.taper hx).pow 2).mul (d.bill hx hq))

end Tags

end

variable [Separated p] [Kit]
variable {q : Trade} {j : Journey} {t : 𝓡} {l : Line} {r : ℝ}

namespace Trade.Good

section

variable (hq : q.Good) (hx : x ∈ Journey.W)
include hq hx

theorem rider_ni (hj : Trip j) (k) :
    PathsNI j (book k).tags (fun _ => x) (fun i => q.rider j ⟨k, i⟩) :=
  ((tagList k).pulse (single k hx) hj).weighted
    (c := fun i => (tagList k i).weight q) ((tagList k).weight (single k hx) hq)

theorem due_ni (k) :
    PathsNI long (book k).tags (fun _ => x) (fun i => q.due ⟨k, i⟩) :=
  (((tagList k).reserve (single k hx) long_trip 0).weighted
    (c := fun _ => q.share) (.const _)).add (hq.rider_ni hx long_trip k)

/-! ## The short claim -/

theorem responds (ht : t ∈ short.U) (k) :
    response k (q.bill k) x t = subtotal k (fun d => q.rider short d x t) := by
  let f e := q.bill k e x • (Tag.mk k e).pulse short x t
  have hn : NearlyInternalOn f (book k).tags :=
    ((tagList k).bill (single k hx) hq).smul
      (((tagList k).pulse (single k hx) short_trip).at_time ht)
  unfold response Book.response
  refine Eq.trans (congrArg (multiplier k x • ·)
    (isum_congr (g := f) (fun e _ => ?_))) ?_
  · dsimp only [f]
    rw [Tag.pulse_eq]
    rfl
  refine (isum_smul hn _).symm.trans (isum_congr (fun e _ => ?_))
  dsimp only [rider, f]
  rw [Tag.weight_eq, smul_smul]

theorem claim_eq (ht : t ∈ short.U) :
    q.claim x t = total (fun d => q.aim d x t) := by
  dsimp only [claim, aim]
  have h : Joint (fun d => q.rider short d x t) :=
    fun k => (hq.rider_ni hx short_trip k).at_time ht
  rw [total_add (fun _ => .const _) h, total_const, combine]
  simp only [hq.responds hx ht]
  rfl

end

/-! ## Bounds along the temporal arcs -/

variable (hq : q.Good)
include hq

theorem aim_arc (h : Stamp true l r) (i) :
    NearlyInternalOn (fun p => q.aim ⟨i, p.2⟩ l.x (l.T p.1))
      (MovingDomain.slit ×ˢ (book i).tags) := by
  have k := h.other
  have a : NearlyInternalOn (fun z => short.circle l.x (l.T z)) MovingDomain.slit := by
    simpa only [l.temporal h.fixed] using! k.base.circle.ni
  have b : NearlyInternalOn (fun p => q.backing l.x (l.T p.1)) (MovingDomain.slit ×ˢ (book i).tags) :=
    ((NearlyInternalOn.const _).smul ((NearlyInternalOn.const _).smul a)).liftLeft
  have a := k.arc_ni (hq.rider_ni k.space short_trip i)
  exact b.add a

variable [SectorTheory] [YardLaws]
variable {d : Tag}

theorem due_price (hd : d.Here) (k : Ticket long true l r) (hv : l.v = 0) :
    Fare (fun z => q.due d l.x (l.T z)) (pr 400 / r ^ 4) := by
  have a := (hd.balance 0).far.fare (k.book d)
  have b := hd.pulse.far.fare (k.book d)
  simp only [l.temporal hv] at a b
  refine (((LineExtensionBound.const _ (q.share l.x)).smul a).add
    ((LineExtensionBound.const _ (d.weight q l.x)).smul b)).mono ?_
  trop [k.one, hq.share k.space, hq.weight hd k.space, bounds 0]

theorem discrepancy (hd : d.Here) (h : Stamp true l r) :
    Fare (fun z => q.due d l.x (l.T z) - q.aim d l.x (l.T z)) (pr 340)⁻¹ := by
  have k := h.book d
  have a := ((hd.balance 0).gap k).add ((hd.balance 0).accurate k.other k.fixed)
  have b := hd.pulse.gap k
  simp only [l.temporal h.fixed] at a b
  refine ((((LineExtensionBound.const _ (q.share l.x)).smul a).add
    ((LineExtensionBound.const _ (d.weight q l.x)).smul b)).mono ?_).congr ?_
  · trop [h.one, hq.share h.ticket.space, hq.weight hd h.ticket.space, bounds 0, tiny_bounds 0]
  · intro z _
    dsimp only [due, rider, aim, backing]
    rw [add_sub_add_comm, sub_add_sub_cancel, smul_sub, smul_sub]

/-- It suffices that the earnings are the total of these dues. -/
theorem pays {f} (hf : ∀ x ∈ Journey.W, ∀ t ∈ long.U,
    f (t, x) = total (fun d => q.due d x t)) :
    Pays f q.claim where
  price x hx t ht w hw := by
    let l := Line.day x t w
    have k : Ticket long true l (long.depth t) := long_trip.day hx ht hw
    refine ((total_fare (f := fun d z => q.due d l.x (l.T z))
      (fun i => k.arc_ni (hq.due_ni hx i)) ?_
      (fun _ hd => hq.due_price hd k rfl)).mono ?_).congr (fun _ hz => hf _ hx _ (k.in_time hz))
    all_goals trop [k.one]
  accuracy x hx t ht ha w hw := by
    have h : Stamp true (Line.day x t w) (long.depth t) :=
      ⟨long_trip.day hx (Planned.long_cross.common ht) hw, ha, rfl⟩
    let l := Line.day x t w
    have due i := h.ticket.arc_ni (hq.due_ni hx i)
    have aim i := hq.aim_arc h i
    refine ((total_fare (f := fun d z => q.due d l.x (l.T z) - q.aim d l.x (l.T z))
      (fun i => (due i).sub (aim i)) (by tfast)
      (fun _ hd => hq.discrepancy hd h)).mono (by tfast)).congr ?_
    intro z hz
    change f (l.T z, x) - q.claim x (l.T z) = _
    rw [hf _ hx _ (h.ticket.in_time hz), hq.claim_eq hx (h.other.in_time hz)]
    symm
    apply total_sub
    · exact fun i => (hq.due_ni hx i).at_time (h.ticket.in_time hz)
    · exact fun i => (aim i).holdLeft hz

theorem extra : WideFiled (response false (q.bill false)) := by
  intro x hx
  have hn := (hq.rider_ni hx short_trip false).ni.swapPair
  refine ((lineExtensionBound_subtotal false (f := fun d t => q.rider short d x t) hn
    (show 0 ≤ pr 400 by tfast) ?_).mono (by tfast)).congr (fun _ ht => hq.responds hx ht false)
  intro d hk hd
  refine LineExtensionBound.mk' (by tfast) ?_ ?_
  · exact (NearlyInternalOn.const _).smul (hd.pulse.near.joint.along hx)
  intro t w hw
  have ht : t ∈ short.U := hw.mem
  have hwd : w ∈ short.width d.fast t := by
    rw [hk]
    rcases hw.dir with h | rfl
    · exact h
    · exact (Planned.short_ok.band false).zero ht
  have k := short_trip.day hx ht hwd
  have a := hd.pulse.near.fare k
  simp only [Line.day_X] at a
  exact ((LineExtensionBound.const _ _).smul a).mono (by trop [hq.weight hd hx, k.one])

end Trade.Good

variable [SectorTheory] [YardLaws]

theorem wide {v} (h : Allows false v) : WideFiled (response false v) :=
  (Trade.order_good h).extra

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
