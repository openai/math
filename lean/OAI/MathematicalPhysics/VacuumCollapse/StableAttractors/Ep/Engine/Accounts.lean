module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine.StepKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Paying for propagation losses

Accounting part of the interior engine (EIClose, EHits).
We prove the stability estimate for one step. This takes as
ingredients the nominal inverse properties (including the
special estimates with gains), Taylor/cleanliness calculations,
and the interaction bound for a peeled input (`Hits`).

Strategy:
* For the residual (part of the input besides slot) we track
  a pair of estimates: before and after propagation. Small
  in this sense suffices to maintain the iteration.
* Decompose the step's *whole* input, including base
  interference, as slot + primary + residual. The two-hit
  argument controls the cost of quadratic terms as residuals
  by checking pairwise interactions of response terms
  (after decomposing the residual response further).
  This deals with the critical part of nonlinear feedback.
* The decomposition of the response also yields the test
  needed to control interference changes.
* Higher terms are crude. Cleanliness via the approximate
  equation.

Estimates SB, FB below are state and field band estimates
(with width and cost parameter, the latter a **growth** exponent),
always at reserve `root`. We want the same cap x at input
and output; we can work internally with some slightly larger
widths thanks to renewal.

`Box` (StepKit) holds all ingredients, e.g. `Box.feedback` for
Taylor estimates and cleanliness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Price
open ER Fourth.WTest
open State (field)

variable [Epoch]

local notation "priced" => (by price only)

abbrev SB (x i : ℝ) (u : ℋ XState) := engineV.Band root x i u
abbrev FB (x i : ℝ) (f : ℋ TenF) := Ω.Band root x i f

/-! ## Keeping track of payments -/

/-- A joint band estimate on the source and its response.
This records all charges incurred for this input. -/
structure Ticket (x i j : ℝ) (f : ℋ TenF) : Prop where
  top : x ≤ 1
  src : FB x i f
  pay : SB x j (respond (field f))

section
variable {x y i j i' j' : ℝ} {f g : ℋ TenF}

lemma Ticket.congr (hf : Ticket x i j f) (he : Ev (f = g)) : Ticket x i j g :=
  ⟨hf.top, hf.src.congr he, hf.pay.congr (by evt [he]; rw [he])⟩

lemma Ticket.widen (hf : Ticket x i j f) (hw : x ≤ y) (hy : y ≤ 1) :
    Ticket y i j f :=
  ⟨hy, hf.src.widen hw, hf.pay.widen hw⟩

lemma Ticket.grow (hf : Ticket x i j f) (hi : i ≤ i') (hj : j ≤ j') :
    Ticket x i' j' f :=
  ⟨hf.top, hf.src.grow hi, hf.pay.grow hj⟩

lemma Ticket.cap (hf : Ticket x i j f) : engineV.Cap 1 (field f) :=
  .field (hf.src.cap.mono hf.top)

variable [Box]

lemma Ticket.of_null (hx : x ≤ 1) (hf : Ω.Null f) : Ticket x i j f :=
  ⟨hx, hf.band, (Box.inv.response.null (.field hf)).band⟩

lemma Ticket.respond_add (hf : Ticket x i j f) (hg : Ticket x i j g) :
    engineV.Null (respond (field (f + g)) - (respond (field f) + respond (field g))) := by
  simp only [State.field_add]
  exact Box.inv.response.add hf.cap hg.cap

lemma Ticket.add (hf : Ticket x i j f) (hg : Ticket x i j g) :
    Ticket x i j (f + g) :=
  ⟨hf.top, hf.src.add hg.src,
   (hf.respond_add hg).band.of_sub (hf.pay.add hg.pay)⟩

lemma Ticket.of_sub (h : Ticket x i j (f - g)) (hg : Ticket x i j g) : Ticket x i j f :=
  (h.add hg).congr (.all (sub_add_cancel ..))

lemma Ticket.smul {r : ℋ ℝ} {c : ℝ} (hf : Ticket x i j f) (hr : K.Bd c r) :
    Ticket x (c + i) (c + j) (r • f) := by
  refine ⟨hf.top, hf.src.const_smul hr, ?_⟩
  simp only [State.field_smul]
  exact (Box.inv.response.smul hf.cap ⟨_, hr⟩).band.of_sub (hf.pay.const_smul hr)

lemma Ticket.smul_unit {r : ℋ ℝ} (hf : Ticket x i j f) (hr : K.Bd 0 r) :
    Ticket x i j (r • f) :=
  (hf.smul hr).grow (zero_add _).le (zero_add _).le

lemma Ticket.sub (hf : Ticket x i j f) (hg : Ticket x i j g) :
    Ticket x i j (f - g) := by
  refine (hf.add (hg.smul_unit (K.const_bd (-1 : ℝ)))).congr ?_
  evt []
  rw [sub_eq_add_neg, neg_one_smul]

end

/-- Input residual (besides a slot). -/
abbrev Rest (x : ℝ) (f : ℋ TenF) : Prop :=
  Ticket x (-3.34 * b) (-1.83 * b) f

/-- Sufficient to cover the residual desired, including margin.
Cap tightening will be by renewal after summing all contributions. -/
abbrev Afford (f : ℋ TenF) : Prop :=
  Ticket 0.053 (-3.35 * b) (-1.84 * b) f

/-! ### Basic closure of the input ball -/

section
variable {x : ℝ} {f g : ℋ TenF}

lemma acc_iff (hx : x ≤ 1) :
    accGood x f ↔ ∃ s : ℋ TenF, Slot 0 (-uBudget) s ∧ Rest x (f - s) :=
  ⟨fun ⟨s, hs, h1, h2⟩ => ⟨s, hs, hx, h1, h2⟩,
   fun ⟨s, hs, _, h1, h2⟩ => ⟨s, hs, h1, h2⟩⟩

variable [Box]

lemma Rest.acc (hf : Rest x f) : accGood x f :=
  (acc_iff hf.top).mpr ⟨0, Box.slot.zero _, hf.congr (.all (sub_zero _).symm)⟩

lemma acc_slot (hx : x ≤ 1) (hf : Slot 0 (-uBudget) f) : accGood x f :=
  (acc_iff hx).mpr ⟨f, hf, Ticket.of_null hx
    (View.Null.zero.congr (.all (sub_self _).symm))⟩

lemma acc_add (hx : x ≤ 1) (hf : accGood x f) (hg : accGood x g) : accGood x (f + g) := by
  obtain ⟨s, hs, h⟩ := (acc_iff hx).mp hf
  obtain ⟨t, ht, h'⟩ := (acc_iff hx).mp hg
  exact (acc_iff hx).mpr ⟨s + t, Box.slot.add hs ht, (h.add h').congr (.all (sub_add_sub_comm ..))⟩

lemma acc_smul (hx : x ≤ 1) {r : ℋ ℝ} (hr : K.Bd 0 r) (hf : accGood x f) :
    accGood x (r • f) := by
  obtain ⟨s, hs, h⟩ := (acc_iff hx).mp hf
  exact (acc_iff hx).mpr ⟨r • s, Box.slot.smul hs hr, (h.smul_unit hr).congr (.all (smul_sub ..))⟩

end

variable [Ladder] [Box]

section
variable {x : ℝ} {f : ℋ TenF}

lemma acc_small (hx : eps0 ≤ x) (hf : accGood x f) : FB x (-1.69 * b) f := by
  obtain ⟨s, hs, h, _⟩ := hf
  exact ((h.add_max ((Box.slot.band hs).widen hx)).grow priced).congr
    (.all (sub_add_cancel ..))

/-! ### Crude tickets, and criteria for affordability -/

lemma crude (hx : x ∈ Set.Icc eps0 1) (hf : FB x (-3.92 * b) f) :
    Ticket x (-3.35 * b) (-1.84 * b) f :=
  ⟨hx.2, hf.grow priced,
   (Box.inv.response.band hx.1 hx.2 (.field hf)).grow priced⟩

lemma rest_crude (hx : x ∈ Set.Icc eps0 1) (hf : FB x (-4 * b) f) : Rest x f :=
  (crude hx (hf.grow priced)).grow priced priced

lemma afford_crude (hf : FB 0.053 (-3.92 * b) f) : Afford f :=
  crude priced hf

lemma afford_save {d : ℝ} (hd : d ∈ Set.Icc 0 1.3)
    (hf : FB 0.053 (-3.35 * b) f) (he : EntrySave d f) : Afford f :=
  ⟨priced, hf,
   (Box.special.save priced hd he hf).grow (by price only [hd])⟩

lemma afford_safe (hf : FB 0.053 (-3.35 * b) f) (he : NoLaunch f) :
    Afford f := by
  obtain ⟨g, hg, he₁, he₂⟩ := Box.hits.split hf he
  have t := afford_save priced hg he₁
  exact (afford_save priced (hf.sub hg) he₂).of_sub t

omit [Ladder] in
lemma renew {u : ℋ XState} {y j : ℝ} (hx : eps0 ≤ x) (hc : engineV.Cap x u)
    (hu : SB y j u) : SB x j u :=
  ⟨(Box.reg.mono ((Epoch.tiny_pos _).le.trans hx)).renew hc.h hu.h.low, hu.F, hu.M⟩

lemma Afford.acc (hx : x ∈ Set.Icc eps0 0.05) (hf : Afford f) (hc : Ω.Cap x f) :
    accGood x ((K.val ^ (0.01 : ℝ)) • f) := by
  -- Tighten to the operating cap, then spend the margin.
  have h1 : x ≤ 1 := by price only [hx]
  have t : Ticket x (-3.35 * b) (-1.84 * b) f :=
    ⟨h1, (Box.reg.mono (by price only [hx])).renew hc hf.src.low,
     renew hx.1 (Box.inv.response.cap hx.1 h1 (.field hc)) hf.pay⟩
  exact Rest.acc ((t.smul (K.pow_mag _).bd).grow priced priced)

end

/-! ## Pair costs

Two inputs *pair* if the cross term is affordable: it will give
an acceptable input residual even with the desired margin. The
two-hit check will be finished when the output pairs with itself.
-/

abbrev Sized (u : ℋ XState) := SB 0.051 (-(uBudget - 0.061)) u
abbrev Short (u : ℋ XState) := SB 0.051 (-2.295 * b) u

/-- Bounded inputs with acceptable pair cost. -/
structure Pair (u v : ℋ XState) : Prop where
  left : Sized u
  right : Sized v
  bill : Afford (crossF u v)

section
variable {u v w : ℋ XState}

omit [Ladder] in
lemma Pair.swap (h : Pair u v) : Pair v u :=
  ⟨h.right, h.left, h.bill.congr ((Box.cross.swap u v).mono fun e => congrArg Prod.fst e)⟩

omit [Ladder] in
lemma Pair.add (h : Pair u v) (h' : Pair u w) : Pair u (v + w) := by
  refine ⟨h.left, h.right.add h'.right, Ticket.of_sub ?_ (h.bill.add h'.bill)⟩
  exact Ticket.of_null h.bill.top (Box.cross.add_right h.left.cap h.right.cap h'.right.cap).h

omit [Ladder] in
lemma Pair.square (hu : Pair u u) (h : Pair u v) (hv : Pair v v) :
    Pair (u + v) (u + v) :=
  (hu.add h).swap.add (h.swap.add hv).swap

lemma cross_band {i j : ℝ} (hu : SB 0.051 i u) (hv : SB 0.051 j v) :
    FB 0.053 (i + j + 2) (crossF u v) :=
  (Box.cross.band priced hu hv).h.mono le_rfl priced priced

lemma pair_short (hu : Sized u) (hv : Short v) : Pair u v :=
  ⟨hu, hv.grow priced, afford_crude ((cross_band hu hv).grow priced)⟩

lemma Pair.adjust (h : Pair u v) (hw : Short (w - v)) : Pair u w := by
  have h' := (pair_short h.left hw).add h
  simpa only [sub_add_cancel] using h'

lemma Pair.adjust_self (h : Pair u u) (hw : Short (w - u)) : Pair w w :=
  (h.adjust hw).swap.adjust hw

lemma pair_small (hu : SB 0.051 (-1.97 * b) u) : Pair u u :=
  have hs : Sized u := hu.grow priced
  ⟨hs, hs, afford_crude ((cross_band hu hu).grow priced)⟩

lemma pair_safe (hu : Sized u) (hv : Sized v) (h : NoLaunch (crossF u v)) : Pair u v :=
  ⟨hu, hv, afford_safe ((cross_band hu hv).grow priced) h⟩

lemma pair_paid (hu : Sized u) (hv : Sized v)
    (h : SB 0.053 (-1.84 * b) (respond (crossState u v))) :
    Pair u v :=
  ⟨hu, hv, priced, (cross_band hu hv).grow priced, h⟩

end

/-! ## Two layers of sources -/

/-- Lead sources: the slot + primary layer.
The response still has extra information for further pairing.
In particular it will solve an equation with a quiet RHS
on clear interior patches away from bends. -/
structure Lead (j : ℋ XState) : Prop where
  cap : engineV.Cap 1 j
  bd : Ω.Bd (-1.97 * b) j.h
  still : Still j.h
  pair : Pair (respond j) (respond j)
  slow : ∃ g : ℋ TenF, (Ω.restrict ClearIn).Cap a g ∧
    Ω.Cap eps0 g ∧ FB 0.051 (-1.97 * b) ((respond j).h - g)

/-- Full source: slot + primary + residual.
Now the two-hit test passes and we have the information
for testing interference. -/
structure Prepared (j : ℋ XState) : Prop where
  bd : Ω.Bd (-1.97 * b) j.h
  pair : Pair (respond j) (respond j)
  approx : ∃ h' : ℋ TenF, Approximant (respond j).h h'
  slow : Ω.Cap 0.05 (respond j).h →
    HasSlow ((K.val ^ (uBudget - 0.061)) • (respond j).h)

section
omit [Box] [Ladder]

lemma Still.add {f g : ℋ TenF} (hf : Still f) (hg : Still g) : Still (f + g) :=
  fun x hx hn => View.Cap.add (hf x hx hn) (hg x hx hn)

variable {x i : ℝ} {h y z g : ℋ TenF}

lemma replace_first (e : FB x i (h - (y + z))) (d : FB x i (y - g)) :
    FB x i (h - (g + z)) := by
  refine (e.add d).congr ?_
  evt []
  change h - (y + z) + (y - g) = h - (g + z)
  abel

lemma drop_second (e : FB x i (h - (y + z))) (d : FB x i z) :
    FB x i (h - y) :=
  (e.add d).congr (.all (add_eq_of_eq_sub (sub_sub ..).symm))

end

/-! ## Obtaining Lead -/

abbrev PrimaryTicket (f : ℋ TenF) := Ticket 0.051 (-1.97 * b) (-1.97 * b) f

section
variable {q : ℋ XState} (hq : SlotState (-uBudget) q)

include hq

/-- Paying for a piece of primary input, including pairing with slot.
Almost the whole extra price d is available up front: bend sources
are grouped by remaining duration and priced accordingly; clear
sources pay d=0. -/
lemma primary_piece {f : ℋ TenF} {d : ℝ} (hd : d ∈ Set.Icc 0 1.3)
    (hf : FB 0.051 ((-1.975 - d) * b) f) (he : EntrySave d f) :
    PrimaryTicket f ∧ Pair (respond q) (respond (field f)) := by
  have hc : (0.051 : ℝ) ∈ Set.Icc eps0 0.055 := priced
  have t : PrimaryTicket f :=
    ⟨priced, hf.grow (by price only [hd]),
     (Box.special.save hc hd he hf).grow priced⟩
  have y : Sized (respond q) := (Box.special.slot hq).mono le_rfl priced priced
  refine ⟨t, pair_paid y (t.pay.grow priced) ?_⟩
  exact (Box.special.mixed hc hd he hf hq).mono le_rfl priced priced

lemma primary {f : ℋ TenF} (hf : Primary bendRadius (@f)) :
    PrimaryTicket f ∧ Pair (respond q) (respond (field f)) := by
  induction hf with
  | clear h loc cap =>
    refine primary_piece hq (d := 0) priced
      (h.mono le_rfl priced priced) (.inl ⟨loc, fun i => ?_⟩)
    exact NoEntry.of_cap Box.work ((cap.eval i).mono (by unfold rate; price only))
  | bend d lo hi h loc =>
    refine primary_piece hq (d := d + 0.004) (by price only [lo, hi])
      (h.mono le_rfl priced (by price only [lo])) (.inr (loc.mono ?_))
    intro x _ hn
    evt [Box.radius, hn] with pos hn
    obtain ⟨w, hw, h1, h2⟩ := hn
    exact ⟨w, hw, h1, h2.trans (by price only [pos])⟩
  | add _ _ is₁ is₂ =>
    exact ⟨is₁.1.add is₂.1, (is₁.2.add is₂.2).adjust (is₁.1.respond_add is₂.1).band⟩

/-- The response to slot plus primary is, in powers, Y + W
where Y responds to slot alone, W responds to primary alone. -/
lemma lead {f : ℋ TenF} (hf : Primary bendRadius f) :
    Lead (q + field f) := by
  obtain ⟨t, mixed⟩ := primary hq hf
  let y : ℋ XState := respond q
  let w : ℋ XState := respond (field f)
  let u : ℋ XState := respond (q + field f)
  have cap : engineV.Cap 1 q := by
    have h : SB eps0 (-uBudget + 0.01) q :=
      ⟨Box.slot.band hq.h, hq.F.mono priced, hq.M.mono priced⟩
    exact h.cap.mono priced
  have null : engineV.Null (u - (y + w)) := Box.inv.response.add cap t.cap
  refine ⟨cap.add t.cap, ?_, (Box.slot.still hq.h).add (Box.hits.primary hf), ?_, ?_⟩
  · exact ((Box.slot.bd hq.h).mono priced).add t.src.bd
  · have hy : Pair y y := pair_paid mixed.left mixed.left
      ((Box.special.pair hq hq).mono le_rfl priced priced)
    exact (hy.square mixed (pair_small t.pay)).adjust_self null.band
  obtain ⟨g, hg, diff⟩ := Box.special.slow hq
  refine ⟨g, hg, ?_, ?_⟩
  · exact ((Box.special.slot hq).h.cap.sub diff.cap).congr (.all (sub_sub_cancel ..))
  · have err : Ω.Null (u.h - (y.h + w.h)) := null.h
    have gap : FB 0.051 (-1.97 * b) (y.h - g) :=
      diff.mono le_rfl priced priced
    exact drop_second (replace_first err.band gap) t.pay.h

end

/-! ## The approximate equation -/

section
variable {j : ℋ XState}

omit [Ladder] in
lemma equation (hc : engineV.Cap 1 j) :
    Ω.Null (varF (respond j).h (respond j).M - (shot (respond j) + j.h)) :=
  (Box.inv.right hc).h.congr (.all (sub_sub ..))

omit [Ladder] in
lemma balanced (hc : engineV.Cap 1 j) (h : Ev (j.M = 0)) : Balanced (respond j) := by
  refine (Box.inv.right hc).M.congr ?_
  evt [h]
  change (respond j).M - scaleCoeff (respond j).h - j.M = _
  rw [h, sub_zero]

lemma Prepared.var_bd (h : Prepared j) (hc : engineV.Cap 1 j) :
    Ω.Bd (-1.97 * b) (varF (respond j).h (respond j).M) := by
  have hs := Box.slot.bd (Box.slot.shot (h.pair.left.widen priced))
  exact (((equation hc).bd _).add ((hs.mono priced).add h.bd)).congr
    (.all (sub_add_cancel ..))

omit [Ladder] in
lemma Lead.quiet (h : Lead j) : Still (varF (respond j).h (respond j).M) := by
  have hs := Box.slot.still (Box.slot.shot (h.pair.left.widen priced))
  intro x hx hn
  have he := (equation h.cap).restrict (hx.spot_sub_work Box.work)
  exact (he.cap.add ((hs.add h.still) x hx hn)).congr (.all (sub_add_cancel ..))

end

/-! ## Adding the residual -/

lemma hasSlow {h g : ℋ TenF}
    (hc : Ω.Cap 0.05 h) (hgc : Ω.Cap eps0 g)
    (hg : (Ω.restrict ClearIn).Cap a g)
    (diff : FB 0.051 (-1.83 * b) (h - g)) :
    HasSlow ((K.val ^ (uBudget - 0.061)) • h) := by
  have reg : Ω.Reg 0.05 := Box.reg.mono priced
  have pay := reg.renew (hc.sub (hgc.mono priced)) diff.low
  have scale := (K.pow_mag (uBudget - 0.061)).bd
  exact ⟨(K.val ^ (uBudget - 0.061)) • g, hg.const_smul ⟨_, scale⟩,
    ((pay.const_smul scale).grow priced).congr
      (.all (smul_sub (K.val ^ (uBudget - 0.061)) h g))⟩

/-- Two-hit argument: the response to the lead source already pairs
well with itself. For the response to the residual, peel. The unpeeled
part is short enough for arbitrary pairings to work using even crude
propagation estimates. The peeled part pairs well both with itself
and with the lead response (the latter solves the wave equation
up to a quiet RHS on relevant patches). -/
lemma Lead.prepare {j : ℋ XState} {n : ℋ TenF}
    (hj : Lead j) (hn : Rest 0.0501 n) :
    Prepared (j + field n) := by
  let y : ℋ XState := respond j
  let z : ℋ XState := respond (field n)
  let u : ℋ XState := respond (j + field n)
  have err : engineV.Null (u - (y + z)) := Box.inv.response.add hj.cap hn.cap
  obtain ⟨v, peel, near⟩ := Box.special.peel (.field hn.src)
  have hshort : Short (z - field v) := near.grow priced
  have short : Short (u - (y + field v)) := by
    refine (err.band.add hshort).congr ?_
    evt []
    change u - (y + z) + (z - field v) = u - (y + field v)
    abel
  have hv : SB 0.051 (-1.83 * b) (field v) :=
    ((hn.pay.widen priced).sub (hshort.grow priced)).congr
      (.all (sub_sub_cancel ..))
  have sized : Sized (field v) := hv.grow priced
  have cap : Ω.Cap 1 v := hv.h.cap.mono priced
  -- Pairings of the pieces; z is v plus short.
  have pair : Pair u u := by
    have twice := Box.hits.twice cap peel
    have mixed := Box.hits.mixed cap peel (hj.pair.left.cap.mono priced) hj.quiet
    have p : Pair (y + field v) (y + field v) :=
      hj.pair.square (pair_safe sized hj.pair.left mixed).swap
        (pair_safe sized sized twice)
    exact p.adjust_self short
  -- Use v and the slow part of y as the interference approximant.
  obtain ⟨g, hg, hgc, diff⟩ := hj.slow
  have close : FB 0.051 (-1.97 * b) (u.h - (g + v)) :=
    replace_first (short.h.grow priced) diff
  refine ⟨hj.bd.add (hn.src.bd.mono priced), pair, ?_, ?_⟩
  · refine ⟨g + v, ?_, close.grow priced, fun i => ?_⟩
    · exact ((pair.left.h.sub_max close).grow priced).congr (.all (sub_sub_cancel ..))
    · exact (NoEntry.of_cap Box.work ((hg.eval i).mono (by unfold rate; price only))).add
        ((Box.hits.peel peel).quiet i)
  · intro hc
    exact hasSlow hc hgc hg (drop_second (close.grow priced) hv.h)

/-! ## The step and correction -/

section
variable {x : ℝ} {ℓ : ℋ (TenF → TenF)}

lemma afford_drift {h h' : ℋ TenF} (hi : Interference bendRadius x ℓ)
    (hh : FB x (-1.69 * b) h) (ha : Approximant h h') :
    Afford (ℓ h - ℓ 0) := by
  obtain ⟨s, t, hs, loc, quiet, ht, loc', rem⟩ := hi.step h h' hh ha
  have us : Afford s :=
    afford_save priced (hs.grow priced) (.inl ⟨loc, quiet⟩)
  have ut : Afford t :=
    afford_save priced (ht.grow priced) (.inr loc')
  exact ((afford_crude rem).of_sub ut).of_sub us

lemma afford_nonlinear {u : ℋ XState} (hx : x ∈ Set.Icc eps0 0.05)
    (hu : SB x (-1.69 * b) u) (hb : Balanced u) (hp : Pair u u) :
    Afford (nonlinear u) ∧ Ω.Cap x (nonlinear u) := by
  have hr := Box.feedback.remainder hx.1 hx.2 hu hb
  have half := K.const_bd (2 : ℝ)⁻¹
  constructor
  · have t := afford_crude (hr.mono le_rfl (by price only [hx]) priced)
    exact t.of_sub (hp.bill.smul_unit half)
  · have cap : Ω.Cap x (crossF u u) := (Box.cross.band (by price only [hx]) hu hu).h.cap
    exact (hr.cap.add (cap.const_smul ⟨_, half⟩)).congr (.all (sub_add_cancel ..))

lemma prepare {f : ℋ TenF} {c : ℋ (ℤ → FVec)} (hx : x ∈ Set.Icc eps0 0.05)
    (hi : Interference bendRadius x ℓ) (hf : accGood x f)
    (hc : engineV.frame.Bd (-uBudget - 0.10) c) :
    Prepared (ℓ 0 + f, c, 0) := by
  obtain ⟨s, hs, rest⟩ := (acc_iff (by price only [hx])).mp hf
  have hq : SlotState (-uBudget) (s, c, 0) :=
    ⟨hs, hc.mono priced, .zero⟩
  obtain ⟨d, hd, gap⟩ := hi.base
  have rem : Rest 0.0501 ((ℓ 0 - d) + (f - s)) :=
    (rest_crude priced (gap.grow priced)).add
      (rest.widen (by price only [hx]) priced)
  refine (congrArg Prepared (funext ?_)).mp ((lead hq hd).prepare rem)
  intro cur
  simp only [State.field, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
  abel

end

/-- Interior step estimates, under the combined hypotheses. -/
public theorem accounts (x : ℝ) (hx : eps0 ≤ x) (hx' : x ≤ 0.05) :
    EngineKit x := by
  have width : x ∈ Set.Icc eps0 0.05 := ⟨hx, hx'⟩
  have top : x ≤ 1 := by price only [hx']
  refine {
    zero := acc_slot top (Box.slot.zero _)
    add := acc_add top
    smul := acc_smul top
    slot := acc_slot top
    big := fun h => (rest_crude ⟨hx, top⟩ h).acc
    small := acc_small hx
    step := ?_
  }
  intro ℓ f c hi hf hc u
  let j : ℋ XState := (ℓ 0 + f, c, 0)
  have src : Prepared j := prepare width hi hf hc
  have base := hi.cap 0 .zero
  have cap : engineV.Cap x j := by
    have h : Ω.Cap x (ℓ 0 + f) := base.add (acc_small hx hf).cap
    obtain ⟨r, hr⟩ := h
    exact ⟨_, hr.grow (le_max_left ..), hc.mono (le_max_right ..), .zero⟩
  have hu : SB x (-(uBudget - 0.061)) u :=
    renew hx (Box.inv.response.cap hx top cap) src.pair.left
  have bal : Balanced u := balanced (cap.mono top) (.all rfl)
  refine ⟨hu, Box.feedback.clean (hu.widen hx') bal (src.var_bd (cap.mono top)),
    src.slow (hu.h.cap.mono hx'), ?_⟩
  have band : SB x (-1.69 * b) u := hu.grow priced
  obtain ⟨h', ha⟩ := src.approx
  obtain ⟨t, tc⟩ := afford_nonlinear width band bal src.pair
  have pay : Afford (accCorrection ℓ u) := (afford_drift hi band.h ha).sub t
  exact pay.acc width (((hi.cap _ band.h).sub base).sub tc)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine
