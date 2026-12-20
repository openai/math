module

public import OAI.NumberTheory.BSD.C02.Mark.Parking

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Registry
open Saturation
open HeckeWeil.T (Price)
open scoped Classical

structure Label (D : Catalog Arena2) where
  R : Rack D
  x : Park R
  cap : ℝ

variable {I : Type 1} {K : Type} [Field K] {C : Canvas I K} {D : Catalog Arena2}
  {P : Backdrop} {seed : Pin.Family D} {R : Rack D} {a : ℝ} {p : Ink C D}

def Admit (P : Backdrop) (a : ℝ) (s : Set (Label D)) : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] [DecidableEq J] (g : J → Label D), (∀ j, g j ∈ s) →
    P.constraint a (Tile.pi fun j => (g j).x.tile Unit ℚ) ≤ ↑(∑ j, (g j).cap)

theorem Admit.enlarge {s : Set (Label D)} (h : Admit P a s) :
    ∃ t, s ⊆ t ∧ Maximal (Admit P a) t := by
  refine zorn_le_nonempty₀ {s | Admit P a s} ?_ s h
  intro c hc chain y hy
  refine ⟨⋃₀ c, ?_, fun _ hz => Set.subset_sUnion_of_mem hz⟩
  intro J _ _ g hg
  obtain ⟨t,ht,hgt⟩ :=
    chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ⟨y,hy⟩
      (Set.finite_range g) (Set.range_subset_iff.mpr hg)
  exact hc ht g (Set.range_subset_iff.mp hgt)

def contactLabel (P : Backdrop) (seed : Pin.Family D) (ha : 0 < a) (k : D.kind) :
    Label D :=
  ⟨_,Pin.spot seed k ha,P.parkPrice (Pin.spot seed k ha)⟩

theorem admit_contacts [Price.ScoreRules] [HeckeWeil.T.WidthRules]
    (P : Backdrop) (seed : Pin.Family D) (ha : 0 < a) :
    Admit P a (Set.range (contactLabel P seed ha)) := by
  intro J _ _ g hg
  choose k hk using hg
  rw [← funext hk, ← P.tuned.bound_iff]
  simp only [contactLabel, Pin.spot_admissible, P.tuned.park_value, le_refl]

structure Beacon (P : Backdrop) (seed : Pin.Family D) where
  pad : ℝ → Set (Label D)
  contact {a : ℝ} (ha : 0 < a) (k : D.kind) : contactLabel P seed ha k ∈ pad a
  maximal {a : ℝ} (ha : 0 < a) : Maximal (Admit P a) (pad a)

namespace Beacon

theorem nonempty [Price.ScoreRules] [HeckeWeil.T.WidthRules] (P : Backdrop) (seed : Pin.Family D) :
    Nonempty (Beacon P seed) := by
  choose pad hc hm using fun (a : ℝ) (ha : 0 < a) => (admit_contacts P seed ha).enlarge
  refine ⟨⟨(fun a => if h : 0 < a then pad a h else ∅), ?_, ?_⟩⟩
  · intro a ha k; rw [dite_eq_left ha]; exact hc a ha ⟨k,rfl⟩
  · intro a ha; rw [dite_eq_left ha]; exact hm a ha

variable (b : Beacon P seed)

def book (a : ℝ) (C : Canvas I K) : Book C.U (Market C D) :=
  spanBook (fun y : b.pad a => token C (y.val.x.tile I K))
    (fun y => ↑(Cost.real C.U y.val.cap))

theorem book_mem (C : Canvas I K) {y} (hy : y ∈ b.pad a) :
    (token C (y.x.tile I K),↑(Cost.real C.U y.cap)) ∈ b.book a C :=
  span_mem _ _ (⟨y,hy⟩ : b.pad a)

theorem within (a : ℝ) (C : Canvas I K) :
    Within (district C D) (b.book a C) :=
  within_span fun y => district_mem (y.val.x.near C)

theorem front (ha : 0 < a) : Front (C.orig D) a :=
  ⟨ha,Or.inl rfl⟩

theorem legal [Price.ScoreRules] [CharZero K] (ha : 0 < a) (hC : C.Tuned P) :
    Legal (front ha).lower (b.book a C) := by
  refine legal_span fun J _ _ g => ?_
  rw [← token_pi, Front.lower_token, hC.bound_iff]
  exact (b.maximal ha).1 _ (fun j => (g j).property)

theorem funded [Price.ScoreRules] [HeckeWeil.T.WidthRules] (ha : 0 < a) (C : Canvas I K) :
    Funded (b.book a C) := by
  intro k
  exact ⟨_, _, _, b.book_mem C (b.contact ha k),
    Filter.Eventually.of_forall fun i G L => (Pin.spot seed k ha).probe_lower C i G L⟩

structure Works (a : ℝ) [CharZero K] (p : Ink C D) : Prop where
  tune : C.Tuned P
  sharp : p.Sharp a
  fin : p.FiniteFee
  cover : p.Cover (C.orig D) a
  pay ⦃y⦄ : y ∈ b.pad a → p.val (y.x.tile I K) ≤ ↑(Cost.real C.U y.cap)

section

variable [Price.ScoreRules] [HeckeWeil.T.WidthAPI] [Ink.WitnessAPI] [CharZero K]

theorem extend (ha : 0 < a) (hC : C.Tuned P)
    {A : Book C.U (Market C D)} (le : b.book a C ≤ A)
    (leg : Legal (front ha).lower A) (near : Within (district C D) A) :
    ∃ p : Ink C D, b.Works a p ∧
      ∀ {S : Rack D} {T : Tile I K S} {c}, (token C T,c) ∈ A → p.val T ≤ c := by
  obtain ⟨p,hp,hf,_,hc,h⟩ := (front ha).extend leg near ((b.funded ha C).mono le)
  exact ⟨p,⟨hC,hp,hf,hc,fun _ hy => h (le (b.book_mem C hy))⟩,@h⟩

theorem works (ha : 0 < a) (hC : C.Tuned P) :
    ∃ p : Ink C D, b.Works a p :=
  (b.extend ha hC le_rfl (b.legal ha hC) (b.within _ _)).imp fun _ => And.left

end

def legBudget (seed : Pin.Family D) (k : D.kind) : ℝ :=
  (Rack.single k).drag + 2 * (Pin.spot seed k one_pos).margin

def budget (seed : Pin.Family D) (R : Rack D) : ℝ :=
  ∑ j, legBudget seed (R.kind j)

def floor (a : ℝ) (x : Park R) : ℝ :=
  sInf {r | ⟨R,x,r⟩ ∈ b.pad a}

def reg : Registry D where
  rate a _ x := b.floor a x - x.rent
  fee a R := b.floor a (Park.flat R)
  slack R := |R.drag| + |budget seed R|

/-- Interval trick, useful for totalized standard parts. -/
private theorem interval {U : Ultrafilter I} {x : WithBot (Cost U)} {v : Cost U} {r : ℝ}
    (lo : ↑(v + Cost.real U (-r)) ≤ x) (hi : x ≤ ↑(v + Cost.real U r)) :
    let z := (Cost.stB (U := U) (x + ↑(-v))).toReal
    x = ↑(v + Cost.real U z) ∧ |z| ≤ r := by
  obtain ⟨c,rfl⟩ := WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le lo).ne'
  rw [WithBot.coe_le_coe, add_comm, ← le_sub_iff_add_le] at lo
  rw [WithBot.coe_le_coe, add_comm, ← sub_le_iff_le_add] at hi
  have he := Cost.eq_real_of_bdd lo hi
  rw [← WithBot.coe_add, ← sub_eq_add_neg, Cost.stB_coe]
  refine ⟨?_,abs_le.mpr ⟨Cost.real_le_real.mp (lo.trans_eq he),
    Cost.real_le_real.mp (he.symm.trans_le hi)⟩⟩
  rw [← he, add_sub_cancel]

namespace Works

variable [CharZero K] {b : Beacon P seed} (h : b.Works a p)
include h

theorem sound : p.Sound := h.sharp.toSound

theorem pad_iff [Price.ScoreRules] (y : Label D) :
    y ∈ b.pad a ↔ p.val (y.x.tile I K) ≤ ↑(Cost.real C.U y.cap) := by
  refine ⟨fun hy => h.pay hy,?_⟩
  let s := {y : Label D | p.val (y.x.tile I K) ≤ ↑(Cost.real C.U y.cap)}
  have a' : Admit P a s := by
    intro J _ _ g hg
    rw [← h.tune.bound_iff]
    refine (h.cover _).trans ?_
    rw [h.sound.pi]
    exact Finset.sum_le_sum fun j _ => hg j
  exact fun hy => (b.maximal h.sharp.pos).2 a' (fun _ hx => h.pay hx) (show y ∈ s from hy)

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]

theorem contact (ha : 0 < a) (k : D.kind) :
    p.val ((Pin.spot seed k ha).tile I K) =
      (C.orig D).val ((Pin.spot seed k ha).tile I K) := by
  refine (h.sound.dom _).antisymm' ?_
  rw [h.tune.park_value]
  exact h.pay (b.contact ha k)

theorem park (x : Park R) :
    p.val (x.tile I K) = ↑(Cost.real C.U (x.rent + b.reg.rate a x)) := by
  obtain ⟨r,e⟩ := x.real_val h.sound h.fin
  have eq : b.floor a x = r := by
    refine IsLeast.csInf_eq ⟨(h.pad_iff _).mpr e.le, fun z hz => ?_⟩
    exact Cost.real_le_real.mp (WithBot.coe_le_coe.mp (e.symm.trans_le (h.pay hz)))
  simp only [reg, eq, add_sub_cancel]
  exact e

theorem fee (R : Rack D) :
    p.fee R = Cost.real C.U (b.reg.fee a R) := by
  have e := h.park (Park.flat R)
  simp only [Park.flat_fee h.sound, reg, add_sub_cancel, WithBot.coe_eq_coe] at e
  exact e

theorem leg (k : D.kind) :
    p.fee (Rack.single k) ≤ Cost.real C.U (legBudget seed k) := by
  let x := Pin.spot seed k h.sharp.pos
  have lo := x.lower h.sound
  rw [h.contact] at lo
  have bound := WithBot.coe_le_coe.mp (lo.trans (x.upper (C.orig_sound D)))
  have cash := C.cash_wire_le (Rack.single k)
  rw [(C.orig_sound D).val_wire, WithBot.coe_le_coe] at cash
  have le := bound.trans (add_le_add cash le_rfl)
  rw [← map_add, ← le_sub_iff_add_le, ← map_sub] at le
  exact le.trans_eq (congrArg _ (show _ = (Rack.single k).drag + 2 * x.margin by ring))

theorem fee_hi (R : Rack D) :
    p.fee R ≤ Cost.real C.U (budget seed R) := by
  rw [h.sound.fee_via (unfoldRack R), h.sound.fee_pi, budget, map_sum]
  exact Finset.sum_le_sum fun _ _ => h.leg _

theorem fee_bd (R : Rack D) : |b.reg.fee a R| ≤ b.reg.slack R := by
  have lo := h.sound.fee_lower R
  have hi := h.fee_hi R
  rw [h.fee, Cost.real_le_real] at lo hi
  change |b.reg.fee a R| ≤ |R.drag| + |budget seed R|
  exact abs_le.mpr ⟨(neg_le_neg ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))).trans lo,
    (hi.trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

omit [HeckeWeil.T.WidthRules] in
theorem upper (v : Voucher C R) {B : ℝ} (hv : v.Valid B) :
    p.val v.tile ≤ ↑(v.cost + p.fee R + Cost.real C.U (B + R.drag)) := by
  refine ((h.sound.le_wire _).trans
    (add_le_add le_rfl (add_le_add hv.2.2 le_rfl))).trans_eq ?_
  rw [h.sound.val_wire, ← WithBot.coe_add, ← WithBot.coe_add, map_add]
  congr 1
  abel

theorem adjust (v : Voucher C R) {B : ℝ} (hv : v.Valid B) :
    p.val v.tile = ↑(v.cost + p.fee R + Cost.real C.U (v.adjust p)) ∧
      |v.adjust p| ≤ B + b.reg.slack R := by
  rw [Voucher.adjust, show -v.cost - p.fee R = -(v.cost + p.fee R) by abel]
  refine interval ?_ ((h.upper v hv).trans ?_)
  · refine le_trans ?_ (hv.2.1.trans (h.sound.dom _))
    rw [WithBot.coe_le_coe, h.fee, add_assoc, sub_eq_add_neg,
      add_le_add_iff_left, ← map_add, ← map_neg, Cost.real_le_real]
    linarith only [le_trans (le_abs_self _) (h.fee_bd R)]
  · rw [WithBot.coe_le_coe, add_le_add_iff_left, Cost.real_le_real, add_le_add_iff_left]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem phi (v : Voucher C R) {B : ℝ} (hv : v.Valid B) :
    (C.orig D).d a v.tile = ↑(v.cost + Cost.real C.U (v.phi a)) ∧
      |v.phi a| ≤ B + b.reg.slack R := by
  refine interval (le_trans ?_ (hv.2.1.trans (C.orig_lower a _)))
    (((h.cover _).trans (h.upper v hv)).trans ?_)
  · rw [WithBot.coe_le_coe, sub_eq_add_neg, add_le_add_iff_left,
      ← map_neg, Cost.real_le_real, neg_le_neg_iff, le_add_iff_nonneg_right]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [WithBot.coe_le_coe, add_assoc, add_le_add_iff_left]
    refine (add_le_add (h.fee_hi R) le_rfl).trans ?_
    rw [← map_add, Cost.real_le_real]
    change _ ≤ B + (|R.drag| + |budget seed R|)
    linarith only [le_abs_self R.drag, le_abs_self (budget seed R)]

theorem track : b.reg.Track a p where
  sharp := h.sharp
  cover := h.cover
  fee := h.fee
  fee_bd := h.fee_bd
  park := h.park
  adjust v _ hv := (h.adjust v hv).1
  adjust_bd v _ hv := (h.adjust v hv).2
  phi v _ hv := (h.phi v hv).1
  phi_bd v _ hv := (h.phi v hv).2

end Works

variable [Price.ScoreRules] [HeckeWeil.T.WidthAPI] [Ink.WitnessAPI] [CharZero K]

theorem start (ha : 0 < a) (hC : C.Tuned P) :
    ∃ p : Ink C D, b.reg.Track a p :=
  (b.works ha hC).imp fun _ h => h.track

theorem hit (ha : 0 < a) (hC : C.Tuned P) (hp : b.reg.Track a p) (k : D.kind) :
    p.val ((Pin.spot seed k ha).tile I K) =
      (C.orig D).val ((Pin.spot seed k ha).tile I K) := by
  obtain ⟨q,h⟩ := b.works ha hC
  rw [hp.park, ← h.park, h.contact]

end Beacon
end OAI.NumberTheory.BSD.C02.Registry
