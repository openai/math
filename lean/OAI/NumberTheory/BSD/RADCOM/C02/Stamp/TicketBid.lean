module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Bid
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Single
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Ticket bids and mixed quotation

Swaps between any valid ticket and its layout identity, at cost the base tariff
up to real error. Therefore also between a list and its whole layout identity.
This gives regularity of mixed quote less the base, using bounded raw price
for the marked layout identity.

The equivalence between ticket-bid admissibility and the mixed quotation test
is used in transfer.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

namespace Ticket

/-- Unconditionally defined pile, with junk for the uncaged case. -/
def pile (t : Ticket D K I) (S : Setup K I) : Pile S D :=
  if h : Caged S.u t.card then h.pile else 1

def bid (t : Ticket D K I) (s : Spec S) (r : ℝ) : Bid s D :=
  ⟨t.pile S, t.baseCash s + Money.cast s.u r⟩

variable {t : Ticket D K I} {b : ℝ}

lemma Valid.pile_eq (h : t.Valid S b) : t.pile S = h.card_caged.pile :=
  dite_eq_left h.card_caged

lemma Valid.pile_live (h : t.Valid S b) : (t.pile S).Live := by
  rw [h.pile_eq]; exact h.card_live

section
variable [ScoreAPI] [GetsAPI] [WidthAPI] (E : Hand s D) (a : ℝ)

lemma Valid.price (h : t.Valid S b) :
    E.price (t.pile S) =
      ↑(t.baseCash s + (Money.cast s.u (t.adjusted E) + E.tax t.L)) := by
  rw [h.pile_eq, ← add_assoc, add_comm (t.baseCash s)]
  exact h.val E

lemma Valid.swaps (h : t.Valid S b) {c : ℝ} (hc : b < c) :
    E.Swap a (t.pile S) (Pile.wire S D t.L) (t.baseCash s + Money.cast s.u c) ∧
    E.Swap a (Pile.wire S D t.L) (t.pile S) (-t.baseCash s + Money.cast s.u c) := by
  rw [h.pile_eq]
  have ⟨p,q⟩ := E.swap_attach a h.peel_caged (caged_idCard K S.u D t.L) (h.ask_peel s)
  have hc' : Caged S.u
      (D.joint t.H t.x (origin K (fun i => t.R i × D.Let t.L))) :=
    h.caged.joint caged_origin _
  have eq := hc'.pile_iso (h.peel_caged.attach (caged_idCard K S.u D t.L))
    (Eventually.of_forall fun i => Gen.contract_wire ..)
  rw [← eq] at p q
  have ev := h.close c hc
  constructor
  · rw [add_comm]
    exact (E.swap_cheaper a h.card_caged hc' (c := fun _ => c)
      (ev.mono fun i hi => hi.rev.contract_cheaper (S.na i) _ _ _)).trans p
  · exact q.trans (E.swap_cheaper a hc' h.card_caged (c := fun _ => c)
      (ev.mono fun i hi => hi.fwd.contract_cheaper (S.na i) _ _ _))

variable {E a} {m : Set (Bid s D)}

lemma Valid.fund (h : t.Valid S b) {r : ℝ} (full : E.Full a m) (mem : t.bid s r ∈ m) :
    ∃ v, (⟨Pile.wire S D t.L, Money.cast s.u v⟩ : Bid s D) ∈ m := by
  obtain ⟨c,hc⟩ := exists_gt b
  use r+c
  rw [map_add,
    show Money.cast s.u r + _ =
      t.baseCash s + Money.cast s.u r + (-t.baseCash s + Money.cast s.u c) from by abel]
  exact full.swap (h.swaps E a hc).2 mem

end

def piles (l : List (Ticket D K I)) (S : Setup K I) : Pile S D :=
  (l.map (fun t => t.pile S)).prod

def bases (l : List (Ticket D K I)) (s : Spec S) : Money s.u :=
  (l.map (fun t => t.baseCash s)).sum

def product (l : List (Ticket D K I)) : I → Card K D (layout l) :=
  fun i => D.prodList Ticket.L (fun t => t.card i) l

variable {l : List (Ticket D K I)}

lemma good_cons : GoodList S (t::l) ↔ (∃ b, t.Valid S b) ∧ GoodList S l := by
  simp [GoodList]

lemma GoodList.caged (h : GoodList S l) : Caged S.u (product l) := by
  induction l with
  | nil => exact caged_idCard ..
  | cons _ _ ih =>
    obtain ⟨⟨_,p⟩,q⟩ := good_cons.mp h
    exact p.card_caged.mul (ih q)

lemma GoodList.live (h : GoodList S l) : Live S.u (product l) := by
  induction l with
  | nil => exact live_idCard ..
  | cons _ _ ih =>
    obtain ⟨⟨_,p⟩,q⟩ := good_cons.mp h
    exact p.card_live.mul (ih q)

lemma GoodList.piles_eq (h : GoodList S l) : piles l S = h.caged.pile := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨⟨_,p⟩,q⟩ := good_cons.mp h
    change t.pile S * piles l S = _
    rw [ih q,p.pile_eq]; rfl

lemma GoodList.live_marked (h : GoodList S l) (a : ℝ) : Live S.u (marked a l) := by
  refine h.live.mono fun i hi => ?_
  obtain ⟨r,x,hx⟩ := Gen.exists_ne_T hi
  let e := Hom.refl (layout l)
  apply Gen.T_ne (g := marked a l i) (r := r) (x := (x,e,e))
  change (if e = e then (product l i).T r x else 0) ≠ 0
  exact ite_eq_left rfl ▸ hx

lemma bases_eq_mk (l : List (Ticket D K I)) (s : Spec S) :
    bases l s = Money.mk s.u (fun q => (l.map (fun t => t.base q.1 q.2)).sum) := by
  induction l with
  | nil => exact (map_zero (Money.cast s.u)).symm
  | cons t l ih =>
    change t.baseCash s + bases l s = _
    rw [ih,baseCash,← Money.mk_add]; rfl

lemma GoodList.swaps [ScoreAPI] [GetsAPI] [WidthAPI] (h : GoodList S l) :
    ∃ c, ∀ {s : Spec S} (E : Hand s D) a,
      E.Swap a (piles l S) (Pile.wire S D (layout l)) (bases l s + Money.cast s.u c) ∧
      E.Swap a (Pile.wire S D (layout l)) (piles l S) (-bases l s + Money.cast s.u c) := by
  induction l with
  | nil =>
    use 0
    intro s E a
    simp only [bases, List.map_nil, List.sum_nil, map_zero, neg_zero, add_zero]
    exact ⟨.refl _,.refl _⟩
  | cons t l ih =>
    obtain ⟨⟨b,p⟩,q⟩ := good_cons.mp h
    obtain ⟨c,ih⟩ := ih q
    obtain ⟨d,hd⟩ := exists_gt b
    use d+c
    intro s E a
    rw [map_add, show bases (t::l) s = t.baseCash s + bases l s from rfl,
      show layout (t::l) = t.L ++ₗ layout l from rfl, Pile.wire_append]
    obtain ⟨p₁,p₂⟩ := p.swaps E a hd
    constructor
    · rw [add_add_add_comm]
      exact p₁.mul (ih E a).1
    · rw [neg_add, add_add_add_comm]
      exact p₂.mul (ih E a).2

def mixedCash (a : ℝ) (l : List (Ticket D K I)) (s : Spec S) : Money s.u :=
  Money.mk s.u (fun q => mixed a l q.1 q.2)

lemma GoodList.floor_eq [ScoreAPI] (h : GoodList S l) (a : ℝ) (s : Spec S) :
    (s.raw D).floor a (piles l S) = ↑(mixedCash a l s + bases l s) := by
  let r := rent a (layout l)
  have pair : s.ordinary D (marked a l) =
      ↑(mixedCash a l s + bases l s + Money.cast s.u r) := by
    rw [bases_eq_mk, mixedCash, ← Money.mk_add, ← Money.mk_const, ← Money.mk_add]
    refine Money.bill_of_coe ((s.eventually_fst.mpr (h.live_marked a)).mono fun q hq => ?_)
    rw [mixed, sub_add_cancel]
    change D.quote q.2 (marked a l q.1) = ↑((D.quote q.2 (marked a l q.1)).unbotD 0 - r + r)
    rw [sub_add_cancel, coe_unbotD ((D.quote_ne_bot ..).mpr hq)]
  rw [h.piles_eq, Hand.floor_mark]
  change s.ordinary D (marked a l) + ↑(-(Money.cast s.u r)) = _
  rw [pair, ← WithBot.coe_add, add_neg_cancel_right]

end Ticket

/-! ## Uniform raw bounds -/

omit [CharZero K] in
lemma ask_tiny_bound [ScoreAPI] [WidthAPI] (g : Gen K Unit)
    (hs : g.s = 0) (bin : ∀ x, g.T () x = 0 ∨ g.T () x = 1) (live : g.T ≠ 0) :
    ∃ b : ℝ, ∀ {C : Tariff K}, ¬ C.arch → ∀ P : Price Site C,
      ↑(-b) ≤ Gen.ask P g ∧ Gen.ask P g ≤ ↑b := by
  let f := cloud 1
  let z (_ : Plane) : Site := 0
  let cost (p q : Plane → Site) :=
    ∑ᶠ a, dist (p a) (q a) * Real.log (Nat.card (Quotient (g.view.setoid a)))
  use max (cost f z) (cost z f)
  intro C na P
  let := C.full_of_nonarch na
  have zero : P.score (g.view.map z) g.s (g.T ()) = 0 := by
    have e : g.view.map z = View.copies {0} id := by
      refine View.ext fun p x y => ⟨?_,?_⟩
      · intro h hp
        rw [Finset.mem_singleton] at hp
        subst p
        exact g.sep (fun q => h q rfl)
      · intro h q e
        have hp : p ∈ ({0} : Finset Site) := by subst p; simp [z]
        have he : x = y := h hp
        rw [he]
    let := Fintype.ofFinite g.X
    rw [e,P.score_ghz (Finset.singleton_nonempty _), width_singleton,
      C.c_nonarch na, add_zero, hs, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    simp only [Pi.zero_apply, WithBot.coe_zero, add_zero]
    apply le_antisymm
    · refine Finset.sup_le fun x _ => ?_
      rcases bin x with h|h <;> simp [h]
    · obtain ⟨⟨⟩,x,hx⟩ := Gen.exists_ne_T live
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ x))
      rw [(bin x).resolve_left hx]
      simp
  constructor
  · have p := P.score_move g.sep g.hs f z (g.T ())
    rw [zero, Hand.fee_le_iff, zero_add] at p
    exact (WithBot.coe_le_coe.mpr (neg_le_neg (le_max_left ..))).trans p
  · have p := P.score_move g.sep g.hs z f (g.T ())
    rw [zero, zero_add] at p
    exact p.trans (WithBot.coe_le_coe.mpr (le_max_right ..))

lemma bound_wire [ScoreAPI] [WidthAPI] (S : Setup K I) (D : Decor τ) (a : ℝ) (L : Layout τ) :
    ∃ b c : ℝ, ∀ s : Spec S,
      ↑(Money.cast s.u b) ≤ (s.raw D).floor a (Pile.wire S D L) ∧
      (s.raw D).floor a (Pile.wire S D L) ≤ ↑(Money.cast s.u c) := by
  let g := D.fan a id (D.idCard K L)
  have bin : ∀ x, (D.asGen g).T () x = 0 ∨ (D.asGen g).T () x = 1 := by
    rintro ⟨r,y,σ⟩
    change (Gen.wire K (D.Let L) 0).T ((σ.relabel D.alpha).symm r) y = 0 ∨
      (Gen.wire K (D.Let L) 0).T ((σ.relabel D.alpha).symm r) y = 1
    rw [Gen.wire_apply]; split <;> simp
  have live : (D.asGen g).T ≠ 0 := by
    let r := Classical.arbitrary (D.Let L)
    apply Gen.T_ne (g := D.asGen g) (r := ()) (x := (r,r,Hom.refl L))
    change (Gen.wire K _ 0).T r r ≠ 0
    simp [Gen.wire_apply]
  obtain ⟨b,h⟩ := ask_tiny_bound _ rfl bin live
  refine ⟨-b + -rent a L,b + -rent a L,fun s => ?_⟩
  rw [Pile.wire, Hand.floor_card]
  simp only [map_add, map_neg, WithBot.coe_add, WithBot.add_le_add_iff_right WithBot.coe_ne_bot]
  rw [← map_neg]
  constructor
  · change _ ≤ s.ordinary D (fun _ => g)
    rw [Spec.ordinary, ← Money.mk_const, ← Money.bill_coe]
    exact Money.bill_mono (Eventually.of_forall fun t => (h (S.na _) t.2).1)
  · change s.ordinary D (fun _ => g) ≤ _
    rw [Spec.ordinary, ← Money.mk_const, ← Money.bill_coe]
    exact Money.bill_mono (Eventually.of_forall fun t => (h (S.na _) t.2).2)

namespace Ticket

variable [ScoreAPI] [WidthAPI] [GetsAPI] {l : List (Ticket D K I)}

lemma GoodList.uniform (h : GoodList S l) (a : ℝ) :
    ∃ c d : ℝ, ∀ s : Spec S,
      Money.cast s.u c ≤ mixedCash a l s ∧ mixedCash a l s ≤ Money.cast s.u d := by
  obtain ⟨lo,hi,b⟩ := bound_wire S D a (layout l)
  obtain ⟨e,p⟩ := h.swaps
  refine ⟨lo-e,hi+e,fun s => ?_⟩
  obtain ⟨fwd,rev⟩ := p (s.raw D) a
  constructor
  · have q := (b s).1.trans rev.bound
    rw [h.floor_eq, ← WithBot.coe_add, WithBot.coe_le_coe,
      ← add_assoc, add_neg_cancel_right] at q
    rwa [map_sub, sub_le_iff_le_add]
  · have q := fwd.bound.trans (add_le_add (b s).2 le_rfl)
    rw [h.floor_eq, ← WithBot.coe_add, WithBot.coe_le_coe,
      add_comm (bases l s), ← add_assoc, add_le_add_iff_right] at q
    rwa [map_add]

end Ticket

lemma Spec.all (R : S.Pair → Prop) (h : ∀ s : Spec S, ∀ᶠ q in s.u, R q) :
    ∀ᶠ i in S.u, ∀ P, R ⟨i,P⟩ := by
  by_contra bad
  have ev : ∀ᶠ i in S.u, ∃ q : S.Pair, q.1 = i ∧ ¬ R q := by
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
    filter_upwards [bad] with i hi
    obtain ⟨P,hP⟩ := not_forall.mp hi
    exact ⟨⟨i,P⟩,rfl,hP⟩
  obtain ⟨i,q,_⟩ := ev.exists
  have : Nonempty S.Pair := ⟨q⟩
  choose! f hf using (show ∀ i, (∃ q : S.Pair, q.1 = i ∧ ¬ R q) →
      ∃ q : S.Pair, q.1 = i ∧ ¬ R q from fun _ => id)
  have e : ∀ᶠ i in S.u, (f i).1 = i ∧ ¬ R (f i) := ev.mono hf
  have map : (S.u.map f).map Sigma.fst = S.u := by
    ext A
    change (∀ᶠ i in S.u, (f i).1 ∈ A) ↔ (∀ᶠ i in S.u, i ∈ A)
    exact eventually_congr (e.mono fun i hi => by rw [hi.1])
  have yes : ∀ᶠ i in S.u, R (f i) := h ⟨_,map⟩
  obtain ⟨j,hj,r⟩ := (e.and yes).exists
  exact hj.2 r

variable [ScoreAPI] [WidthAPI] [GetsAPI]

lemma Ticket.GoodList.regular {l : List (Ticket D K I)} (h : GoodList S l) (a : ℝ) :
    Regular S a l := by
  obtain ⟨lo,hi,p⟩ := h.uniform a
  refine ⟨h.live_marked a, ⟨max (1-lo) (hi+1), ?_⟩, ?_⟩
  · refine Spec.all (fun q => |mixed a l q.1 q.2| ≤ _) (fun s => ?_)
    obtain ⟨hlo,hhi⟩ := p s
    rw [mixedCash, ← Money.mk_const, Money.mk_le] at hlo hhi
    filter_upwards [hlo 1 one_pos, hhi 1 one_pos] with q l h
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left ..)).trans (by linarith), h.trans (le_max_right ..)⟩
  · intro s
    obtain ⟨r,e⟩ := Money.st_exists_between (p s).1 (p s).2
    rw [mixedCash,Money.mk_cast] at e
    rw [phi,e.limUnder_eq]
    exact e

theorem ticketRegularity :
    TicketRegularity := by
  intro _ _ _ _ _ _ _ a _ _ h; exact h.regular a

lemma Ticket.admissible_iff {ι : Type*} (t : ι → Ticket D K I) (valid : ∀ i, ∃ b, (t i).Valid S b)
    (s : Spec S) (a : ℝ) (r : ι → ℝ) :
    (s.raw D).Admissible a (Set.range fun i => (t i).bid s (r i)) ↔
      ∀ l : List ι, phi a (l.map t) s ≤ (l.map r).sum := by
  rw [Hand.admissible_range]
  refine forall_congr' fun l => ?_
  have h : GoodList S (l.map t) := by
    intro k hk; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk; exact valid i
  have sum : (l.map (fun i => (t i).bid s (r i))).prod.val =
      bases (l.map t) s + Money.cast s.u (l.map r).sum := by
    simp [Bid.val_list_prod,List.map_map,bid,Function.comp_def,
      List.sum_map_add,bases,map_list_sum]
  have eq : (l.map (fun i => (t i).bid s (r i))).prod.pile = piles (l.map t) S := by
    rw [Bid.pile_list_prod,piles,List.map_map,List.map_map]; rfl
  rw [Hand.Safe,sum,eq,
    h.floor_eq, mixedCash, Money.mk_cast.mpr ((h.regular a).tendsto s),
    WithBot.coe_le_coe]
  rw [add_comm (bases _ _), add_le_add_iff_right, Money.cast_le]

end OAI.NumberTheory.BSD.RADCOM.Stamp
