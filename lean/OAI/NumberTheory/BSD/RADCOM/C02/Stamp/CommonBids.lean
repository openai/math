module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.ContactSeed
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour

/-!
# Common bids

For rational comparison cards at fixed positive separations, bids
are measured in real currency, as the raw prices are real.
Mixed-list admissibility for these bids depends only on the common cold quote.
Maximize a set of these bids (including contact bids) subject to admissibility.
Any hand extension respecting the bids must hit all threshold prices exactly.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

abbrev toField (K : Type) [Field K] {R : Type} (g : Gen ℚ R) :=
  g.map (fun a => (a : K))

section baseChange

variable (K) {R : Type}

omit [CharZero K] in
lemma toField_eq (g : Gen ℚ R) (M : Matrix R g.X K)
    (h : ∀ r x, ↑(g.T r x) = M r x) :
    toField K g = {(toField K g) with T := M} := by
  have p : (toField K g).T = M := Matrix.ext h
  subst M; rfl

lemma toField_prod {N : Layout τ} (g : Card ℚ D L) (h : Card ℚ D N) :
    toField K (D.prod g h) = D.prod (toField K g) (toField K h) := by
  refine toField_eq K (D.prod g h) (D.prod (toField K g) (toField K h)).T ?_
  exact fun _ _ => Rat.cast_mul ..

omit [CharZero K] in
lemma toField_one (D : Decor τ) (L : Layout τ) :
    toField K (D.idCard ℚ L) = D.idCard K L := by
  refine toField_eq K (D.idCard ℚ L) (D.idCard K L).T ?_
  intro r x
  simp [Decor.idCard, Gen.wire_apply]
  split_ifs <;> simp

omit [CharZero K] in
lemma toField_card (r : QRC D) (H : ℝ) :
    toField K (r.card ℚ H) = r.card K H := by
  refine toField_eq K (r.card ℚ H) (r.card K H).T ?_
  rintro u ⟨a,c⟩; simp [QRC.card_val]

end baseChange

variable {c : Cold D}

lemma Spec.Common.ordinary [ScoreAPI] (h : s.Common c) (g : Card ℚ D L)
    (p : Live S.u (fun _ => toField K g)) :
    s.ordinary D (fun _ => toField K g) = ↑(Money.cast s.u (c g)) := by
  rw [← Money.mk_cast.mpr (h g)]
  exact Money.bill_of_coe ((s.eventually_fst.mpr p).mono fun q hq =>
    (coe_unbotD ((D.quote_ne_bot ..).mpr hq) _).symm)

structure Tile (D : Decor τ) where
  L : Layout τ
  g : Card ℚ D L
  v : ℝ

namespace Tile

def one : Tile D := ⟨empty, D.idCard ℚ empty, 0⟩

def mul (x y : Tile D) : Tile D := ⟨_, D.prod x.g y.g, x.v + y.v⟩

def bid (x : Tile D) (s : Spec S) : Bid s D :=
  ⟨(caged_const (toField K x.g)).pile,Money.cast s.u x.v⟩

lemma bid_one (s : Spec S) : (one (D := D)).bid s = 1 := by
  unfold bid; simp only [one,toField_one,map_zero]; rfl

lemma bid_mul (x y : Tile D) (s : Spec S) :
    (x.mul y).bid s = x.bid s * y.bid s := by
  unfold bid; simp only [mul,toField_prod,map_add]; rfl

def Safe (x : Tile D) (c : Cold D) (a : ℝ) : Prop :=
  c (D.fan a id x.g) - rent a x.L ≤ x.v

lemma safe_iff [ScoreAPI] (h : s.Common c) (x : Tile D) (a : ℝ) (p : (x.bid s).pile.Live) :
    (s.raw D).Safe a (x.bid s) ↔ x.Safe c a := by
  have q := h.ordinary (D.fan a id x.g) (show ((x.bid s).pile.tag a).Live from
    (Pile.live_tag ..).mpr p)
  change s.ordinary D (fun _ => toField K (D.fan a id x.g)) +
      ↑(-(Money.cast s.u) (rent a x.L)) ≤ ↑(Money.cast s.u x.v) ↔ _
  rw [q, ← WithBot.coe_add, WithBot.coe_le_coe, ← sub_eq_add_neg, ← map_sub, Money.cast_le]
  rfl

end Tile

@[instance_reducible] def QRC.reed (r : QRC D) (S : Setup K I) : Reed S D where
  lay := r.L
  rows := Rows.const I r.r
  y _ := r.box.toGen K
  b := r.box.radius
  nonneg := r.box.radius_nonneg
  close := QBox.seqClose_origin S r.good

structure Quest (D : Decor τ) where
  r : QRC D
  H : ℝ
  pos : 0 < H

def Quest.ident (D : Decor τ) (L : Layout τ) : Quest D := ⟨.identity D L, 1, one_pos⟩

namespace Quest

variable (q : Quest D)

abbrev ticket (K : Type) [Field K] (I : Type 1) := q.r.ticket K I q.H

lemma valid (S : Setup K I) : (q.ticket K I).Valid S q.r.box.radius :=
  (q.r.reed S).valid q.pos

def base : ℝ := q.H * Real.log (Nat.card q.r.r)
def raw (c : Cold D) : ℝ := q.r.raw c q.H

def tile (v : ℝ) : Tile D := ⟨_, q.r.card ℚ q.H, q.base + v⟩

variable [ScoreAPI] [WidthAPI]

lemma base_eq (s : Spec S) :
    (q.ticket K I).baseCash s = Money.cast s.u q.base :=
  ((q.r.reed S).base q.pos).trans (s.mkMoney_const q.base)

lemma tile_bid (s : Spec S) (v) :
    (q.tile v).bid s = (q.ticket K I).bid s v := by
  rw [Ticket.bid, (q.valid S).pile_eq, q.base_eq, ← map_add]
  unfold Tile.bid; simp only [tile,toField_card]

lemma price_raw (h : s.Common c) :
    (s.raw D).price ((q.ticket K I).pile S) =
      ↑((q.ticket K I).baseCash s + Money.cast s.u (q.raw c)) := by
  rw [q.base_eq, ← map_add, (q.valid S).pile_eq,
    show q.base + q.raw c = c (q.r.card ℚ q.H) from add_sub_cancel ..]
  change s.ordinary D (fun _ => q.r.card K q.H) = _
  rw [← toField_card]
  exact h.ordinary _ (by rw [toField_card]; exact q.r.live_card ..)

end Quest

def Ticket.total (t : Ticket D K I) (F : Hand s D) : Money s.u :=
  Money.cast s.u (t.adjusted F) + F.tax t.L

def Bid.Accept (b : Bid s D) [ScoreAPI] (F : Hand s D) : Prop :=
  F.price b.pile ≤ ↑b.val

abbrev Quest.total (q : Quest D) (F : Hand s D) := (q.ticket K I).total F

section

variable [ScoreAPI] [WidthAPI] [GetsAPI]

lemma Ticket.Valid.price_total {t : Ticket D K I} {b} (p : t.Valid S b) (F : Hand s D) :
    F.price (t.pile S) = ↑(t.baseCash s + t.total F) := p.price F

lemma Ticket.Valid.accept {t : Ticket D K I} {b} (p : t.Valid S b) (F : Hand s D) (v : ℝ) :
    (t.bid s v).Accept F ↔ t.total F ≤ Money.cast s.u v := by
  simp only [Bid.Accept,bid,p.price_total, WithBot.coe_le_coe, add_le_add_iff_left]

lemma Quest.total_raw (q : Quest D) (h : s.Common c) :
    q.total (s.raw D) = Money.cast s.u (q.raw c) := by
  simpa only [(q.valid S).price_total, WithBot.coe_eq_coe, add_right_inj] using q.price_raw h

lemma Quest.dominates (q : Quest D) (h : s.Common c) (F : Hand s D) :
    Money.cast s.u (q.raw c) ≤ q.total F := by
  have p : (s.raw D).price ((q.ticket K I).pile S) ≤ F.price ((q.ticket K I).pile S) := by
    rw [(q.valid S).pile_eq]; exact F.dominates (q.valid S).card_caged
  rwa [q.price_raw h, (q.valid S).price_total, WithBot.coe_le_coe, add_le_add_iff_left] at p

lemma Quest.ident_total (F : Hand s D) (L : Layout τ) :
    (Quest.ident D L).total F = F.tax L := by
  have h := ((Quest.ident D L).valid S).abs_adjusted F
  have he : (Quest.ident D L).r.box.radius = 0 := QBox.radius_units
  rw [he, abs_nonpos_iff] at h
  unfold Quest.total Ticket.total
  rw [h,map_zero,zero_add]
  rfl

end

structure Offer (D : Decor τ) where
  q : Quest D
  v : ℝ

namespace Offer

def aggregate : List (Offer D) → Tile D
  | [] => Tile.one
  | o :: l => (o.q.tile o.v).mul (aggregate l)

def Fair (c : Cold D) (a : ℝ) (m : Set (Offer D)) : Prop :=
  ∀ l, (∀ o ∈ l, o ∈ m) → (aggregate l).Safe c a

variable {a : ℝ} {m : Set (Offer D)}

lemma Fair.maximize (h : Fair c a m) :
    ∃ n, m ⊆ n ∧ Maximal (Fair c a) n := by
  refine zorn_subset_nonempty {n | Fair c a n} ?_ m h
  intro d hd ch ne
  refine ⟨⋃₀ d, ?_, fun _ ht => Set.subset_sUnion_of_mem ht⟩
  intro l hl
  have : ∀ o : {o // o ∈ l}, ∃ t : d, o.1 ∈ t.1 := by
    intro o
    obtain ⟨t,ht,ho⟩ := hl o.1 o.2
    exact ⟨⟨t,ht⟩,ho⟩
  choose f p using this
  have := ne.coe_sort
  obtain ⟨t,ht⟩ := ch.directedOn.directed_val.finite_le f
  exact hd t.property l fun o ho => ht ⟨o,ho⟩ (p ⟨o,ho⟩)

def bid (s : Spec S) (o : Offer D) := (o.q.ticket K I).bid s o.v

variable [ScoreAPI] [WidthAPI]

lemma safe_iff (h : s.Common c) (l : List (Offer D)) (a : ℝ) :
    (s.raw D).Safe a (l.map (bid s)).prod ↔ (aggregate l).Safe c a := by
  have eq : (aggregate l).bid s = (l.map (bid s)).prod := by
    induction l <;> simp_all [aggregate,bid,Tile.bid_one,Tile.bid_mul,Quest.tile_bid]
  rw [← eq]
  apply Tile.safe_iff h
  rw [eq]
  clear eq
  induction l with
  | nil => exact Pile.live_one
  | cons o _ ih => exact (Pile.live_mul ..).mpr ⟨(o.q.valid S).pile_live, ih⟩

lemma fair_iff (h : s.Common c) :
    Fair c a m ↔ (s.raw D).Admissible a (bid s '' m) := by
  constructor
  · intro p
    rw [Set.image_eq_range]
    rw [Hand.admissible_range]
    intro l
    have q := p (l.map Subtype.val) (by
      intro o ho; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ho; exact x.property)
    rw [← safe_iff h, List.map_map] at q
    exact q
  · intro adm l hl
    rw [← safe_iff h]
    refine adm _ fun b hb => ?_
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hb
    exact ⟨o,hl _ ho,rfl⟩

end Offer

def Contact.quest (k : Contact D) {a : ℝ} (ha : 0 < a) (t : τ) : Quest D :=
  ⟨k.rc t,a,ha⟩

def Contact.offer (k : Contact D) (c : Cold D) {a : ℝ} (ha : 0 < a) (t : τ) : Offer D :=
  ⟨k.quest ha t, (k.quest ha t).raw c⟩

/-- Fixed marking distance; maximal fair menu. -/
structure Session (c : Cold D) (k : Contact D) where
  a : ℝ
  pos : 0 < a
  m : Set (Offer D)
  max : Maximal (Offer.Fair c a) m
  seed (t : τ) : k.offer c pos t ∈ m

namespace Session

lemma make [ScoreAPI] [WidthAPI] (h : s.Common c) (k : Contact D)
    {a : ℝ} (ha : 0 < a) : ∃ z : Session c k, z.a = a := by
  have seed : Offer.Fair c a (Set.range (k.offer c ha)) := by
    rw [Offer.fair_iff h, ← Set.range_comp]
    refine Wreath.admissible (fun t => (k.rc t).card K a) _ ha ?_ _ ?_ ?_
    · intro t p hp
      rcases (k.rc t).card_supp K a hp with e | e
      · simp [e]
      · exact .inl e
    · intro t
      exact ((k.quest ha t).valid S).pile_eq
    · intro t
      exact le_of_eq ((k.quest ha t).price_raw h)
  obtain ⟨m,p,mx⟩ := seed.maximize
  exact ⟨⟨a,ha,m,mx,fun t => p (Set.mem_range_self t)⟩, rfl⟩

variable {k : Contact D}

def quote (z : Session c k) (q : Quest D) : ℝ :=
  sInf {v : ℝ | ⟨q,v⟩ ∈ z.m}

def tax (z : Session c k) (L : Layout τ) := z.quote (.ident D L)

variable [ScoreAPI]

/-- An acceptable marking step for this session. -/
structure Holds (z : Session c k) (F : Hand s D) : Prop where
  common : s.Common c
  step : (s.raw D).Step z.a F
  upper (o) : o ∈ z.m → o.q.total F ≤ Money.cast s.u o.v

variable [WidthAPI] [GetsAPI]

lemma first [FanBound] [SliceAPI] (z : Session c k) (h : s.Common c) :
    ∃ F : Hand s D, z.Holds F := by
  have adm := (Offer.fair_iff h).mp z.max.1
  obtain ⟨F,step,ok⟩ := adm.extend (Hand.stage_raw s D z.pos) (by
    intro n sub full
    refine full.funded_one (fun t => ?_)
    exact ((k.quest z.pos t).valid S).fund full
      (sub (show (k.offer c z.pos t).bid s ∈ _ from ⟨_,z.seed t,rfl⟩)))
  exact ⟨F,h,step,fun o ho => ((o.q.valid S).accept F o.v).mp
    (ok (o.bid s) ⟨o,ho,rfl⟩)⟩

variable {z : Session c k} {F : Hand s D}

lemma Holds.contact (h : z.Holds F) (t : τ) :
    (k.quest z.pos t).total F = Money.cast s.u ((k.quest z.pos t).raw c) :=
  le_antisymm (h.upper (k.offer c z.pos t) (z.seed t)) ((k.quest z.pos t).dominates h.common F)

lemma Holds.real_tax (h : z.Holds F) (L : Layout τ) : ∃ r, F.tax L = Money.cast s.u r := by
  let q := k.quest z.pos
  use ∑ i, ((q (L.tag i)).raw c - ((q (L.tag i)).ticket K I).adjusted F)
  rw [map_sum,F.tax_slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub,eq_sub_iff_add_eq,add_comm]
  exact h.contact _

lemma Holds.threshold (h : z.Holds F) :
    z.m = {o | o.q.total F ≤ Money.cast s.u o.v} := by
  have p : z.m ⊆ {o | o.q.total F ≤ Money.cast s.u o.v} := fun o ho => h.upper o ho
  refine Set.Subset.antisymm p (z.max.2 ?_ p)
  rw [Offer.fair_iff h.common]
  refine h.step.admissible ?_
  rintro _ ⟨o,ho,rfl⟩
  exact ((o.q.valid S).accept F o.v).mpr ho

lemma Holds.total (h : z.Holds F) (q : Quest D) :
    q.total F = Money.cast s.u (z.quote q) := by
  obtain ⟨r,hr⟩ : ∃ r, q.total F = Money.cast s.u r := by
    obtain ⟨t,ht⟩ := h.real_tax (q.ticket K I).L
    exact ⟨(q.ticket K I).adjusted F + t, by rw [map_add,←ht]; rfl⟩
  rw [quote,h.threshold]
  change _ = Money.cast s.u (sInf {v : ℝ | q.total F ≤ Money.cast s.u v})
  rw [hr]
  simp only [Money.cast_le]
  rw [show {v | r ≤ v} = Set.Ici r from rfl, csInf_Ici]

lemma Holds.tax (h : z.Holds F) (L : Layout τ) :
    F.tax L = Money.cast s.u (z.tax L) :=
  (Quest.ident_total F L).symm.trans (h.total _)

lemma Holds.sealed (h : z.Holds F) : F.Sealed z.a z.tax :=
  ⟨z.pos,h.step.relay,h.step.picker,h.tax⟩

lemma Holds.adjusted (h : z.Holds F) (q : Quest D) :
    (q.ticket K I).adjusted F + z.tax q.r.L = z.quote q := by
  apply (Money.cast_strictMono s.u).injective
  rw [map_add, ← h.tax]
  exact h.total q

lemma Holds.contact_quote (h : z.Holds F) (t : τ) :
    z.quote (k.quest z.pos t) = (k.quest z.pos t).raw c := by
  apply (Money.cast_strictMono s.u).injective
  rw [← h.total, h.contact]

lemma Holds.mem (h : z.Holds F) (o : Offer D) :
    o ∈ z.m ↔ z.quote o.q ≤ o.v := by
  rw [h.threshold, Set.mem_ofPred_eq, h.total, Money.cast_le]

end Session
end OAI.NumberTheory.BSD.RADCOM.Stamp
