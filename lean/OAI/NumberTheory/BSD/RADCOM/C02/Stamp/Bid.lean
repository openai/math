module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Trick

/-!
# Admissible bids

A bid is an upper bound on prospective price. A menu of bids is
admissible if on products it bounds the floor from above.
We maximize the admissible set of bids (a way to minimize prices).

No finiteness-of-excess condition is used **in Zorn itself**;
for maximal bids to determine actual prices, we will require a
finite-real-excess bid for every live pile. The layout identity trick
will let us check it just for layout identities.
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

@[ext] structure Bid (s : Spec S) (D : Decor τ) where
  pile : Pile S D
  val : Money s.u

namespace Bid

instance : CommMonoid (Bid s D) where
  mul b c := ⟨b.pile * c.pile, b.val + c.val⟩
  one := ⟨1,0⟩
  npow n b := ⟨b.pile ^ n, n • b.val⟩
  npow_zero _ := Bid.ext (pow_zero _) (zero_nsmul _)
  npow_succ _ _ := Bid.ext (pow_succ ..) (succ_nsmul ..)
  mul_assoc _ _ _ := Bid.ext (mul_assoc ..) (add_assoc ..)
  mul_comm _ _ := Bid.ext (mul_comm ..) (add_comm ..)
  one_mul _ := Bid.ext (one_mul _) (zero_add _)
  mul_one _ := Bid.ext (mul_one _) (add_zero _)

@[simp] lemma pile_one : (1 : Bid s D).pile = 1 := rfl
@[simp] lemma val_one : (1 : Bid s D).val = 0 := rfl
@[simp] lemma pile_mul (b c : Bid s D) : (b * c).pile = b.pile * c.pile := rfl
@[simp] lemma val_mul (b c : Bid s D) : (b * c).val = b.val + c.val := rfl
@[simp] lemma pile_pow (b : Bid s D) (n : ℕ) : (b ^ n).pile = b.pile ^ n := rfl
@[simp] lemma val_pow (b : Bid s D) (n : ℕ) : (b ^ n).val = n • b.val := rfl

@[simp] lemma pile_list_prod (l : List (Bid s D)) :
    l.prod.pile = (l.map Bid.pile).prod := by induction l <;> simp_all

@[simp] lemma val_list_prod (l : List (Bid s D)) :
    l.prod.val = (l.map Bid.val).sum := by induction l <;> simp_all

end Bid

namespace Hand

variable [ScoreAPI] {E : Hand s D} {a : ℝ} {m : Set (Bid s D)}

def Safe (E : Hand s D) (a : ℝ) (b : Bid s D) : Prop :=
  E.floor a b.pile ≤ ↑b.val

def Admissible (E : Hand s D) (a : ℝ) (m : Set (Bid s D)) : Prop :=
  ∀ l : List (Bid s D), (∀ b ∈ l, b ∈ m) → E.Safe a l.prod

lemma Admissible.safe (h : Admissible E a m) {b : Bid s D} (hb : b ∈ m) : E.Safe a b := by
  simpa using h [b] (by simpa)

lemma Admissible.mono {n : Set (Bid s D)} (sub : n ⊆ m)
    (h : Admissible E a m) : Admissible E a n :=
  fun l hl => h l (fun b hb => sub (hl b hb))

lemma Admissible.maximize_within (h : Admissible E a m) {R : Set (Bid s D)}
    (sub : m ⊆ R) :
    ∃ n, m ⊆ n ∧ Maximal (fun n => Admissible E a n ∧ n ⊆ R) n := by
  refine zorn_subset_nonempty {n | Admissible E a n ∧ n ⊆ R} ?_ m ⟨h,sub⟩
  intro c hc ch ne
  refine ⟨⋃₀ c, ⟨?_, Set.sUnion_subset fun t ht => (hc ht).2⟩,
    fun _ ht => Set.subset_sUnion_of_mem ht⟩
  intro l hl
  have : ∀ b : {b // b ∈ l}, ∃ t : c, b.1 ∈ t.1 := by
    intro b
    obtain ⟨t,ht,hb⟩ := hl b.1 b.2
    exact ⟨⟨t,ht⟩,hb⟩
  choose f p using this
  have := ne.coe_sort
  obtain ⟨t,ht⟩ := ch.directedOn.directed_val.finite_le f
  exact (hc t.property).1 l fun b hb => ht ⟨b,hb⟩ (p ⟨b,hb⟩)

lemma admissible_range {ι : Type*} (f : ι → Bid s D) :
    Admissible E a (Set.range f) ↔ ∀ l : List ι, Safe E a (l.map f).prod := by
  constructor
  · intro h l; apply h
    intro b hb; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb; exact Set.mem_range_self _
  · intro h l hl
    suffices ∃ k : List ι, k.map f = l by
      obtain ⟨k,rfl⟩ := this; exact h k
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons b l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      obtain ⟨i,rfl⟩ := hl.1
      obtain ⟨k,rfl⟩ := ih hl.2
      exact ⟨i :: k, rfl⟩

/-- Maximal on the full domain. -/
def Full (E : Hand s D) (a : ℝ) (m : Set (Bid s D)) : Prop :=
  Maximal (Admissible E a) m

lemma Admissible.maximize (h : Admissible E a m) : ∃ n, m ⊆ n ∧ Full E a n := by
  simpa [Full] using h.maximize_within (Set.subset_univ m)

lemma Full.adm (h : Full E a m) : Admissible E a m := h.1

variable {b c : Bid s D}

lemma Full.prod (h : Full E a m) (l : List (Bid s D)) (hl : ∀ b ∈ l, b ∈ m) : l.prod ∈ m := by
  let n := {b : Bid s D | ∃ k : List (Bid s D), (∀ c ∈ k, c ∈ m) ∧ k.prod = b}
  have sub : m ⊆ n := fun b hb => ⟨[b], by simp [hb], by simp⟩
  have adm : Admissible E a n := by
    intro t ht
    suffices t.prod ∈ n by
      obtain ⟨k,hk,e⟩ := this
      rw [← e]; exact h.adm k hk
    induction t with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons b t ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at ht
      obtain ⟨k,hk,rfl⟩ := ht.1
      obtain ⟨k',hk',e⟩ := ih ht.2
      exact ⟨k ++ k', fun c hc => (List.mem_append.mp hc).elim (hk c) (hk' c),
        by rw [List.prod_append,e,List.prod_cons]⟩
  exact h.2 adm sub ⟨l,hl,rfl⟩

lemma Full.one (h : Full E a m) : 1 ∈ m := h.prod [] (by simp)

lemma Full.mul (h : Full E a m) (hb : b ∈ m) (hc : c ∈ m) : b * c ∈ m := by
  simpa using h.prod [b,c] (by simp [hb,hc])

lemma Full.pow (h : Full E a m) (hb : b ∈ m) (n : ℕ) : b ^ n ∈ m := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ _ ih => rw [pow_succ]; exact h.mul ih hb

lemma Full.mem (h : Full E a m)
    (ok : ∀ n : ℕ, ∀ c ∈ m, E.Safe a (b ^ n * c)) : b ∈ m := by
  have adm : Admissible E a (insert b m) := by
    intro l hl
    suffices ∃ n : ℕ, ∃ c ∈ m, l.prod = b ^ n * c by
      obtain ⟨n,c,hc,e⟩ := this; rw [e]; exact ok n c hc
    induction l with
    | nil => exact ⟨0,1,h.one,by simp⟩
    | cons d l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      obtain ⟨n,c,hc,e⟩ := ih hl.2
      rw [List.prod_cons,e]
      rcases hl.1 with rfl|hd
      · exact ⟨n+1,c,hc,by rw [pow_succ',mul_assoc]⟩
      · exact ⟨n,d*c,h.mul hd hc,mul_left_comm ..⟩
  exact h.2 adm (Set.subset_insert _ _) (Set.mem_insert _ _)

lemma Full.tight (h : Full E a m) (bad : b ∉ m) :
    ∃ n : ℕ, 0 < n ∧ ∃ c ∈ m, ¬ E.Safe a (b ^ n * c) := by
  by_contra! q
  apply bad; apply h.mem
  rintro (_|n) c hc
  · rw [pow_zero,one_mul]; exact h.adm.safe hc
  · exact q _ (Nat.succ_pos n) _ hc

section
variable [WidthAPI]

lemma Stage.unsafe_mul (stage : Stage E a)
    (hb : ¬ E.Safe a b) (hc : ¬ E.Safe a c) : ¬ E.Safe a (b * c) := by
  rw [Safe, not_le, Bid.pile_mul, Bid.val_mul, WithBot.coe_add]
  refine lt_of_lt_of_le ?_ (stage.superadd _ _)
  rw [Safe, not_le] at hb hc
  exact ((WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mpr hb).trans_le
    (add_le_add le_rfl hc.le)

lemma Stage.unsafe_pow (stage : Stage E a)
    (hb : ¬ E.Safe a b) {n : ℕ} (hn : 0 < n) : ¬ E.Safe a (b ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]; exact hb
  | succ _ _ ih => rw [pow_succ]; exact stage.unsafe_mul ih hb

lemma Full.not_mul (stage : Stage E a) (h : Full E a m) (hb : b ∉ m) (hc : c ∉ m) :
    b * c ∉ m := by
  intro p
  obtain ⟨n,hn,d,hd,ud⟩ := h.tight hb
  obtain ⟨k,hk,e,he,ue⟩ := h.tight hc
  apply stage.unsafe_mul (stage.unsafe_pow ud hk) (stage.unsafe_pow ue hn)
  apply h.adm.safe
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_mul, ← pow_mul, mul_comm k,
    ← mul_pow]
  exact h.mul (h.pow p _) (h.mul (h.pow hd _) (h.pow he _))

end

variable {x y : Pile S D} {u v : Money s.u}

lemma Full.swap (h : Full E a m) (p : E.Swap a x y u) (hy : (⟨y,v⟩ : Bid s D) ∈ m) :
    (⟨x,v+u⟩ : Bid s D) ∈ m := by
  apply h.mem
  intro n c hc
  have q := h.adm.safe (h.mul (h.pow hy n) hc)
  simp only [Safe, Bid.pile_mul, Bid.pile_pow, Bid.val_mul, Bid.val_pow] at q ⊢
  rw [nsmul_add, add_right_comm, WithBot.coe_add]
  exact (p.pow n c.pile).trans (add_le_add q le_rfl)

lemma Full.up (h : Full E a m) (hx : (⟨x,u⟩ : Bid s D) ∈ m) (le : u ≤ v) :
    (⟨x,v⟩ : Bid s D) ∈ m := by
  simpa using h.swap ((Swap.refl x).mono (sub_nonneg.mpr le)) hx

omit [ScoreAPI] in
lemma bot_le_of_eps {z : WithBot (Money s.u)} {v : Money s.u} (n : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → z ≤ ↑(v + n • Money.cast s.u ε)) :
    z ≤ ↑v := by
  rcases eq_or_ne z ⊥ with rfl|hz
  · exact bot_le
  obtain ⟨z,rfl⟩ := WithBot.ne_bot_iff_exists.mp hz
  rw [WithBot.coe_le_coe]
  refine Money.le_of_eps fun ε hε => ?_
  rcases n.eq_zero_or_pos with rfl|hn
  · specialize h ε hε
    rw [zero_smul, add_zero, WithBot.coe_le_coe] at h
    exact h.trans (le_add_of_nonneg_right (Money.cast_pos.mpr hε).le)
  · specialize h (ε / n) (by positivity)
    rwa [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), WithBot.coe_le_coe] at h

lemma Full.closed (h : Full E a m)
    (ok : ∀ ε : ℝ, 0 < ε → (⟨x,v + Money.cast s.u ε⟩ : Bid s D) ∈ m) :
    (⟨x,v⟩ : Bid s D) ∈ m := by
  apply h.mem
  intro n c hc
  simp only [Safe, Bid.pile_mul, Bid.pile_pow, Bid.val_mul, Bid.val_pow]
  refine bot_le_of_eps n fun ε hε => ?_
  rw [add_right_comm, ← nsmul_add]
  exact h.adm.safe (h.mul (h.pow (ok ε hε) n) hc)

lemma Stage.raw_le (stage : Stage E a) (x : Pile S D) :
    (s.raw D).price x ≤ E.floor a x := by
  obtain ⟨g⟩ := x
  exact (E.dominates g.caged).trans (stage.le g.pile)

/-- Finite-real bids for layout identities. -/
def Funded (m : Set (Bid s D)) : Prop :=
  ∀ L, ∃ v : ℝ, (⟨Pile.wire S D L, Money.cast s.u v⟩ : Bid s D) ∈ m

lemma Full.funded_one (h : Full E a m)
    (slot : ∀ t, ∃ v : ℝ, (⟨Pile.wire S D (.one t), Money.cast s.u v⟩ : Bid s D) ∈ m) :
    Funded m := by
  choose v p using slot
  intro L
  rw [Pile.wire_slots]
  generalize (Finset.univ : Finset L.idx) = t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by rw [map_zero, Finset.prod_empty]; exact h.one⟩
  | insert i t hi ih =>
      obtain ⟨w,q⟩ := ih
      exact ⟨v (L.tag i) + w, by rw [map_add, Finset.prod_insert hi]; exact h.mul (p _) q⟩

lemma Full.minimum (stage : Stage E a) (h : Full E a m) (fund : Funded m) (hx : x.Live) :
    ∃ v : Money s.u, ∀ w, (⟨x,w⟩ : Bid s D) ∈ m ↔ v ≤ w := by
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp ((s.raw D).price_ne_bot.mpr hx)
  let s' := {c : ℝ | (⟨x,r + Money.cast s.u c⟩ : Bid s D) ∈ m}
  have bd : BddBelow s' := by
    refine ⟨0, fun c hc => ?_⟩
    have le := (stage.raw_le x).trans (h.adm.safe hc)
    change (s.raw D).price x ≤ ↑(r + Money.cast s.u c) at le
    rwa [← hr, WithBot.coe_le_coe, le_add_iff_nonneg_right, Money.cast_nonneg] at le
  have ne : s'.Nonempty := by
    obtain ⟨L,p⟩ := E.swap_wire a x hr.symm
    obtain ⟨c,q⟩ := fund L
    have le := (stage.raw_le _).trans (h.adm.safe q)
    change (s.raw D).price (Pile.wire S D L) ≤ ↑(Money.cast s.u c) at le
    rw [price_wire, WithBot.coe_le_coe] at le
    refine ⟨c+c, h.up (h.swap p q) ?_⟩
    rw [map_add, ← add_assoc, add_comm _ r]
    exact add_le_add le_rfl (add_le_add le_rfl le)
  have mem : sInf s' ∈ s' := by
    apply h.closed
    intro ε hε
    obtain ⟨c,hc,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf s') hε)
    apply h.up hc
    rw [add_assoc, ← map_add, add_le_add_iff_left, Money.cast_le]
    exact lt.le
  refine ⟨r + Money.cast s.u (sInf s'), fun w => ⟨fun hw => Money.le_of_eps ?_, h.up mem⟩⟩
  intro ε hε
  by_contra! lt
  rw [← lt_sub_iff_add_lt, add_sub_assoc, ← map_sub] at lt
  exact (csInf_le bd (show sInf s' - ε ∈ s' from h.up hw lt.le)).not_gt (sub_lt_self _ hε)

/-! ## Prices read from a full menu -/

structure Read (E : Hand s D) (a : ℝ) (m : Set (Bid s D))
    (f : Pile S D → WithBot (Money s.u)) : Prop where
  stage : Stage E a
  full : Full E a m
  ne_bot (x : Pile S D) : f x ≠ ⊥ ↔ x.Live
  mem {x : Pile S D} (hx : x.Live) (v : Money s.u) :
    (⟨x,v⟩ : Bid s D) ∈ m ↔ f x ≤ ↑v

lemma Full.read (stage : Stage E a) (h : Full E a m) (fund : Funded m) :
    ∃ f, Read E a m f := by
  choose v p using (fun x => h.minimum (x := x) stage fund)
  refine ⟨fun x => if hx : x.Live then ↑(v x hx) else ⊥, stage, h, ?_, ?_⟩
  · intro x; by_cases hx : x.Live <;> simp [hx]
  · intro x hx w; rw [dite_eq_left hx, p x hx, WithBot.coe_le_coe]

namespace Read

variable {f : Pile S D → WithBot (Money s.u)}

lemma upper (r : Read E a m f) (hx : (⟨x,v⟩ : Bid s D) ∈ m) :
    f x ≤ ↑v := by
  rcases eq_or_ne (f x) ⊥ with h|h
  · rw [h]; exact bot_le
  · exact (r.mem ((r.ne_bot x).mp h) _).mp hx

lemma get (r : Read E a m f) (hx : x.Live) :
    ∃ v : Money s.u, f x = ↑v ∧ (⟨x,v⟩ : Bid s D) ∈ m := by
  obtain ⟨v,e⟩ := WithBot.ne_bot_iff_exists.mp ((r.ne_bot _).mpr hx)
  exact ⟨v,e.symm,(r.mem hx _).mpr e.ge⟩

lemma lower (r : Read E a m f) (x : Pile S D) : E.floor a x ≤ f x := by
  rcases eq_or_ne (E.floor a x) ⊥ with h|h
  · exact h.le.trans bot_le
  · obtain ⟨v,e,p⟩ := r.get ((E.floor_ne_bot a _).mp h)
    rw [e]; exact r.full.adm.safe p

lemma swap (r : Read E a m f) (p : E.Swap a x y u) : f x ≤ f y + ↑u := by
  rcases eq_or_ne (f x) ⊥ with h|h
  · exact h.le.trans bot_le
  · obtain ⟨v,e,q⟩ := r.get (p.live ((r.ne_bot _).mp h))
    rw [e, ← WithBot.coe_add]
    exact r.upper (r.full.swap p q)

lemma swap_zero (r : Read E a m f) (p : E.Swap a x y 0 ∧ E.Swap a y x 0) :
    f x = f y := by
  apply le_antisymm
  · simpa using r.swap p.1
  · simpa using r.swap p.2

variable [WidthAPI]

lemma mul (r : Read E a m f) (x y : Pile S D) : f (x*y) = f x + f y := by
  by_cases h : (x*y).Live
  swap
  · have k : f (x*y) ≠ ⊥ ↔ f x + f y ≠ ⊥ := by simp [r.ne_bot]
    have e := mt (r.ne_bot _).mp h
    exact (not_ne_iff.mp e).trans (not_ne_iff.mp (mt k.mpr e)).symm
  obtain ⟨hx,hy⟩ := (Pile.live_mul ..).mp h
  obtain ⟨u,ex,p⟩ := r.get hx
  obtain ⟨v,ey,q⟩ := r.get hy
  obtain ⟨w,e,_⟩ := r.get h
  rw [ex, ey, ← WithBot.coe_add]
  refine le_antisymm (r.upper (r.full.mul p q)) ?_
  rw [e, WithBot.coe_le_coe]
  refine Money.le_of_eps fun ε hε => ?_
  let c := Money.cast s.u (ε/2)
  have hc : 0 < c := Money.cast_pos.mpr (by positivity)
  have p' : (⟨x,u-c⟩ : Bid s D) ∉ m := by
    rw [r.mem hx, ex, WithBot.coe_le_coe, not_le]
    exact sub_lt_self _ hc
  have q' : (⟨y,v-c⟩ : Bid s D) ∉ m := by
    rw [r.mem hy, ey, WithBot.coe_le_coe, not_le]
    exact sub_lt_self _ hc
  have bad : (⟨x*y,u-c+(v-c)⟩ : Bid s D) ∉ m := r.full.not_mul r.stage p' q'
  rw [r.mem h, e, WithBot.coe_le_coe, not_le,
    sub_add_sub_comm, show c+c = Money.cast s.u ε by simp [c, ← map_add],
    sub_lt_iff_lt_add] at bad
  exact bad.le

omit [WidthAPI] in
lemma spectator (r : Read E a m f) (hx : x.Spectator) : f x = E.price x := by
  refine le_antisymm ?_ ((r.stage.le x).trans (r.lower x))
  rcases eq_or_ne (f x) ⊥ with h|h
  · exact h.le.trans bot_le
  obtain ⟨v,e⟩ := WithBot.ne_bot_iff_exists.mp (E.price_ne_bot.mpr ((r.ne_bot x).mp h))
  have p := (E.swap_drop a hx e.symm 1).1
  rw [mul_one] at p
  have q := r.upper (r.full.swap p (v := 0) r.full.one)
  rwa [zero_add, e] at q

lemma exists_hand (r : Read E a m f) : ∃ F : Hand s D, F.price = f := by
  let F : Hand s D := {
    val := fun g => if h : Caged S.u g then f h.pile else ⊥
    ne_bot := by
      intro _ g h
      rw [dite_eq_left h]; exact r.ne_bot _
    dominates := by
      intro _ g h
      rw [dite_eq_left h]; exact (r.stage.raw_le h.pile).trans (r.lower _)
    empty := by
      intro g h
      rw [dite_eq_left h, r.spectator ⟨g,h,rfl⟩]
      exact E.empty h
    prod := by
      intro _ _ g k h p
      rw [dite_eq_left h, dite_eq_left p, dite_eq_left (h.mul p)]
      exact r.mul h.pile p.pile
    rename := by
      intro _ _ g h e; rw [dite_eq_left h, dite_eq_left (h.rename e), Caged.pile_rename]
    cheaper := by
      intro _ _ _ _ h k p; rw [dite_eq_left h,dite_eq_left k]
      exact r.swap (E.swap_cheaper a h k p) }
  refine ⟨F, ?_⟩
  funext x
  cases x using Pile.ind with
  | mk g =>
    change (if h : Caged S.u g.card then f h.pile else ⊥) = _
    rw [dite_eq_left g.caged]
    exact (r.swap_zero (E.swap_erase a g.pile)).symm

variable {F : Hand s D}
omit [WidthAPI]

lemma tight (r : Read E a m F.price) : Tight E F a := by
  intro x hx ε hε
  obtain ⟨v,e,_⟩ := r.get hx
  have bad : (⟨x,v - Money.cast s.u ε⟩ : Bid s D) ∉ m := by
    rw [r.mem hx, e, WithBot.coe_le_coe, not_le]
    exact sub_lt_self _ (Money.cast_pos.mpr hε)
  obtain ⟨n,hn,⟨y,w⟩,p,q⟩ := r.full.tight bad
  change ¬ E.floor a (x ^ n * y) ≤ ↑(n • (v - Money.cast s.u ε) + w) at q
  rw [not_le] at q
  have live := (E.floor_ne_bot a _).mp (ne_bot_of_gt q)
  rw [Pile.live_mul] at live
  refine ⟨n,hn,y,live.2,?_⟩
  intro z
  rw [fee_le_iff, add_right_comm,
    ← neg_neg (Money.cast s.u (z.rent a)), ← fee_le_iff]

  refine le_trans ?_ q.le
  rw [price_mul, price_pow, e, ← WithBot.coe_nsmul,
    ← nsmul_eq_mul, map_nsmul, add_right_comm, ← WithBot.coe_add,
    nsmul_sub, sub_eq_add_neg, WithBot.coe_add _ w]
  exact add_le_add le_rfl (r.upper p)

lemma relay (r : Read E a m F.price) : F.Relay a := by
  intro L g hg σ p
  let x := Scroll.plain hg
  have t : Pile.Turn a x.pile (x.twirl σ).pile := ⟨x,σ,p,rfl,rfl⟩
  exact (r.swap_zero (E.swap_turn a t)).symm

end Read

/-- New hand after marking or shortening. -/
structure Step (E : Hand s D) (a : ℝ) (F : Hand s D) : Prop where
  le (x : Pile S D) : E.price x ≤ F.price x
  lower (x : Pile S D) : E.floor a x ≤ F.price x
  relay : F.Relay a
  picker : F.Picker

lemma Admissible.extend [WidthAPI] (stage : Stage E a) (adm : Admissible E a m)
    (fund : ∀ n, m ⊆ n → Full E a n → Funded n) :
    ∃ F, Step E a F ∧ ∀ b ∈ m, F.price b.pile ≤ ↑b.val := by
  obtain ⟨n,sub,h⟩ := adm.maximize
  obtain ⟨f,r⟩ := h.read stage (fund n sub h)
  obtain ⟨F,rfl⟩ := r.exists_hand
  have le (x) := (stage.le x).trans (r.lower x)
  exact ⟨F, ⟨le,r.lower,r.relay,picker_step stage.pos r.relay le r.tight stage.picker⟩,
    fun _ hb => r.upper (sub hb)⟩

variable {F : Hand s D}

lemma price_list (F : Hand s D) (l : List (Pile S D)) :
    F.price l.prod = (l.map F.price).sum := by
  induction l <;> simp_all [price_one,price_mul]

lemma Step.admissible (step : Step E a F)
    (p : ∀ b ∈ m, F.price b.pile ≤ ↑b.val) : Admissible E a m := by
  intro l hl
  apply (step.lower _).trans
  induction l with
  | nil => simp [price_one]
  | cons b l ih =>
      rw [List.prod_cons, Bid.pile_mul, price_mul, Bid.val_mul, WithBot.coe_add]
      simp only [List.mem_cons, forall_eq_or_imp] at hl
      exact add_le_add (p _ hl.1) (ih hl.2)

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
