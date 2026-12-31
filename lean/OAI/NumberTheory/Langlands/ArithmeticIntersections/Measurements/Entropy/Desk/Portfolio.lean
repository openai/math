module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Start

/-!
# Initial purchases at scale

Actual packets can be put on stage at a common site, with actors
ready, exposing all lanes at once. Arity may vary. For any finite shopping list this
produces a stage serving n copies of the list, for some n>0, at price
below n times any strict upper bound on total ticket value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

def Purchase (T : Teller V) (v : Orders) (c : ℝ) :=
  ∃ x : Load T, ∀ m (p : Past x m), ∃ (L : Type) (_ : Finite L) (_ : Nonempty L)
    (R : Root p L) (A : Stack V L) (I : Invoice A),
    Made R A c ∧ Ready A I.cast ∧ Usable R I.cast ∧ I.orders = v

namespace Purchase

lemma zero : Purchase T 0 0 :=
  ⟨Load.nil T,fun _ p => ⟨_,inferInstance,inferInstance,_,_,0,Made.nil p,
    sound_unit.live.ready,Usable.empty,rfl⟩⟩

variable {v w : Orders} {c d : ℝ}

lemma add [SaveAPI] (h : Purchase T v c) (k : Purchase T w d) :
    Purchase T (v+w) (c+d) := by
  obtain ⟨x,h⟩ := h; obtain ⟨y,k⟩ := k
  refine ⟨x.both y,fun _ r => ?_⟩
  obtain ⟨p,q,rfl⟩ := r.split
  obtain ⟨_,_,_,_,_,I,b,g,i,e⟩ := h _ p
  obtain ⟨_,_,_,_,_,J,f,u,j,a⟩ := k _ q
  refine ⟨_,inferInstance,inferInstance,_,_,I.along extension_fst + J.along extension_snd,
    b.both f,?_,?_,?_⟩

  · rw [Invoice.cast_add,Invoice.cast_along,Invoice.cast_along]
    exact g.both u
  · rw [Invoice.cast_add,Invoice.cast_along,Invoice.cast_along]
    exact i.fst.add j.snd
  · rw [Invoice.orders_add,Invoice.orders_along,Invoice.orders_along,e,a]


lemma fill {t : Ticket} (a : Basket T t) (k : T.h a.u < c) :
    Purchase T {⟨0,a.n,t⟩} c := by
  refine ⟨Load.one T a.u a.legal,fun _ p => ?_⟩
  obtain ⟨A,h,e,r⟩ := Root.admit_packet p a.ready k
  have on : t.On A a.n ⟨⟨0,t.o⟩,a.u.port.code,a.n * t.energy⟩ :=
    ⟨a.pos,0,a.lane,fun i => by rw [e]; exact Root.hatch p (fun _ g => a.marks _ g i),
      by rw [a.joint]⟩
  refine ⟨_,inferInstance,inferInstance,_,_,{(⟨_,_,_,on⟩ : Entry A)},h,r,
    Usable.empty.cons ⟨TailClock.zero,?_⟩,rfl⟩
  rw [Root.one_code]

variable {t : Ticket} {m n : ℕ}

lemma of_order {A : Stack V L} {i : Entry A} (e : i.order = ⟨0,n,t⟩) :
    i.a.b.clock = 0 ∧ t.On A n i.a :=
  let ⟨h,rfl,rfl⟩ := (Item.mk.injEq ..).mp e
  ⟨h,i.on⟩

/-- Combine repeated purchases into one actor exposing all lanes. -/
lemma fold (h : Purchase T (⟨0,m,t⟩ ::ₘ {⟨0,n,t⟩}) c) :
    Purchase T {⟨0,m+n,t⟩} c := by
  classical
  obtain ⟨x,h⟩ := h
  refine ⟨x,fun k p => ?_⟩
  obtain ⟨L,_,_,_,A,I,g,r,u,e⟩ := h k p
  obtain ⟨i,hi,ei,k⟩ := (map_eq_cons ..).mpr e
  obtain ⟨j,l,ej⟩ := map_eq_singleton.mp k
  rw [← cons_erase hi,l] at r u
  obtain ⟨c₁,hm,d,y,hy,ay⟩ := of_order ei
  obtain ⟨c₂,hn,d',z,hz,az⟩ := of_order ej
  simp only [ay,az] at c₁ c₂
  subst d d'
  simp only [Invoice.cast,map_cons,map_singleton,ay,az] at r u
  have on : t.On A (m+n)
      ⟨⟨0,t.o⟩,(⨆ i, info (y i)) ⊔ ⨆ i, info (z i), m*t.energy+n*t.energy⟩ := by
    refine ⟨by omega, 0, Sum.elim y z ∘ finSumFinEquiv.symm,?_,?_⟩
    · intro i
      simp only [Function.comp_apply]
      cases finSumFinEquiv.symm i
      exact hy _
      exact hz _
    · simp only [Function.comp_apply]
      rw [finSumFinEquiv.symm.iSup_comp (g := fun i => info (Sum.elim y z i)),iSup_sum,
        Nat.cast_add,add_mul]
      rfl
  exact ⟨L,inferInstance,inferInstance,_,_,{(⟨_,_,_,on⟩ : Entry A)},g,
    Ready.merge (R := 0) r,
    Usable.empty.cons ⟨TailClock.zero,sup_le u.head.2 u.tail.head.2⟩,rfl⟩

lemma cost (h : Purchase T v c) (le : c ≤ d) : Purchase T v d :=
  let ⟨x,h⟩ := h
  ⟨x,fun _ p =>
    let ⟨_,_,_,_,_,_,g,k⟩ := h _ p
    ⟨_,inferInstance,inferInstance,_,_,_,g.cost le,k⟩⟩

variable [SaveAPI]

lemma scale (h : Purchase T {⟨0,m,t⟩} (m*c)) (hn : 0 < n) (d : m ∣ n) :
    Purchase T {⟨0,n,t⟩} (n*c) := by
  obtain ⟨k,rfl⟩ := d
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  clear hn
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => simpa
  | succ k _ ih =>
    rw [Nat.mul_succ,Nat.cast_add,add_mul]
    apply fold
    rw [← singleton_add]
    exact ih.add h

lemma of_list (w : Multiset Ticket) (h : ∀ t ∈ w, Ticket.Available t T)
    (le : (w.map T.credit).sum < c) :
    ∃ k, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n →
      Purchase T (w.map fun t => ⟨0,n,t⟩) (n*c) := by
  induction w using Multiset.induction generalizing c with
  | empty =>
    exact ⟨1,one_pos,fun _ _ _ => zero.cost (mul_nonneg (Nat.cast_nonneg _) le.le)⟩
  | cons t w ih =>
    rw [map_cons,sum_cons] at le
    obtain ⟨d,b,g⟩ := exists_between (lt_sub_iff_add_lt.mpr le)
    obtain ⟨a,l⟩ := T.buy (h _ (by simp)) b
    obtain ⟨k,r,f⟩ := ih (fun _ m => h _ (mem_cons.mpr (.inr m)))
      (c := c-d) (by linarith)
    refine ⟨a.n*k,Nat.mul_pos a.pos r,fun n hn e => ?_⟩
    rw [map_cons,← singleton_add,show ↑n * c = ↑n * d + ↑n * (c-d) by ring]
    rw [div_lt_iff₀ (by exact_mod_cast a.pos),mul_comm] at l
    exact ((fill a l).scale hn ((dvd_mul_right ..).trans e)).add
      (f n hn ((dvd_mul_left ..).trans e))

end Purchase

variable [SaveAPI]

/-- Simultaneous purchase with a common arity. -/
lemma Teller.roll_out (T : Teller V) {J : Type*} [Finite J] {t : J → Ticket}
    (ht : ∀ i, (t i).Available T) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (A : Stack V L) (a : J → Actor L),
      Purse T A (roll a) (n * ((∑ᶠ i, T.credit (t i)) + ε)) ∧
      ∀ i, (a i).b.clock = 0 ∧ (t i).On A n (a i) := by
  obtain ⟨n,hn,g⟩ := Purchase.of_list (T := T) (roll t)
    (by intro _ h; obtain ⟨_,rfl⟩ := (mem_roll ..).mp h; exact ht _)
    (c := (∑ᶠ i, T.credit (t i)) + ε) (by rw [map_roll,sum_roll]; exact lt_add_of_pos_right _ he)
  obtain ⟨x,h⟩ := g n hn dvd_rfl
  obtain ⟨_,p,b⟩ := Past.schedule x
  obtain ⟨_,_,_,_,_,I,d,r,u,e⟩ := h _ p
  rw [map_roll,← add_zero (roll _)] at e
  obtain ⟨a,_,rfl,k,_⟩ := roll_pick _ Entry.order e
  rw [Invoice.cast_add,Invoice.cast,map_roll] at r u
  exact ⟨n,hn,_,inferInstance,inferInstance,_,_,Purse.direct ⟨d,b⟩ r.left u.left,
    fun i => Purchase.of_order (k i)⟩

lemma Teller.open_one (T : Teller V) {t : Ticket}
    (ht : t.Available T) {ε : ℝ} (he : 0 < ε) :
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (A : Stack V L) (n : ℕ) (a : Actor L),
      Purse T A {a} (n * (T.credit t + ε)) ∧ a.b.clock = 0 ∧ t.On A n a := by
  obtain ⟨_,_,_,_,_,_,_,p,k⟩ := T.roll_out (t := fun _ : Unit => t) (fun _ => ht) he
  rw [roll_single,finsum_eq_sum_of_fintype,Fintype.sum_unique] at p
  exact ⟨_,inferInstance,inferInstance,_,_,_,p,k default⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
