module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Deliver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Product

/-!
# Purse at allowance c

Spectator protection. The allowance moves with the stage price
and can also be drawn against by freezing an invoiced actor.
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
  [Finite L] [Finite M] [Nonempty M]

variable {x : Load T} {p : Past x m} {Rm : Root p L} {A : Stack V L}

variable [Nonempty L]

def Guard (T : Teller V) (A : Stack V L) (U : Cast L) (r : ℝ) :=
  ∃ I : Invoice A, I.cast = U ∧ -T.value I.orders ≤ r

/-- Active cast with allowance c net of spectators. -/
def Purse (T : Teller V) (A : Stack V L) (W : Cast L) (c : ℝ) :=
  ∃ (m : ℕ) (x : Load T) (p : Past x m) (Rm : Root p L), ∃ U k, Paid Rm A k ∧
    Ready A (W+U) ∧ Usable Rm (W+U) ∧ Guard T A U (c-k)

variable {y : Load T} {q : Past y m} {Sm : Root q M} {B : Stack V M} {U : Cast L} {r c : ℝ}

namespace Guard

lemma start : Guard T A 0 0 :=
  ⟨0,rfl,by simp [Invoice.orders]⟩

lemma cost (g : Guard T A U r) {r'} (le : r ≤ r') : Guard T A U r' :=
  let ⟨I,h,k⟩ := g; ⟨I,h,k.trans le⟩

lemma along [SaveAPI] (g : Guard T A U r) {f} (e : Extension A B f) :
    Guard T B (U.pull f) r :=
  let ⟨I,h,k⟩ := g
  ⟨I.along e,by rw [Invoice.cast_along,h],by rwa [Invoice.orders_along]⟩

lemma more [SaveAPI] (g : Guard T A U r) {A'} (le : A ≤ A') : Guard T A' U r :=
  (show U.pull id = U from map_id _) ▸ g.along (extension_of_le le)

lemma freeze (g : Guard T A U r) (I : Invoice A) :
    Guard T A (I.cast + U) (r - T.value I.orders) := by
  obtain ⟨J,rfl,l⟩ := g
  exact ⟨I+J,Invoice.cast_add ..,
    by rw [Invoice.orders_add,Teller.value_add]; linarith⟩

lemma nonneg (g : Guard T A U r) (h : Paid Rm A c) (a : Ready A U) (b : Usable Rm U) :
    0 ≤ c + r := by
  obtain ⟨I,rfl,l⟩ := g
  linarith [h.wealth I a b]

end Guard

namespace Purse
variable {R S : Cast L} {a : Actor L}

lemma direct (k : Paid Rm A c) (h : Ready A R) (u : Usable Rm R) : Purse T A R c :=
  ⟨_,_,_,_,0,c,k,by simpa,by simpa,by rw [sub_self]; exact Guard.start⟩

lemma cost (h : Purse T A R c) {c'} (le : c ≤ c') : Purse T A R c' :=
  let ⟨_,_,_,_,_,_,k,e,u,g⟩ := h
  ⟨_,_,_,_,_,_,k,e,u,g.cost (by gcongr)⟩

lemma ready (h : Purse T A R c) : Ready A R :=
  let ⟨_,_,_,_,_,_,_,e,_⟩ := h
  e.left

lemma budget (h : Purse T A R c) : ∃ k, Budget A k :=
  let ⟨_,_,_,_,_,_,k,_⟩ := h
  ⟨_,k.budget⟩

lemma sound (h : Purse T A R c) : Sound A := h.ready.sound

lemma nonneg (h : Purse T A R c) : 0 ≤ c := by
  obtain ⟨_,_,_,_,_,_,k,e,u,g⟩ := h
  simpa using g.nonneg k e.right u.right

lemma right (h : Purse T A (S+R) c) : Purse T A R c := by
  obtain ⟨_,_,_,_,_,_,k,e,u,g⟩ := h
  rw [add_assoc] at e u
  exact ⟨_,_,_,_,_,_,k,e.right,u.right,g⟩

lemma left (h : Purse T A (S+R) c) : Purse T A S c :=
  right (S := R) (by rwa [add_comm])

lemma retire (h : Purse T A (a ::ₘ R) c) : Purse T A R c :=
  right (S := {a}) (by simpa)

lemma head (h : Purse T A (a ::ₘ R) c) : Purse T A {a} c :=
  left (R := R) (by simpa)

lemma available (h : Purse T A {a} c) {t : Ticket} {n} (ha : t.On A n a) :
    t.Available T :=
  let ⟨_,_,_,_,_,_,k,e,u,_⟩ := h
  k.available ha e.left u.left

lemma freeze (J : Invoice A) (h : Purse T A (J.cast + R) c) :
    Purse T A R (c - T.value J.orders) := by
  obtain ⟨_,_,_,_,_,_,k,e,u,g⟩ := h
  rw [add_comm _ R,add_assoc] at e u
  exact ⟨_,_,_,_,_,_,k,e,u,by rw [sub_right_comm]; exact g.freeze J⟩

lemma redeem (h : Purse T A (a ::ₘ R) c) {t : Ticket} {n} (ha : t.On A n a) :
    Purse T A R (c - n * T.credit t) := by
  let x : Entry A := ⟨_,_,_,ha⟩
  simpa [Teller.value, Invoice.orders,x,Entry.order] using
    freeze (R := R) (T := T) (c := c) {x} (by simpa [Invoice.cast,x])

lemma bill (h : Purse T A {a} c) {t : Ticket} {n} (ha : t.On A n a) :
    n * T.credit t ≤ c :=
  sub_nonneg.mp ((redeem (R := 0) h ha).nonneg)

lemma merge {b x y u v} (h : Purse T A (⟨b,x,u⟩ ::ₘ ⟨b,y,v⟩ ::ₘ R) c) :
    Purse T A (⟨b,x ⊔ y,u+v⟩ ::ₘ R) c := by
  obtain ⟨_,_,_,_,_,_,k,e,ok,g⟩ := h
  rw [cons_add,cons_add] at e ok
  exact ⟨_,_,_,_,_,_,k,by rw [cons_add]; exact e.merge,by
    rw [cons_add]
    exact ok.tail.tail.cons ⟨ok.head.1,sup_le ok.head.2 ok.tail.head.2⟩,g⟩

lemma combine {J : Type*} [Finite J] {b : Post} {x : J → Code L} {e : J → ℝ}
    (h : Purse T A (roll (fun i => (⟨b,x i,e i⟩ : Actor L)) + R) c) (z : b.clock = 0) :
    Purse T A (⟨b,⨆ i, x i,∑ᶠ i, e i⟩ ::ₘ R) c := by
  obtain ⟨_,_,_,_,_,_,k,r,ok,g⟩ := h
  rw [add_assoc] at r ok
  refine ⟨_,_,_,_,_,_,k,by rw [cons_add]; exact r.combine,?_,g⟩
  rw [cons_add]
  exact ok.right.cons ⟨z.symm ▸ TailClock.zero,iSup_le fun i => (ok.left _ (on_roll _ i)).2⟩

end Purse

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
