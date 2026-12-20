module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Trade

/-!
# The protocol ledger type

Just notation and API used in this proof. Pouches hold Dusk ledgers
in a given Deck (wrapper type also helps elaboration performance).

We use two relations:

* `Discount d x y` means x tests cheaper than y by cost
  in all contexts on day d. Allows a proxy ledger in short
  protocols, to handle the convexity inequalities which hold
  at actual samples.
* `Deal r x y b` is a ledger order inequality x ≤ y + b
  (cash) in presence of state r through the market horizon.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

/-- A ledger. -/
def Pouch (D : Deck) (p : Nat.Primes) (α : Type) := Ledger D.S p α

instance : AddCommMonoid (Pouch D p α) := by unfold Pouch; infer_instance

instance : PartialOrder (Pouch D p α) := by unfold Pouch; infer_instance

instance : IsOrderedAddMonoid (Pouch D p α) := Fog.instIsOrderedAddMonoid

instance : Purse (Pouch D p α) := Fog.instPurse

/-- Package a ledger. -/
def stash : Ledger D.S p α →+o Pouch D p α :=
  OrderAddMonoidHom.id _

lemma stash_surj : Function.Surjective (@stash D p α) :=
  Function.surjective_id

lemma stash_le {x y : Ledger D.S p α} :
    stash x ≤ stash y ↔ x ≤ y := Iff.rfl

@[simp] lemma stash_cash (b : ℝ) : stash (cash b) = (cash b : Pouch D p α) := rfl

/-- Pull across alphabets. -/
def grab (f : β → α) : Pouch D p α →+o Pouch D p β := pre f

lemma grab_stash (f : β → α) (x : Ledger D.S p α) :
    grab f (stash x) = stash (pre f x) := rfl

@[simp] lemma grab_cash (f : β → α) (b : ℝ) :
    grab f (cash b : Pouch D p α) = cash b := pre_cash ..

/-- Base stamp. -/
def badge (D : Deck) (p : Nat.Primes) (b : Base) (x : α → β) : Pouch D p α :=
  stamp D.S p (D.a.site b) x

lemma stash_stamp (b : Base) (x : α → β) :
    stash (stamp D.S p (D.a.site b) x) = badge D p b x := rfl

section
variable [Finite α]

@[simp] lemma grab_badge [Finite ξ] [Nonempty ξ] (f : ξ → α) (b) (x : α → β) :
    grab f (badge D p b x) = badge D p b (x ∘ f) :=
  pre_stamp ..

section
variable [Nonempty α]

instance (b : Base) (x : α → β) : Token (badge D p b x) :=
  inferInstanceAs (Token (stamp D.S p (D.a.site b) x))

lemma badge_le_add {x : α → β} {y : α → ξ} {z : α → Ω} (b)
    (h : ∀ i j, y i = y j → z i = z j → x i = x j) :
    badge D p b x ≤ badge D p b y + badge D p b z :=
  stamp_le_add _ _ _ h

lemma badge_le_sum {x : α → β} {I : Type} [Fintype I] {Y : I → Type}
    {g : ∀ i, α → Y i} (b)
    (h : ∀ i j, (∀ k, g k i = g k j) → x i = x j) :
    badge D p b x ≤ ∑ i, badge D p b (g i) :=
  stamp_le_sum _ _ _ h

lemma badge_move (b t) (x : α → β) :
    badge D p t x ≤ badge D p b x +
      cash (dist b t * Real.log (Nat.card (Set.range x))) :=
  stamp_move _ (.apt D.a b t) x

end

variable (d : Day D.S p)

/-- Cost test. -/
def tab : Pouch D p α →o EReal := cost d

lemma tab_stash (x : Ledger D.S p α) :
    tab d (stash x) = cost d x := rfl

@[simp] lemma tab_cash (x : Pouch D p α) (b : ℝ) :
    tab d (x + cash b) = tab d x + b :=
  cost_cash ..

lemma tab_joint [Finite ξ] {x : Pouch D p α} {X : ℝ} (hx : tab d x = X) (y : Pouch D p ξ) :
    tab d (grab Prod.fst x + grab Prod.snd y) = ↑X + tab d y := by
  rw [← hx]
  exact cost_prod d x y (.inl (show tab d x ≠ ⊤ by simp [hx]))
    (.inl (show tab d x ≠ ⊥ by simp [hx]))

structure Discount (x y : Pouch D p α) : Prop where
  le (z) : tab d (z+x) ≤ tab d (z+y)

namespace Discount
variable {d} {x y x' y' : Pouch D p α}

lemma cheaper (h : Discount d x y) : tab d x ≤ tab d y := by
  simpa only [zero_add] using h.le 0

lemma refl (x : Pouch D p α) : Discount d x x := ⟨fun _ => le_rfl⟩

lemma add (h : Discount d x y) (k : Discount d x' y') : Discount d (x+x') (y+y') := by
  constructor
  intro z
  rw [← add_assoc, ← add_assoc]
  apply (k.le _).trans
  rw [add_right_comm z x, add_right_comm z y]
  exact h.le _

lemma sum {I : Type} [Fintype I] {f g : I → Pouch D p α}
    (h : ∀ i, Discount d (f i) (g i)) : Discount d (∑ i, f i) (∑ i, g i) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using refl (d := d) (0 : Pouch D p α)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end Discount

end

/-- With state r: x ≤ y + cash b through the horizon. -/
structure Deal (r : Clock → Pouch D p α) (x y : Pouch D p α) (b : ℝ) : Prop where
  deal (ε : ℝ) (he : 0 < ε) : ∀ᶠ j in horizon, r j + x ≤ r j + y + cash (b + ε)

namespace Deal

lemma of_haze {r : Clock → Ledger D.S p α} {x y : Ledger D.S p α} {b : ℝ}
    (h : blur r + haze x ≤ blur r + haze y + cash b) :
    Deal (fun j => stash (r j)) (stash x) (stash y) b := by
  rw [← haze_cash, ← blur_const, ← blur_add, ← blur_const, ← blur_const,
    ← blur_add, ← blur_add] at h
  constructor
  intro ε he
  exact (blur_le.mp h ε he).mono fun j hj => by
    rw [add_assoc, ← map_add] at hj
    simpa only [map_add, stash_cash] using stash_le.mpr hj

variable {r : Clock → Pouch D p α} {x x' y y' : Pouch D p α} {b b' : ℝ}

lemma simple (h : x ≤ y + cash b) : Deal r x y b := by
  refine ⟨fun ε he => .of_forall fun j => ?_⟩
  rw [add_assoc]
  exact add_le_add_right
    (h.trans (add_le_add_right (cash_le_cash (le_add_of_nonneg_right he.le)) _)) _

lemma same : Deal r x x 0 := simple (by simp)

lemma add (h : Deal r x y b) (k : Deal r x' y' b') : Deal r (x+x') (y+y') (b+b') := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [h.deal _ (half_pos he), k.deal _ (half_pos he)] with j hj kj
  rw [← add_assoc]
  apply (add_le_add_left hj x').trans
  rw [add_right_comm _ _ x', add_right_comm _ _ x']
  apply (add_le_add_left (add_le_add_left kj y) _).trans
  rw [show b+b'+ε = (b+ε/2)+(b'+ε/2) by ring, map_add _ (b+ε/2) _]
  exact le_of_eq (by ac_rfl)

lemma sum {I : Type} [Fintype I] {f g : I → Pouch D p α} {z : I → ℝ}
    (h : ∀ i, Deal r (f i) (g i) (z i)) :
    Deal r (∑ i, f i) (∑ i, g i) (∑ i, z i) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact same
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Deal

namespace Play

/-- One ledger of the play. -/
def glance (b : Bool) (v : Tape.Local F A) : Play c ξ →+ Pouch c.deck v.val.1 ξ :=
  stash.toAddMonoidHom.comp (get b v)

lemma tab_glance (b v d) (x : Play c ξ) [Finite ξ] :
    tab d (glance b v x) = cost d (get b v x) := rfl

@[simp] lemma glance_pull (b v) (f : α → ξ) (x : Play c ξ) :
    glance b v (pull f x) = grab f (glance b v x) := rfl

lemma glance_eq (b v) (x : Play c ξ) :
    glance b v x = stash (get b v x) := rfl

end Play
end OAI.NumberTheory.BSD.RADCOM.CT
