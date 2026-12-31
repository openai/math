module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring

/-!
# Scalar action on bills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s)

def coin (a : K) := C.bill (a • C.u)

lemma bill_scale (a : K) (x) : C.bill (a • x) = coin C a * C.bill x := by
  unfold coin
  have e : C.t C.u (a • x) = C.t (a • C.u) x := by
    rw [map_smul, map_smul, LinearMap.smul_apply]
  simpa only [C.bill_t, C.bill_u, one_mul] using congrArg C.bill e

lemma coin_mul (a b) : coin C (a*b) = coin C a * coin C b := by
  rw [coin, mul_smul, bill_scale]
  rfl

lemma coin_one : coin C 1 = 1 := by rw [coin, one_smul, C.bill_u]

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} {C : Pre (o k) k s}

lemma ground (h : Charge C) (c : ∀ a, h.ofBill (coin C a) = ‖a‖)
    (a : k) (x) : h.h (a • x) = ‖a‖ * h.h x := by
  rw [← h.ofBill_bill, bill_scale, map_mul, c, h.ofBill_bill]

lemma coin_room (C : Room k s) (a : k) : C.charge.ofBill (coin C.toPre a) = ‖a‖ := by
  rw [coin, C.charge.ofBill_bill, C.ground, C.charge.unit, mul_one]

section Wallet
variable [Finite s]

structure Wallet (C : Pre (o k) k s) where
  has : C.Doc Unit → Prop
  zero : has 0
  coin (a) : has (Counter.coin C a)
  plus {x y} : has x → has y → has (x+y)
  times {x y} : has x → has y → has (x*y)
  covers (x) : ∃ y, has y ∧ x ≤ y

def Wallet.all (C : Pre (o k) k s) : Wallet C where
  has _ := True
  zero := trivial
  coin _ := trivial
  plus _ _ := trivial
  times _ _ := trivial
  covers _ := ⟨_, trivial, le_rfl⟩

lemma Wallet.one (W : Wallet C) : W.has 1 := by
  rw [← coin_one C]
  exact W.coin _

lemma Wallet.sum (W : Wallet C) {α : Type} {f : α → C.Doc Unit}
    (h : ∀ i, W.has (f i)) (q : Finset α) : W.has (∑ i ∈ q, f i) := by
  classical
  induction q using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact W.zero
  | @insert i q e ih => rw [Finset.sum_insert e]; exact W.plus (h i) ih

lemma Wallet.nat (W : Wallet C) (n : ℕ) : W.has n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact W.zero
  | succ n ih => rw [Nat.cast_succ]; exact W.plus ih W.one

end Wallet

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
