module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Packing codes of permutations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

def bits (n : ℕ) := n / 64

def nbits (n : ℕ) := 8 * bits n

abbrev Slots (g h : ℕ) := Fin g × Fin h
abbrev Select (g h : ℕ) := Fin g → Fin h

def count (g h : ℕ) := 2 * Fintype.card (Slots g h)

instance countNe (g h : ℕ) [NeZero g] [NeZero h] : NeZero (count g h) :=
  ⟨mul_ne_zero (by decide) Fintype.card_ne_zero⟩

structure Layout (n g h D : ℕ) where
  large : 10^16 ≤ h
  plenty : 64*h ≤ n
  rows : D = 2^(bits n * Fintype.card (Slots g h))
  π : Fin D → Equiv.Perm (Slots g h)
  label : Fin D → Slots g h → Fin (nbits n) → ZMod 2
  read : Slots g h → (Fin (nbits n) → ZMod 2) → Slots g h
  spec (i x) : read x (label i x) = π i x
  far {i j} (e : i ≠ j) :
    Fintype.card (Slots g h) ≤ 4 * (Finset.univ.filter fun x => π i x ≠ π j x).card

open Fintype Finset

section Packing

private theorem factorial_sq (n : ℕ) : n^n ≤ n.factorial ^ 2 := by
  calc
    _ = ∏ _i ∈ range n, n := by simp
    _ ≤ ∏ i ∈ range n, (i+1)*(n-1-i+1) := by
        refine prod_le_prod fun i hi => ?_
        have e := mem_range.mp hi
        have : n-1-i+1+i=n := by omega
        nlinarith
    _ = _ := by
        rw [Nat.factorial_eq_prod_range_add_one, prod_mul_distrib, sq,
          prod_range_reflect (·+1)]

variable {P Q J : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype J]

private def potential (u v : P → Q) : ℕ :=
  Fintype.card Q ^ (univ.filter fun i => u i = v i).card

private theorem potential_sum (v : P → Q) (label : J → P → Q)
    (inj : Function.Injective label) :
    ∑ j, potential (label j) v ≤ (2 * Fintype.card Q) ^ Fintype.card P := by
  calc
    _ = ∑ u ∈ univ.image label, potential u v := (sum_image inj.injOn).symm
    _ ≤ ∑ u, potential u v := sum_le_sum_of_subset (subset_univ _)
    _ = ∏ i, ∑ t, if t = v i then Fintype.card Q else 1 := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← prod_filter, prod_const, potential]
    _ ≤ ∏ _i : P, 2 * Fintype.card Q := by
        refine prod_le_prod fun i _ => ?_
        calc
          _ ≤ ∑ t, (if t = v i then Fintype.card Q else 0) + ∑ _t : Q, 1 := by
              rw [← sum_add_distrib]
              exact sum_le_sum fun t _ => by split <;> omega
          _ = _ := by simp [two_mul]
    _ = _ := by simp

local notation "R" => Fintype.card P

private theorem packing (b : ℕ) (hb : 1 ≤ b) (q : Fintype.card Q = 2^(8*b))
    (size : 2^(4*b*R) ≤ Fintype.card J)
    (label : J → P → Q) (inj : Function.Injective label)
    (d : ℕ) (hd : d ≤ 2^(b*R)) :
    ∃ f : Fin d → J, ∀ i j, i ≠ j →
      R ≤ 4 * (univ.filter fun x => label (f i) x ≠ label (f j) x).card := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ d ih =>
    have db : d ≤ 2^(b*R) := (Nat.le_succ _).trans hd
    obtain ⟨f,hf⟩ := ih db
    have : Nonempty J := card_pos_iff.mp (lt_of_lt_of_le (by positivity) size)
    have k :
        (∑ j, ∑ i, potential (label j) (label (f i))) ≤
        ∑ _j : J, 2 ^ (6*b*R) := by
      calc
        _ ≤ d * (2 * Fintype.card Q)^R := by
            rw [sum_comm]
            apply (sum_le_sum fun i _ => potential_sum (label (f i)) label inj).trans
            simp
        _ ≤ 2^(b*R) * (2 * 2^(8*b))^R := by rw [q]; gcongr
        _ ≤ 2^(4*b*R) * 2^(6*b*R) := by
            rw [← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
            apply Nat.pow_le_pow_right (by decide)
            nlinarith
        _ ≤ _ := by rw [sum_const, card_univ, smul_eq_mul]; gcongr
    obtain ⟨j,-,hj⟩ := exists_le_of_sum_le univ_nonempty k
    have t (i : Fin d) :
        R ≤ 4 * (univ.filter fun x => label j x ≠ label (f i) x).card := by
      have p : potential (label j) (label (f i)) ≤ 2 ^ (6*b*R) :=
        (single_le_sum (fun i _ => Nat.zero_le (potential (label j) (label (f i)))) (mem_univ i)).trans hj
      rw [potential, q, ← pow_mul, pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at p
      have c := card_filter_add_card_filter_not (s := univ) (fun x => label j x = label (f i) x)
      rw [card_univ] at c
      simp only [Ne]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
      linarith [congrArg (b * ·) c]
    refine ⟨Fin.cons j f, ?_⟩
    intro u v
    cases u using Fin.cases <;> cases v using Fin.cases
    · simp
    · intro _; simpa using t _
    · rename_i i; intro _; simpa [eq_comm] using t i
    · simpa using hf _ _

omit [DecidableEq P] in
private theorem permCount (b : ℕ) (q : Fintype.card Q = 2^(8*b))
    (j : R = Fintype.card J * Fintype.card Q) [DecidableEq J] :
    2^(4*b*R) ≤ Fintype.card (J → Equiv.Perm Q) := by
  rw [card_fun, card_perm, j, mul_comm (Fintype.card J), ← mul_assoc, pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, show 4*b*Fintype.card Q*2 = (8*b)*Fintype.card Q by ring,
    pow_mul, ← q]
  exact factorial_sq _

private def decode (e : P ≃ J × Q) (f : J → Equiv.Perm Q) : Equiv.Perm P where
  toFun x := e.symm ((e x).1, f (e x).1 (e x).2)
  invFun x := e.symm ((e x).1, (f (e x).1).symm (e x).2)
  left_inv x := by simp
  right_inv x := by simp

end Packing

abbrev Label (n : ℕ) := Fin (nbits n) → ZMod 2

theorem card_label (n) : Fintype.card (Label n) = 2^(8*bits n) := by
  unfold Label
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, nbits]

private theorem layoutOfBlocks (n g h J : ℕ) (hh : 10^16 ≤ h) (hn : 64*h ≤ n)
    (e : Slots g h ≃ Fin J × Label n) :
    Nonempty (Layout n g h (2^(bits n * Fintype.card (Slots g h)))) := by
  let lab (f : Fin J → Equiv.Perm (Label n)) (x : Slots g h) :=
    f (e x).1 (e x).2
  have inj : Function.Injective lab := by
    intro f g eq
    refine funext fun i => Equiv.ext fun y => ?_
    simpa [lab] using congrFun eq (e.symm (i,y))
  have j := (card_congr e).trans (card_prod _ _)
  obtain ⟨f, hf⟩ := packing (bits n) (by unfold bits; omega) (card_label n)
    (permCount (bits n) (card_label n) j) lab inj _ le_rfl
  refine ⟨⟨hh, hn, rfl, (decode e <| f ·), (lab <| f ·),
    (fun x z => e.symm ((e x).1,z)), fun _ _ => rfl, ?_⟩⟩
  intro a b ne
  simpa [decode,lab] using hf a b ne

theorem exists_layout (n h : ℕ) (hh : 10^16 ≤ h) (hn : 64*h ≤ n) (D₀ : ℕ) :
    ∃ g D : ℕ, 0 < g ∧ max D₀ 2 ≤ D ∧ Nonempty (Layout n g h D) := by
  let t := max D₀ 2
  let g := t * Fintype.card (Label n)
  have gt : t ≤ g := Nat.le_mul_of_pos_right _ card_pos
  have e : Fintype.card (Slots g h) = Fintype.card (Fin (t*h) × Label n) := by
    simp [Slots, g, mul_right_comm]
  refine ⟨g, _, lt_of_lt_of_le (by dsimp [t]; omega) gt, ?_,
    layoutOfBlocks n g h (t*h) hh hn (equivOfCardEq e)⟩
  apply le_trans gt
  apply le_trans _ Nat.lt_two_pow_self.le
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold bits; omega))
  rw [card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.le_mul_of_pos_right _ (by omega)

variable {n g h D : ℕ}

def selected (s : Select g h) : Finset (Slots g h) :=
  univ.filter fun i => s i.1 = i.2

theorem mem_selected (s : Select g h) (x) : x ∈ selected s ↔ s x.1 = x.2 := by
  simp [selected]

theorem sum_selected {M : Type*} [AddCommMonoid M] (s : Select g h)
    (f : Slots g h → M) :
    ∑ x ∈ selected s, f x = ∑ i, f (i, s i) := by
  simp [selected, sum_filter, sum_prod_type]

abbrev Positions (g h : ℕ) := Fin (count g h)

def sides : Slots g h ⊕ Slots g h ≃ Positions g h :=
  equivOfCardEq (by simp [Positions, count, two_mul])

def flipSelected (s : Select g h) (p : Equiv.Perm (Slots g h)) :
    Slots g h ⊕ Slots g h → Slots g h ⊕ Slots g h
  | .inl x => if x ∈ selected s then .inr (p x) else .inl x
  | .inr y => if p.symm y ∈ selected s then .inl (p.symm y) else .inr y

theorem flipSelected_involutive (s : Select g h) (p) :
    Function.Involutive (flipSelected s p) := by
  rintro (x|y)
  · by_cases x ∈ selected s <;> simp [flipSelected, *]
  · by_cases p.symm y ∈ selected s <;> simp [flipSelected, *]

namespace Layout

variable (L : Layout n g h D)

def finalPerm (s : Select g h) (i : Fin D) : Equiv.Perm (Positions g h) :=
  sides.symm.trans
    (((flipSelected_involutive s (L.π i)).toPerm _).trans sides)

theorem finalPerm_sides (s i z) :
    L.finalPerm s i (sides z) = sides (flipSelected s (L.π i) z) := by
  simp [finalPerm, Function.Involutive.toPerm]

theorem offdiag (s) {u v} (ne : u ≠ v) :
    {i | L.finalPerm s i u = v} = ∅ ∨
      ∃ x ∈ selected s, ∃ y, {i | L.finalPerm s i u = v} = {i | L.π i x = y} := by
  obtain ⟨a,rfl⟩ := sides.surjective u
  obtain ⟨b,rfl⟩ := sides.surjective v
  simp only [finalPerm_sides, Equiv.apply_eq_iff_eq]
  have t (x y i) :
      flipSelected s (L.π i) (.inl x) = .inr y ↔
        x ∈ selected s ∧ L.π i x = y := by by_cases x ∈ selected s <;> simp [flipSelected, *]
  rcases a with x|y <;> rcases b with x'|y'
  · left
    have : x ≠ x' := fun e => ne (by rw [e])
    ext i
    by_cases x ∈ selected s <;> simp [flipSelected, *]
  · simp_rw [t]
    by_cases hx : x ∈ selected s
    · exact Or.inr ⟨x,hx,y', by simp [hx]⟩
    · left; simp [hx]
  · have k (i) : flipSelected s (L.π i) (.inr y) = .inl x' ↔
        x' ∈ selected s ∧ L.π i x' = y := by
      rw [← t, ← (flipSelected_involutive s (L.π i)).injective.eq_iff, flipSelected_involutive]
      exact eq_comm
    simp_rw [k]
    by_cases hx : x' ∈ selected s
    · exact Or.inr ⟨x',hx,y, by simp [hx]⟩
    · left; simp [hx]
  · left
    have : y ≠ y' := fun e => ne (by rw [e])
    ext i
    by_cases (L.π i).symm y ∈ selected s <;> simp [flipSelected, *]

end Layout

theorem count_pos (g h : ℕ) [NeZero g] [NeZero h] : 2 ≤ count g h := by
  unfold count
  exact Nat.le_mul_of_pos_right _ card_pos

theorem Layout.bits_ge (L : Layout n g h D) : h ≤ bits n := by
  have := L.plenty
  unfold bits
  omega

theorem bits_le (n : ℕ) : 64 * bits n ≤ n := by unfold bits; omega

theorem Layout.bits_lower (L : Layout n g h D) : n ≤ 128 * bits n := by
  have := L.plenty
  have := L.large
  unfold bits
  omega

end OAI.NumberTheory.BSD.RADCOM.Permutations
