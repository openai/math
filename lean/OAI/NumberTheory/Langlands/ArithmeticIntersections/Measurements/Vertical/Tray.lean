module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack.RackLaws

/-!
# One-site menus

`Tray`: convenient for handling prices of packets at a single site. Their
pairing and trivial unit represent the same stamps (up to format equality)
as actual tensor pairing and unit. `Covers`: rowwise comparison by score.
For instance duplication or restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Filter

/-- Values and scores for a tag to be placed at a single site. -/
structure Tray (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  I : Type
  [finite : Finite I]
  score : I → ℝ
  val : I → Waves s p L

attribute [instance] Tray.finite

variable {p : ℕ} [Fact p.Prime] {N L L' : Type} {s : Scale}

namespace Tray

variable (A B : Tray s p L)

abbrev stamp (x : Book N) : Stamp s p N L :=
  .single x A.score (fun l i => A.val i l)

abbrev pair : Tray s p L where
  I := A.I × B.I
  score i := A.score i.1 + B.score i.2
  val i := A.val i.1 * B.val i.2

abbrev one : Tray s p L where
  I := Unit
  score _ := 0
  val _ := 1

abbrev shift (d : ℝ) : Tray s p L :=
  { A with score := fun i => A.score i + d }

abbrev pull (f : L' → L) : Tray s p L' where
  I := A.I
  score := A.score
  val i := A.val i ∘ f

abbrev item (x : Book N) (i : A.I) : Offer s p N L := ⟨x, A.score i, A.val i⟩

/-- Menu with an optional choice (paying nothing if unused). -/
abbrev option (d : ℝ) (v : Waves s p L) : Tray s p L where
  I := Bool
  score b := if b then d else 0
  val b := fun l => if b then v l else 1

/-- Menu of integer powers. -/
abbrev powers (d : ℝ) (v : Waves s p L) (n : ℕ) : Tray s p L where
  I := Fin (n+1)
  score i := i.val * d
  val i := v ^ i.val

def Legal (M : Osc p L) : Prop := ∀ i, Proper M (A.val i)

@[simp] theorem legal_stamp {x : Book N} (M : Osc p L) :
    (A.stamp x).Legal M ↔ A.Legal M :=
  ⟨fun h i l => h.2 l i, fun h => ⟨Rack.legal_nil _, fun l i => h i l⟩⟩

/-- Can select the second menu from the first at no cost. -/
def Covers : Prop :=
  ∀ j, ∃ i, B.score j ≤ A.score i ∧ ∀ l, B.val j l =ᶠ[s.U] A.val i l

/-- Menu has a trivial option. -/
def Pointed : Prop :=
  ∃ i, 0 ≤ A.score i ∧ A.val i = 1

variable {A B} {C : Tray s p L} {M M' : Osc p L} {v : Waves s p L} {d : ℝ}

theorem Legal.stamp (h : A.Legal M) (x : Book N) : (A.stamp x).Legal M :=
  (legal_stamp ..).mpr h

theorem Legal.extend (h : A.Legal M) (hs : M.Sub M') (hm : M.Valid) (hm' : M'.Valid) :
    A.Legal M' := fun i => (h i).extend hs hm hm'

theorem Legal.pull (h : A.Legal M) (f : L' → L) : (A.pull f).Legal (M.pull f) :=
  fun i => (h i).pull f

@[simp] theorem legal_one : (one : Tray s p L).Legal M := fun _ => proper_one

theorem Legal.pair (h : A.Legal M) (h' : B.Legal M) : (A.pair B).Legal M :=
  fun i => (h i.1).mul (h' i.2)

theorem Legal.shift (h : A.Legal M) (r) : (A.shift r).Legal M := h

@[simp] theorem legal_option : (option d v).Legal M ↔ Proper M v := by
  refine ⟨fun h => h true, fun h i => ?_⟩
  cases i
  · exact proper_one
  · exact h

theorem legal_powers (h : Proper M v) {n} : (powers d v n).Legal M :=
  fun i => h.pow i.val

@[simp] theorem Covers.refl : A.Covers A :=
  fun i => ⟨i,le_rfl,fun _ => .rfl⟩

theorem Covers.trans (h : A.Covers B) (h' : B.Covers C) : A.Covers C := by
  intro i
  obtain ⟨j,hs,hv⟩ := h' i
  obtain ⟨k,hs',hv'⟩ := h j
  exact ⟨k,hs.trans hs',fun l => (hv l).trans (hv' l)⟩

theorem covers_of_eq (h : ∀ j, ∃ i, B.score j ≤ A.score i ∧ B.val j = A.val i) :
    A.Covers B := by
  intro j
  obtain ⟨i,hs,hv⟩ := h j
  exact ⟨i,hs,fun _ => by rw [hv]⟩

theorem Covers.pair {A' B'} (h : A.Covers B) (h' : A'.Covers B') :
    (A.pair A').Covers (B.pair B') := by
  rintro ⟨j,j'⟩
  obtain ⟨i,hs,hv⟩ := h j
  obtain ⟨i',hs',hv'⟩ := h' j'
  exact ⟨⟨i,i'⟩, add_le_add hs hs', fun l => (hv l).mul (hv' l)⟩

theorem Covers.shift (h : A.Covers B) {a b : ℝ} (hle : b ≤ a) :
    (A.shift a).Covers (B.shift b) := by
  intro j
  obtain ⟨i,hs,hv⟩ := h j
  exact ⟨i,add_le_add hs hle,hv⟩

theorem Covers.pull (h : A.Covers B) (f : L' → L) : (A.pull f).Covers (B.pull f) := by
  intro j
  obtain ⟨i,hs,hv⟩ := h j
  exact ⟨i,hs,fun l => hv (f l)⟩

@[simp] theorem pointed_one : (one : Tray s p L).Pointed := ⟨(),le_rfl,rfl⟩

@[simp] theorem pointed_option : (option d v).Pointed := ⟨false,le_rfl,rfl⟩

@[simp] theorem pointed_powers {n} : (powers d v n).Pointed :=
  ⟨(0 : Fin (n+1)), by simp⟩

theorem Pointed.pair (h : A.Pointed) (h' : B.Pointed) : (A.pair B).Pointed := by
  obtain ⟨i,hs,hv⟩ := h
  obtain ⟨j,hs',hv'⟩ := h'
  exact ⟨⟨i,j⟩, add_nonneg hs hs', by simp [hv,hv']⟩

theorem Pointed.covers_one (h : A.Pointed) : A.Covers one := by
  obtain ⟨i,hs,hv⟩ := h
  exact covers_of_eq fun _ => ⟨i,hs,hv.symm⟩

theorem Pointed.covers_left (h : B.Pointed) : (A.pair B).Covers A := by
  obtain ⟨j,hs,hv⟩ := h
  exact covers_of_eq fun i =>
    ⟨⟨i,j⟩, le_add_of_nonneg_right hs, by simp [hv]⟩

theorem Pointed.covers_right (h : A.Pointed) : (A.pair B).Covers B := by
  obtain ⟨i,hs,hv⟩ := h
  exact covers_of_eq fun j =>
    ⟨⟨i,j⟩, le_add_of_nonneg_left hs, by simp [hv]⟩

theorem covers_option (h : A.Covers one)
    (h' : ∃ i, d ≤ A.score i ∧ ∀ l, v l =ᶠ[s.U] A.val i l) :
    A.Covers (option d v) := by
  intro i
  cases i
  · exact h ()
  · exact h'

theorem option_mono {d' v'} (hd : d' ≤ d) (hv : ∀ l, v' l =ᶠ[s.U] v l) :
    (option d v).Covers (option d' v') :=
  covers_option pointed_option.covers_one ⟨true,hd,hv⟩

theorem powers_mono {m n} (h : m ≤ n) : (powers d v n).Covers (powers d v m) :=
  fun i => ⟨i.castLE (by omega),le_rfl,fun _ => .rfl⟩

theorem powers_succ_covers (n : ℕ) :
    (powers d v (n+1)).Covers ((option d v).pair (powers d v n)) := by
  apply covers_of_eq
  rintro ⟨b,i⟩
  cases b
  · refine ⟨i.castSucc, ?_, ?_⟩
    · simp
    · exact one_mul _
  · refine ⟨i.succ, ?_, ?_⟩
    · simp [add_mul, add_comm]
    · exact (pow_succ' _ _).symm

theorem covers_powers_succ (n : ℕ) :
    ((option d v).pair (powers d v n)).Covers (powers d v (n+1)) := by
  intro i
  change Fin (n+1+1) at i
  cases i using Fin.cases with
  | zero =>
    obtain ⟨j,hs,hv⟩ : ((option d v).pair (powers d v n)).Pointed :=
      pointed_option.pair pointed_powers
    refine ⟨j, by simpa [powers] using hs, fun _ => ?_⟩
    rw [hv]
    simp
  | succ i =>
    refine ⟨(true,i), ?_, fun _ => ?_⟩
    · simp [add_mul, add_comm]
    · have : (powers d v (n+1)).val i.succ =
          ((option d v).pair (powers d v n)).val (true,i) := pow_succ' _ _
      rw [this]

theorem one_covers_powers_zero : (one : Tray s p L).Covers (powers d v 0) := by
  apply covers_of_eq
  rintro ⟨i,hi⟩
  have hi0 : i = 0 := by omega
  subst i
  exact ⟨(), by simp⟩

/-- Combine finitely many attainable optional menus into an attainable
menu for the full finite list. -/
theorem finite_cover {ok : Tray s p L → Prop}
    (h₀ : ok one) (hm : ∀ {T U}, ok T → ok U → ok (T.pair U))
    (h : ∀ i, ok (option (A.score i) (A.val i))) :
    ∃ T, ok T ∧ T.Covers A := by
  have aux (s : Set A.I) (hs : s.Finite) :
      ∃ T, ok T ∧ T.Pointed ∧
        ∀ i ∈ s, T.Covers (option (A.score i) (A.val i)) := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨_,h₀,pointed_one,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨T,ht,hp,hc⟩ := ih
      refine ⟨_, hm (h i) ht, pointed_option.pair hp, ?_⟩
      rintro j (rfl|hj)
      · exact hp.covers_left
      · exact pointed_option.covers_right.trans (hc _ hj)
  obtain ⟨T,ht,_,hc⟩ := aux _ Set.finite_univ
  exact ⟨T,ht,fun i => hc i trivial true⟩

end Tray

theorem Offer.token_tray (a : Offer s p N L) :
    a.token = (Tray.option a.score a.val).stamp a.site := rfl

theorem Offer.powers_tray (a : Offer s p N L) (n) :
    a.powers n = (Tray.powers a.score a.val n).stamp a.site := rfl

@[simp]
theorem Offer.token_legal (a : Offer s p N L) (M) :
    a.token.Legal M ↔ Proper M a.val := by simp [Offer.token_tray]

theorem Offer.legal_powers {a : Offer s p N L} {M} (h : Proper M a.val) {n} :
    (a.powers n).Legal M :=
  (Tray.legal_powers h).stamp _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

