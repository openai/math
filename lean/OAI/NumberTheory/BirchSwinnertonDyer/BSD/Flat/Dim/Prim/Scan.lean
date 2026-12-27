module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim.Arithmetic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Prefix sums

A local test of claimed prefix sums, segmented by a monotone key, along
any linear order. Also circuits for prefix sums and total.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

variable {I Ω : Type} [Fintype I] {b : ℕ}

open Fintype (card)

open Finset

theorem total {x : Ω → I → ℕ} (hx : ∀ ω, ∑ i, x ω i < 2^b) :
    Honors (64*(b+1)*card I) x (fun a ↦ ∑ i, a i) := by
  classical
  suffices ∀ s : Finset I, Honors (64*(b+1)*s.card) x (fun a ↦ ∑ i ∈ s, a i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Honors.const x (0:ℕ)
  | @insert i s hi h =>
    have hi' ω : x ω i < 2^b :=
      lt_of_le_of_lt (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (hx ω)
    have hs ω : ∑ j ∈ s, x ω j < 2^b :=
      lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ _)) (hx ω)
    refine ((((Honors.id x).app i).pair h).trans (addN _ hi' hs)).congr
      (fun _ => (sum_insert hi).symm) |>.mono ?_
    rw [card_insert_of_notMem hi]
    ring_nf; omega

variable [LinearOrder I]

private def prev (i : I) : Option I :=
  if h : (univ.filter (· < i)).Nonempty then some ((univ.filter (· < i)).max' h) else none

private lemma head {i : I} (h : prev i = none) (t : I) : ¬ t < i := by
  intro ht
  rw [prev, _root_.dite_eq_left ⟨t, by simp [ht]⟩] at h
  contradiction

private lemma earlier {i j : I} (h : prev i = some j) :
    j < i ∧ ∀ t, t < i → t ≤ j := by
  unfold prev at h
  split at h <;> cases h
  exact ⟨(mem_filter.mp (max'_mem _ ‹(univ.filter (· < i)).Nonempty›)).2, fun t ht => le_max' _ _ (by simpa)⟩

@[expose] def partials (k v : I → ℕ) (i : I) :=
  ∑ j with j < i ∧ k j = k i, v j

/-- Equation RHS: look one step back and extend sum if key unchanged. -/
noncomputable def rhs (k v z : I → ℕ) (i : I) : ℕ :=
  match prev i with
  | none => 0
  | some j => if k j = k i then v j + z j else 0

private lemma solution {k : I → ℕ} (hk : Monotone k) (v : I → ℕ) (i : I) :
    rhs k v (partials k v) i = partials k v i := by
  unfold rhs partials
  cases h : prev i with
  | none => simp [head h]
  | some j =>
    obtain ⟨ji,q⟩ := earlier h
    dsimp only
    split
    · rename_i eq
      rw [← sum_insert (by simp)]
      congr 1
      ext t
      simp
      constructor
      · rintro (rfl | ⟨ht,he⟩)
        · exact ⟨ji,eq⟩
        · exact ⟨ht.trans ji, he.trans eq⟩
      · rintro ⟨ht,he⟩
        rcases (q t ht).eq_or_lt with g|g
        · exact .inl g
        · exact .inr ⟨g,he.trans eq.symm⟩
    · rename_i ne
      refine (sum_eq_zero (fun t ht => False.elim (ne ?_))).symm
      obtain ⟨_,ti,te⟩ := mem_filter.mp ht
      exact (hk ji.le).antisymm (te ▸ hk (q t ti))

theorem equation {k : I → ℕ} (hk : Monotone k) (v z : I → ℕ) :
    rhs k v z = z ↔ z = partials k v := by
  constructor
  · intro h
    funext i
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      rw [← solution hk, ← congrFun h i]
      unfold rhs
      cases g : prev i with
      | none => rfl
      | some j => simp only [ih j (earlier g).1]
  · rintro rfl
    exact funext (solution hk v)

theorem op_rhs (x : Ω → (I → ℕ) × (I → ℕ) × (I → ℕ))
    (hk : ∀ ω i, (x ω).1 i < 2^b)
    (hv : ∀ ω i, (x ω).2.1 i < 2^b)
    (hz : ∀ ω i, (x ω).2.2 i < 2^b) :
    Honors (64*(b+1)*card I) x (fun a => rhs a.1 a.2.1 a.2.2) := by
  rw [mul_comm _ (card I)]
  apply Honors.pi_const
  intro i
  unfold rhs
  cases prev i with
  | none => exact (Honors.const x 0).mono (by omega)
  | some j =>
    have K := (Honors.id x).fst
    have V := (Honors.id x).snd.fst
    have Z := (Honors.id x).snd.snd
    have T := ((K.app j).pair (K.app i)).trans (eqN _ (fun _ => hk _ _) (fun _ => hk _ _))
    have S := ((V.app j).pair (Z.app j)).trans (addN _ (fun _ => hv _ _) (fun _ => hz _ _))
    refine (((T.pair (S.pair (.const _ 0))).trans
      (muxN (b := b+1) _ ?_ (fun _ => Nat.pow_pos (by decide)))).congr ?_).mono (by omega)
    · intro ω
      dsimp only
      rw [pow_succ]
      have := hv ω j; have := hz ω j; omega
    · intro a
      simp

theorem prefix_sum {x : Ω → I → ℕ} (hx : ∀ ω, ∑ i, x ω i < 2^b) :
    Honors (64*(b+1)*card I) x (fun a j ↦ ∑ i with i < j, a i) := by
  let k : I → ℕ := fun _ => 0
  have hk : Monotone k := monotone_const
  have hv ω i : x ω i < 2^b :=
    lt_of_le_of_lt (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (hx ω)
  have hz ω i : partials k (x ω) i < 2^b :=
    lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ _)) (hx ω)
  have h : Honors (64*(b+1)*card I) x (partials k) :=
    Honors.feedback (.pi (fun _ => readable (fun _ => hv _ _)))
      (.pi (fun _ => readable (fun _ => hz _ _)))
      (fun _ => (equation hk ..).mpr rfl) (fun _ _ => (equation hk ..).mp)
      (Honors.pre _ ((Wired.const k).pair Wired.id)
        (op_rhs _ (fun _ _ => Nat.pow_pos (by decide)) hv hz))
  exact h.congr (fun _ => funext fun _ => by simp [partials,k])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
