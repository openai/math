module

public import OAI.Geometry.Langlands.EF.Compactor.Expansion
public import OAI.Geometry.Langlands.EF.Compactor.Mask
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Peeling

Given a sparse set of sites, use the near-lossless graph to pair them
with distinct slots in a shorter vector. Iterate assigning some sites
a slot offered to them and to nobody else at the current step.
Since assigned slots cannot be hit again, this works inductively.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

variable {n m : ℕ}

abbrev Mask (n : ℕ) := Fin n → Bool
abbrev Edge (n : ℕ) := Fin n × Fin 8

/-- Keep only first marked edge per site. -/
def firstOnly (a : Mask 8) : Mask 8 :=
  fun j => a j && every (fun k => !(a k) || decide (j ≤ k))

@[tv_rule] lemma tc_firstOnly : TC 400 firstOnly := by
  unfold firstOnly
  tvolume
  simp [finsum_eq_sum_of_fintype]

lemma firstOnly_eq (a : Mask 8) (j : Fin 8) :
    firstOnly a j = true ↔ a j = true ∧ ∀ k, a k = true → j ≤ k := by
  simp [firstOnly, imp_iff_not_or]

variable (g : Edge n → Fin m)

/-- Slot active and unique. -/
def win (x : Mask n) : Edge n → Bool :=
  let signal := uniqueAt g (fun e => x e.1)
  fun e => x e.1 && signal (g e)

@[tv_rule] lemma tc_win : TC (64 * n) (win g) := by
  unfold win
  tvolume
  simp [Edge, finsum_eq_sum_of_fintype]
  omega

def chosen (a : Edge n → Bool) (e : Edge n) : Bool :=
  firstOnly (fun j => a (e.1, j)) e.2

@[tv_rule] lemma tc_chosen : TC (3200 * n) (@chosen n) := by
  unfold chosen
  tvolume
  simp [Edge, finsum_eq_sum_of_fintype]
  omega

def rest (x : Mask n) (a : Edge n → Bool) (i : Fin n) : Bool :=
  x i && !(someBit (fun j => a (i,j)))

@[tv_rule] lemma tc_rest :
    TC (38 * n) (fun p : Mask n × (Edge n → Bool) => rest p.1 p.2) := by
  unfold rest
  tvolume
  simp [finsum_eq_sum_of_fintype]
  omega

lemma rest_eq (x : Mask n) (a : Edge n → Bool) (i : Fin n) :
    rest x a i = true ↔ x i = true ∧ ∀ j, a (i,j) ≠ true := by
  simp [rest, ← Bool.not_eq_true]

def peel : ℕ → Mask n → Edge n → Bool
  | 0, _ => fun _ => false
  | r+1, x =>
      let a := win g x
      let b := chosen a
      let c := peel r (rest x a)
      fun e => b e || c e

@[tv_rule] lemma tc_peel (r : ℕ) :
    TC (r * (3400 * n)) (peel g r) := by
  induction r with
  | zero =>
      show TC _ (fun _ => fun _ => false)
      tvolume
      omega
  | succ r ih =>
      show TC _ (fun x =>
        let a := win g x
        let b := chosen a
        let c := peel g r (rest x a)
        fun e => b e || c e)
      tvolume [ih]
      rw [Nat.succ_mul r]
      simp [Edge, finsum_eq_sum_of_fintype]
      omega

lemma win_eq (x : Mask n) (e : Edge n) :
    win g x e = true ↔ x e.1 = true ∧
      #{f ∈ marked x ×ˢ univ | g f = g e} = 1 := by
  have h : ({f | x f.1} : Finset (Edge n)) = marked x ×ˢ univ := by ext; simp
  rw [win, Bool.and_eq_true, uniqueAt_eq, h]

def Expands : Prop :=
  ∀ s : Finset (Fin n), 0 < s.card → D * s.card ≤ 2*n → 6 * s.card < (hood g s).card

/-- Survivors are at most half. -/
lemma half (hg : Expands g) (x : Mask n) (h : D * (marked x).card ≤ 2*n) :
    2 * (marked (rest x (win g x))).card ≤ (marked x).card := by
  let s := marked x
  let t := marked (rest x (win g x))
  have ht : t ⊆ s := by
    intro i hi
    exact (mem_marked ..).mpr ((rest_eq ..).mp ((mem_marked ..).mp hi)).1
  have hex : 6 * s.card ≤ (hood g s).card := by
    rcases Nat.eq_zero_or_pos s.card with h0|hp
    · omega
    exact (hg s hp h).le
  let row (r : Finset (Fin n)) (j : Fin m) := {e ∈ r ×ˢ (univ : Finset (Fin 8)) | g e = j}
  have total (r) (hr : r ⊆ s) :
      ∑ j ∈ hood g s, (row r j).card = r.card * 8 := by
    unfold row
    rw [← card_eq_sum_card_fiberwise]
    · simp
    · intro e he
      exact mem_image_of_mem _ (product_subset_product hr (Subset.refl _) he)
  have inequality (j : Fin m) (hj : j ∈ hood g s) :
      2 + (row t j).card ≤ 2 * (row s j).card := by
    have h₁ : 0 < (row s j).card := by
      obtain ⟨e, he, hej⟩ := mem_image.mp hj
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hej⟩⟩
    have h₂ : (row t j).card ≤ (row s j).card :=
      card_le_card (filter_subset_filter _ (product_subset_product ht (Subset.refl _)))
    by_contra! hh
    have one : (row s j).card = 1 := by omega
    obtain ⟨⟨i,k⟩, he⟩ := card_pos.mp (by omega : 0 < (row t j).card)
    obtain ⟨hi, eq⟩ := mem_filter.mp he
    have hi' := (mem_marked ..).mp (mem_product.mp hi).1
    obtain ⟨hx, hnowin⟩ := (rest_eq ..).mp hi'
    exact hnowin k ((win_eq ..).mpr ⟨hx, by rw [eq]; exact one⟩)
  have hs := sum_le_sum inequality
  rw [sum_add_distrib, ← mul_sum, total t ht, total s (Subset.refl _),
    sum_const, smul_eq_mul] at hs
  change 2 * t.card ≤ s.card
  omega

/-- A sparse partial matching of sites to slots, with prescribed domain. -/
structure Matched (x : Mask n) (b : Edge n → Bool) : Prop where
  active {e} : b e = true → x e.1 = true
  full {i} : x i = true → ∃ j, b (i,j) = true
  clash {e f} : b e = true → b f = true → (e.1 = f.1 ∨ g e = g f) → e = f

lemma win_unique (x : Mask n) (e f : Edge n) (he : win g x e = true)
    (hf : x f.1 = true) (eq : g e = g f) : e = f := by
  obtain ⟨hx, hu⟩ := (win_eq ..).mp he
  exact card_le_one.mp hu.le e (by simp [hx]) f (by simp [hf, eq])

lemma chosen_iff (a : Edge n → Bool) (e : Edge n) :
    chosen a e = true ↔ a e = true ∧ ∀ j, a (e.1,j) = true → e.2 ≤ j :=
  firstOnly_eq _ _

lemma matched_step (x : Mask n) (b : Edge n → Bool) (hb : Matched g (rest x (win g x)) b) :
    Matched g x (fun e => chosen (win g x) e || b e) := by
  let a := win g x
  have active {e} (he : (chosen a e || b e) = true) : x e.1 = true := by
    rcases Bool.or_eq_true_iff.mp he with h|h
    · exact ((win_eq ..).mp ((chosen_iff ..).mp h).1).1
    · exact ((rest_eq ..).mp (hb.active h)).1
  have clash {e f} (he : chosen a e = true) (hf : (chosen a f || b f) = true)
      (eq : e.1 = f.1 ∨ g e = g f) : e = f := by
    obtain ⟨he, hmin⟩ := (chosen_iff ..).mp he
    rcases eq with eq|eq
    · obtain ⟨i,j⟩ := e
      obtain ⟨i',k⟩ := f
      change i = i' at eq
      subst i'
      rcases Bool.or_eq_true_iff.mp hf with h|h
      · obtain ⟨hf', hmin'⟩ := (chosen_iff ..).mp h
        exact Prod.ext rfl (le_antisymm (hmin k hf') (hmin' j he))
      · exact False.elim (((rest_eq ..).mp (hb.active h)).2 j he)
    · exact win_unique g x e f he (active hf) eq
  refine ⟨active, fun {i} hi => ?_, fun {e f} he hf eq => ?_⟩
  · let s := marked (fun j => a (i,j))
    by_cases h : s.Nonempty
    · let j := s.min' h
      have hj := (mem_marked ..).mp (min'_mem s h)
      exact ⟨j, Bool.or_eq_true_iff.mpr (.inl ((chosen_iff ..).mpr
        ⟨hj, fun k hk => min'_le s k ((mem_marked ..).mpr hk)⟩))⟩
    · obtain ⟨j, hj⟩ := hb.full ((rest_eq ..).mpr ⟨hi, fun k hk =>
        h ⟨k, (mem_marked ..).mpr hk⟩⟩)
      exact ⟨j, Bool.or_eq_true_iff.mpr (.inr hj)⟩
  · rcases Bool.or_eq_true_iff.mp he with h|h
    · exact clash h hf eq
    rcases Bool.or_eq_true_iff.mp hf with h'|h'
    · exact (clash h' he (eq.imp Eq.symm Eq.symm)).symm
    exact hb.clash h h' eq

lemma matched_peel (hg : Expands g) (x : Mask n) (h : D * (marked x).card ≤ 2*n)
    (r : ℕ) (hr : (marked x).card < 2^r) :
    Matched g x (peel g r x) := by
  induction r generalizing x with
  | zero =>
      have hx : marked x = ∅ := card_eq_zero.mp (by simpa using hr)
      refine ⟨by simp [peel], fun {i} hi => ?_, by simp [peel]⟩
      have := (mem_marked ..).mpr hi
      simp [hx] at this
  | succ r ih =>
      have := half g hg x h
      exact matched_step g x _ (ih _ (le_trans (Nat.mul_le_mul_left _ (by omega)) h)
        (by rw [pow_succ] at hr; omega))

end OAI.Geometry.Langlands.EF.Compactor
