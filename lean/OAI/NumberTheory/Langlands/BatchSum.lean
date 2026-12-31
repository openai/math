module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw

import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.FiniteArrowSums

/-!
# Multilinearity of batches

Interface with powered erasures.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Shape

open CategoryTheory.Langlands

variable {C : Ac} [Tensor C]

theorem map_finsum (s : Shape) {X Y : s.pos → C} {ι : s.pos → Type} [∀ i, Finite (ι i)]
    (f : ∀ i, ι i → Mor (X i) (Y i)) :
    s.map (fun i => ∑ᶠ j, f i j) = ∑ᶠ g : ∀ i, ι i, s.map (fun i => f i (g i)) := by
  induction s with
  | one => rw [finsum_unique, map_one, map_one]
  | leaf =>
    rw [map_leaf, ← finsum_comp_equiv (Equiv.piUnique ι)]
    rfl
  | pair s t ih jh =>
    rw [map_pair, ih, jh]
    rw [finsum_tMap, ← finsum_comp_equiv (Equiv.sumPiEquivProdPi ι).symm]
    let := Fintype.ofFinite (∀ i : s.pos, ι (.inl i))
    let := Fintype.ofFinite (∀ i : t.pos, ι (.inr i))
    simp only [tMap_finsum]
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    rfl

theorem map_zero_of (s : Shape) {X Y : s.pos → C} {f : ∀ i, Mor (X i) (Y i)}
    (i : s.pos) (hi : f i = 0) : s.map f = 0 := by
  induction s with
  | one => cases i
  | leaf => exact hi
  | pair s t ih jh =>
    rw [map_pair]
    cases i with
    | inl i => rw [ih i, zero_tMap]; exact hi
    | inr i => rw [jh i, tMap_zero]; exact hi

end Shape

namespace ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C]

theorem batch_finsum (A B : Ports C) (s : Shape) {ι : s.pos → Type} [∀ i, Finite (ι i)]
    (f : ∀ i, ι i → Mor A.obj B.obj) :
    batch A B s (fun i => ∑ᶠ j, f i j) =
      ∑ᶠ g : ∀ i, ι i, batch A B s (fun i => f i (g i)) := by
  simp only [batch, Shape.map_finsum, Mor.finsum_seq, Mor.seq_finsum]

variable {A B : Ports C} {s : Shape}

theorem batch_zero_of {f : s.pos → Mor A.obj B.obj} (i : s.pos) (hi : f i = 0) :
    batch A B s f = 0 := by
  simp [batch, Shape.map_zero_of _ i hi]

theorem ne_zero_of_powEntries_ne_zero {L : Type} {f : L → Mor A.obj B.obj}
    {j : s.pos → L} (h : powEntries A B s f j ≠ 0) (i : s.pos) : f (j i) ≠ 0 :=
  fun hi => h (batch_zero_of i hi)

theorem powEntries_zero (A B : Ports C) (s : Shape) [Nonempty s.pos] {L : Type} :
    powEntries A B s (0 : L → Mor A.obj B.obj) = 0 := by
  funext j
  exact batch_zero_of (Classical.arbitrary s.pos) rfl

open Tensor (Format)

open Classical in
/-- Apply a family of erasure maps pointwise. -/
def piErase {ι : Type} {L K : ι → Type} (r : ∀ i, L i → Option (K i)) (a : ∀ i, L i) :
    Option (∀ i, K i) :=
  if h : ∀ i, ∃ k, r i (a i) = some k then some (fun i => (h i).choose) else none

section

variable {S ι : Type} {L K : ι → Type}

theorem piErase_eq_some (r : ∀ i, L i → Option (K i)) (a b) :
    piErase r a = some b ↔ ∀ i, r i (a i) = some (b i) := by
  unfold piErase
  split
  next h =>
    constructor
    · rintro h'
      cases h'
      exact fun i => (h i).choose_spec
    · exact fun h' => congrArg some (funext fun i =>
        Option.some.inj ((h i).choose_spec.symm.trans (h' i)))
  next h =>
    refine iff_of_false (by simp) fun h' => h fun i => ⟨_, h' i⟩

theorem piErase_eq_none (r : ∀ i, L i → Option (K i)) (a) :
    piErase r a = none ↔ ∃ i, r i (a i) = none := by
  simp [piErase]
  exact exists_congr fun i => by cases r i (a i) <;> simp

theorem Erasure.pi [Finite ι] {F : ∀ i, Format S (L i)} {G : ∀ i, Format S (K i)}
    {live : ∀ i, L i → Prop} {r : ∀ i, L i → Option (K i)}
    (hr : ∀ i, Erasure (F i) (G i) (live i) (r i))
    {P : (∀ i, L i) → Prop} (hp : ∀ a, P a → ∀ i, live i (a i)) :
    Erasure (.pi F) (.pi G) P (piErase r) where
  drop a ha hn := by
    obtain ⟨i, hi⟩ := (piErase_eq_none ..).mp hn
    obtain ⟨x, h⟩ := (hr i).drop (a i) (hp _ ha i) hi
    exact ⟨x, fun b hb he => (piErase_eq_none ..).mpr ⟨i, h (b i) (hp _ hb i) (he i)⟩⟩
  localize a b ha hb c d hc hd x h i :=
    (hr i).localize _ _ (hp _ ha i) (hp _ hb i) (c i) (d i)
      ((piErase_eq_some ..).mp hc i) ((piErase_eq_some ..).mp hd i) x (h i)

end

variable {S L K : Type}

theorem Erasure.pow {F : Format S L} {G : Format S K} {r : L → Option K}
    {f : L → Mor A.obj B.obj} (h : Erasure F G (fun i => f i ≠ 0) r) (s : Shape) :
    Erasure (.pi fun _ => F) (.pi fun _ => G) (fun j => powEntries A B s f j ≠ 0)
      (piErase fun _ => r) :=
  pi (fun _ => h) fun _ => ne_zero_of_powEntries_ne_zero

theorem powEntries_eraseSum (A B : Ports C) (s : Shape) [Finite L]
    (r : L → Option K) (f : L → Mor A.obj B.obj) :
    powEntries A B s (eraseSum r f) = eraseSum (piErase fun _ => r) (powEntries A B s f) := by
  funext b
  rw [powEntries]
  unfold eraseSum
  rw [batch_finsum]
  refine finsum_congr fun a => ?_
  split
  next h =>
    have h := (piErase_eq_some ..).mp h
    simp [h, powEntries]
  next h =>
    rw [piErase_eq_some] at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact batch_zero_of i (ite_eq_right hi)

end ArithmeticIntersections.Measurements.Directed
end OAI.NumberTheory.Langlands
