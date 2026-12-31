module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ListsOut

/-! Index order and word positions. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

variable {n : ℕ} {E : Type} (d : Lists n E)

/-- Which low pair? -/
def pairOf (l : d.Low) : d.LowPair :=
  Sum.elim Sigma.fst Sigma.fst (d.lowPos.symm l)

@[simp] lemma pair_left (i : d.Out) : d.pairOf (d.lowPos (.inl i)) = i.1 := by
  simp [pairOf]

@[simp] lemma pair_right (i : d.Out) : d.pairOf (d.lowPos (.inr i)) = i.1 := by
  simp [pairOf]

private lemma lowOrder_pw :
    d.lowOrder.Pairwise (fun i j => d.lowPos i < d.lowPos j) := by
  rw [← List.pairwise_map (R := (· < ·)), lowOrder_map_lowPos, List.pairwise_ofFn]
  exact fun _ _ h => h

lemma lt_of_pair_lt {l m : d.Low} (h : d.pairOf l < d.pairOf m) : l < m := by
  have e := d.lowOrder_pw
  rw [lowOrder, List.pairwise_flatten, List.pairwise_ofFn] at e
  obtain ⟨i, rfl⟩ := d.lowPos.surjective l
  obtain ⟨j, rfl⟩ := d.lowPos.surjective m
  exact e.2 h i (by cases i <;> simp) j (by cases j <;> simp)


lemma lowPos_lt {i j : d.Out} (h : i.1 = j.1) : d.lowPos (.inl i) < d.lowPos (.inr j) := by
  have e := d.lowOrder_pw
  rw [lowOrder, List.pairwise_flatten] at e
  have e' := e.1 _ (List.mem_ofFn.mpr ⟨j.1, rfl⟩)
  rw [List.pairwise_append] at e'
  exact e'.2.2 _ (by simp [h]) _ (by simp)

lemma out_ext {i j : d.Out} (h : i.1 = j.1) (g : (d.outLetter i).factor = (d.outLetter j).factor) :
    i = j := by
  obtain ⟨p, a⟩ := i
  obtain ⟨q, b⟩ := j
  change p = q at h
  subst q
  have hn := d.nodup (d.outbounds.get p) (List.get_mem _ _)
  rw [← List.ofFn_get (d.outbounds.get p), List.map_ofFn,
    List.Nodup, List.pairwise_ofFn] at hn
  congr 1
  rcases lt_trichotomy a b with h|h|h
  · exact (hn h g).elim
  · exact h
  · exact (hn h g.symm).elim

open LatticeModifications

variable [NeZero n]

/-- Word of steps at the initial placement. -/
abbrev word : List (Step n E) := (d.low ++ d.high).map (Letter.toStep n)

lemma length_word : d.word.length = d.low.length + d.N := by simp [word]

/-- Leg as a position in the word. -/
def place : d.Leg ≃ Fin d.word.length :=
  finSumFinEquiv.trans (finCongr d.length_word.symm)

lemma place_low (i : d.Low) : (d.place (.inl i)).val = i.val := rfl

lemma place_high (i : d.High) : (d.place (.inr i)).val = d.low.length + i.val := rfl


lemma ofFn_place : List.ofFn d.place.symm = d.order := by
  rw [List.ofFn_congr d.length_word, List.ofFn_add]
  change List.ofFn (fun i => d.place.symm (d.place (.inl i))) ++
    List.ofFn (fun i => d.place.symm (d.place (.inr i))) = _
  simp only [Equiv.symm_apply_apply, order]

@[simp] lemma get_place (i : d.Leg) :
    d.word.get (d.place i) = (d.letter i).toStep n := by
  have h : d.order.map (Letter.toStep n ∘ d.letter) = List.ofFn d.word.get := by
    rw [← List.map_map, order_map_letter, List.ofFn_get]
  rw [← ofFn_place, List.map_ofFn, List.ofFn_inj] at h
  rw [← h, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

lemma rank_word (i) : (d.word.get i).rank = 1 := by
  obtain ⟨l, rfl⟩ := d.place.surjective i
  rw [get_place, Letter.toStep_rank]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
