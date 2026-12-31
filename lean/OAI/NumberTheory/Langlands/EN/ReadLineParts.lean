module
public import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.EN.TensPi

/-!
# Finite products of pieces and reading lines

Works for arbitrary label kits, arbitrary product presentations of all
three registers. The positive half-line depends only on the partition,
so computing such a readout componentwise doesn't require specifying
the output and rest presentations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {ι : Type*} {A B C : Lab K} {L R : ι → Lab K}

/-- Product of pieces, given also a presentation of the product of rest registers. -/
noncomputable def Piece.parts [Finite ι] (p : Parts A L) (q : Parts B R)
    (u : ∀ i, Piece (L i) (R i)) (r : Parts C (fun i => (u i).rest)) :
    Piece A B where
  rest := C
  coord := p.congrGate (q.prod r) (fun i => (u i).coord)

lemma Piece.parts_get [Finite ι] (p : Parts A L) (q : Parts B R)
    (u : ∀ i, Piece (L i) (R i)) (r : Parts C (fun i => (u i).rest))
    (i : ι) (x : A) :
    q.get i (Piece.parts p q u r x) = u i (p.get i x) :=
  congrArg Prod.fst (p.get_congrGate (q.prod r) (fun i => (u i).coord) i x)

variable (G : Geo K) [Fintype ι]

lemma readLine_parts (p : Parts A L) (q : Parts B R) (u : ∀ i, Piece (L i) (R i))
    (r : Parts C (fun i => (u i).rest)) (t : ℝ) :
    readLine G (Piece.parts p q u r) t =
      tensPi p (fun i => readLine G (u i) t) := by
  unfold readLine
  change push (p.congrGate (q.prod r) (fun i => (u i).coord)).symm
    (_ ⊗ₑ (0 : State G C)) = _
  apply push_injective (p.congrGate (q.prod r) (fun i => (u i).coord))
  rw [push_push_symm, push_tensPi]
  simp only [push_push_symm, tensPi_prod, tensPi_anchor, tensPi_zero]

lemma readLine_parts_of_eq (v : Piece A B) (p : Parts A L)
    (u : ∀ i, Piece (L i) (R i))
    (h : ∀ x y, v x = v y ↔ ∀ i, u i (p.get i x) = u i (p.get i y))
    {t : ℝ} (ht : 0 ≤ t) :
    readLine G v t = tensPi p (fun i => readLine G (u i) t) := by
  obtain ⟨B', ⟨q⟩⟩ := Parts.exists_parts R
  obtain ⟨C, ⟨r⟩⟩ := Parts.exists_parts (fun i => (u i).rest)
  rw [← readLine_parts G p q u r]
  refine readLine_eq G _ _ (fun x y => (h x y).trans ?_) ht
  rw [← q.equiv.injective.eq_iff, funext_iff]
  simp only [Parts.equiv_apply, Piece.parts_get]

/-- Coordinates visible in a readout. -/
lemma readLine_tensPi (v : Piece A B) (p : Parts A L) (s : Set ι)
    [DecidablePred (· ∈ s)] (h : ∀ x y, v x = v y ↔ ∀ i ∈ s, p.get i x = p.get i y)
    {t : ℝ} (ht : 0 ≤ t) :
    readLine G v t = tensPi p (fun i => anchor G (L i) (if i ∈ s then t else 0)) := by
  have hex (i : ι) : ∃ (C : Lab K) (u : Piece (L i) C),
      (∀ a b, u a = u b ↔ (i ∈ s → a = b)) ∧
      readLine G u t = anchor G _ (if i ∈ s then t else 0) := by
    by_cases hi : i ∈ s
    · simp only [hi, true_implies, ↓reduceIte]
      exact ⟨_, .all _, fun _ _ => .rfl, readLine_all ..⟩
    · simp only [hi, false_implies, iff_true, ↓reduceIte, anchor_zero]
      exact ⟨_, .empty _, fun _ _ => rfl, readLine_empty ..⟩
  choose R u hu he using hex
  rw [readLine_parts_of_eq G v p u _ ht]
  · simp only [he]
  · simp only [h, hu, implies_true]

end OAI.NumberTheory.Langlands.EN
