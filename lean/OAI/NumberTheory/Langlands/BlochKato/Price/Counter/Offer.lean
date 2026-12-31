module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sale
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring

/-!
# Offers ↔ generated sales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable (C : Pre O K s)

def listAt (G : C.V → ℝ → Prop) (d : C.Doc Unit) (a : ℝ) :=
  ∃ x, G x a ∧ C.bill x = d

lemma listed {G x a} (h : G x a) : listAt C G (C.bill x) a :=
  ⟨x, h, rfl⟩

variable {p : Finset I} {w : ℝ}

structure Display (p : Finset I) (w : ℝ) (G : C.V → ℝ → Prop) : Prop where
  full : (↑p : Set I) = s
  width : 0 ≤ w
  nn {x a} : G x a → 0 ≤ a

variable [Finite s]

namespace Display

variable {C} {G : C.V → ℝ → Prop} (D : Display C p w G)
include D

lemma tags {n : ℕ} (x : Fin n → C.V) :
    C.bill (∑ i : Fin n, C.tag p i (x i)) = ∑ i, C.bill (x i) :=
  C.bill_sum_tag D.full _ _ Fin.val_injective.injOn _

lemma batch {n : ℕ} {x : Fin n → C.V} {c} (hx : ∀ i, G (x i) (c i)) :
    Lot w (listAt C G) (∑ i, C.bill (x i)) (softs w c) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero, softs_empty]
    exact .zero
  | succ n ih =>
    rw [Fin.sum_univ_succ, softs_fin_cons D.width (fun i => D.nn (hx i))]
    exact .plus (.single (listed C (hx 0))) (ih (fun i => hx i.succ))

lemma flatten {d a} (h : Lot w (listAt C G) d a) :
    ∃ (n : ℕ) (x : Fin n → C.V) (c : Fin n → ℝ), (∀ i, G (x i) (c i)) ∧
      (∑ i, C.bill (x i)) = d ∧ softs w c = a := by
  induction h with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), Fin.sum_univ_zero _, softs_empty ..⟩
  | @single d a h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨1, fun _ => x, fun _ => a, (fun _ => hx), Fin.sum_univ_one _,
      softs_unique _ (fun _ => D.nn hx)⟩
  | plus _ _ ih jh =>
    obtain ⟨m, x, b, hx, rfl, rfl⟩ := ih
    obtain ⟨n, y, c, hy, rfl, rfl⟩ := jh
    let z := Sum.elim x y
    let a := Sum.elim b c
    have hz (i) : G (z i) (a i) := by cases i with
      | inl i => exact hx i
      | inr i => exact hy i
    let e : Fin (m+n) ≃ _ := (finSumFinEquiv (m := m) (n := n)).symm
    refine ⟨m+n, fun i => z (e i), fun i => a (e i), fun i => hz (e i), ?_, ?_⟩
    · rw [e.sum_comp (fun i => C.bill (z i)), Fintype.sum_sum_type]
      rfl
    · rw [softs_equiv, softs_sum D.width (fun i => D.nn (hz i))]
      rfl

lemma offer {x a} : Offers C p w G x a ↔ Sale w (listAt C G) (C.bill x) a := by
  constructor
  · rintro ⟨n, y, c, hy, le, rfl⟩
    have l := le.bill_le
    rw [D.tags] at l
    exact ⟨_, l, D.batch hy⟩
  · rintro ⟨d, le, h⟩
    obtain ⟨n, y, c, hy, rfl, rfl⟩ := D.flatten h
    exact ⟨n, y, c, hy, Pre.bill_le_iff.mp (by rwa [D.tags]), rfl⟩

omit [Finite s] in
lemma stock : Stock w (listAt C G) :=
  ⟨D.width, by rintro _ _ ⟨x, h, _⟩; exact D.nn h⟩

lemma book (times : ∀ {x y a b}, G x a → G y b →
    ∃ z, G z (a*b) ∧ C.Supply s z (C.t x y)) : Book w (listAt C G) := by
  refine ⟨D.stock, fun x _ _ h => Pre.Doc.mul_mono le_rfl h, add_le_add, ?_⟩
  rintro _ _ a b ⟨x, h, rfl⟩ ⟨y, k, rfl⟩
  obtain ⟨z, g, l⟩ := times h k
  rw [← C.bill_t]
  exact Sale.drop l.bill_le (Sale.single (listed C g))

end Display

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
