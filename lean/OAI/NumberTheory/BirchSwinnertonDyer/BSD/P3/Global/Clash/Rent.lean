module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tape


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

namespace Clash

variable {t : Stats C} (D : Clash σ t) {n : ℕ}

/-- Rent for one level of a band experiment with n thresholds. -/
def rent (n : ℕ) (a : ℝ) := n * Real.exp (-a) + a

lemma rent_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ rent n a := by
  unfold rent
  positivity

lemma rent_mono (a : ℝ) {m n} (h : m ≤ n) : rent m a ≤ rent n a := by
  unfold rent
  gcongr

/-- Sum of height costs after insertion. The charge to the passed-on
cut is height cost plus rank times the chosen log shrink factor. -/
lemma cost_test (c : Tray C) {n} (F : Stair n (c.obj D.W.X))
    (T : Subobject (c.obj D.W.X)) {a : ℝ} (ha : 0 ≤ a) :
    (F.test T).total (D.h.cost (c.rows _)) ≤
      F.total (D.h.cost (c.rows _)) + D.h.cost (c.rows _) T + c.n * rent n a := by
  let u := c.rows D.W.X
  refine (F.charge T _ (fun A => D.h.cost u A + t.r.size A * a)
    (fun _ => le_add_of_nonneg_right (mul_nonneg (t.r.size_nonneg _) ha))
    (Real.exp (-a) * c.n) ?_).trans ?_
  · intro i A B
    have w := D.h.cost_pair u B A a
    rw [D.width, inf_comm, sup_comm] at w
    linarith only [w]
  · unfold rent
    dsimp only [u]
    linarith only [mul_le_mul_of_nonneg_right ((t.size_le T).trans_eq (D.width _)) ha]

lemma cost_step {a H : ℝ} (ha : 0 ≤ a) (c : Tray C) (F : Stair n (c.obj D.W.X))
    (h : F.total (D.h.cost (c.rows _)) ≤ c.n * (n * (H + rent n a)))
    {ι : Type} [Fintype ι] (U : Subobject (arr D.W.X ι))
    (hc : D.h.cost (std _ _) U ≤ Fintype.card ι * H) :
    (F.advance c U).total (D.h.cost ((c.next ι).rows _)) ≤
      (c.next ι).n * ((n+1:ℕ) * (H + rent (n+1) a)) := by
  rw [Stair.advance]
  refine (D.cost_test _ _ _ ha).trans ?_
  erw [Stair.total_multi _ _ _ _ (D.h.cost_rep (c.refines_left (.of ι) _)),
    D.h.cost_rep (c.refines_right (.of ι) _), Tray.n_next]
  push_cast
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity))) le_rfl).trans ?_
  unfold Tray.n
  rw [show Fintype.card (Tray.of (C := C) ι).ι = Fintype.card ι from rfl]
  calc
    _ = Fintype.card ι * (Fintype.card c.ι : ℝ) * ((n+1) * (H + rent n a)) := by ring
    _ ≤ _ := by gcongr; exact rent_mono _ (Nat.le_succ _)

lemma cost_tape {a H : ℝ} (ha : 0 ≤ a) {L : D.T.Tape n}
    (U : L.Tests D.W.X) (h : ∀ i, D.h.cost (std _ _) (U i) ≤ D.T.N (L i) * H) :
    (L.run U).total (D.h.cost ((L.tray C).rows _)) ≤
      (L.tray C).n * (n * (H + rent n a)) := by
  induction n with
  | zero => simp [RTests.Tape.run]
  | succ n ih =>
    exact D.cost_step ha _ _ (ih (L := L.tail) (fun i => U i.succ)
      (fun i => h i.succ)) _ (h 0)

/-- Total height cost of positive thresholds. -/
def total (c : Tray C) (n : ℕ) (x : ℕ → Subobject (c.obj D.W.X)) :=
  ∑ i ∈ Finset.range n, D.h.cost (c.rows _) (x (i+1))

lemma total_pair (c : Tray C) (n : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (x y : ℕ → Subobject (c.obj D.W.X)) (h : ∀ i, x (i+1) ≤ x i ⊓ y i) :
    D.total c n (x ⊓ y) + D.total c n (x ⊔ y) ≤
      D.total c n x + D.total c n y + c.n * rent n a := by
  let f := D.h.cost (c.rows D.W.X)
  have step (i) :
      f (x i ⊓ y i) + f (x i ⊔ y i) ≤ f (x i) + f (y i) + Real.exp (-a)*c.n +
          (t.r.size (x i) - t.r.size (x (i+1)))*a := by
    refine (D.h.cost_pair (c.rows _) (x i) (y i) a).trans ?_
    rw [D.width]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((t.fin _).size_mono (h i)) _) ha)
  rw [total,total, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun i _ => step (i+1))).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_mul, Finset.sum_range_sub' (fun i => t.r.size (x (i+1)))]
  have d := sub_le_self (t.r.size (x (0+1))) (t.r.size_nonneg (x (n+1))) |>.trans
    ((t.size_le _).trans_eq (D.width _))
  dsimp only [total,rent,f]
  linarith only [mul_le_mul_of_nonneg_right d ha]

end Clash
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
