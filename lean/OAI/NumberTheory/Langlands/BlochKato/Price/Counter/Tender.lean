module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Deck

/-!
# Supply bridge: in the scalar model, delivery means ordinary integral matrix supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
open Sheet

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

local notation "O" => o k

namespace Cash

lemma coeff_eq (P : Pencil k I) (j) :
    coeff s P j = col (model k s) P j := by
  unfold coeff col
  simp only [model_mark, smul_cell]

lemma rows_eq (p : Finset I) (P : Pencil k I) {r} (x : Fin r → k) (n) :
    Sheet.rows p P x n = Counter.rows (model k (p : Set I)) P (diag p x) n := by
  have h : coeff (p : Set I) P = _ := funext (coeff_eq P)
  have g : kron = (fun v w : (model k (p : Set I)).V => (model k (p : Set I)).t v w) :=
    by funext v w; exact (cross_kron v w).symm
  rw [Sheet.rows, Counter.rows, h, g]

section
variable [Fintype s]

lemma expand (a : (base k s).Maps) (x : Sheet k s) (m) :
    (base k s).op Finset.univ a x m =
      x.sum (fun b v => legs Finset.univ a b m * v) := by
  let f := (base k s).op Finset.univ a
  change f x m = _
  conv_lhs => rw [← cells_sum x, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [matrix Finset.univ a b m, ite_eq_left]
  intro i hi
  exact (hi (Finset.mem_univ _)).elim

lemma entry_formula (a : (base k s).Maps)
    (L : s → ℕ × ℕ →₀ ↥O)
    (eq : ∀ i j l, Mat.run (a i) (cell l) j = L i (j, l))
    (x : Sheet k s) (m) :
    (base k s).op Finset.univ a x m =
      x.sum (fun b v => (∏ i, (L i (m i, b i) : k)) * v) := by
  rw [expand]
  unfold legs
  simp only [eq]
  rfl

variable {α : Type} {u v : α → Sheet k s}

lemma of_sheet (h : Sheet.Gives u v) :
    (model k s).Gives s u v := by
  obtain ⟨L, h⟩ := h
  let a : (base k s).Maps := fun i => Mat.fromEntries (L i)
  refine ⟨Finset.univ, fun i _ => i.property, a, fun j => ?_⟩
  exact Finsupp.ext fun m =>
    (entry_formula a L (fun i => Mat.run_fromEntries (L i)) (u j) m).trans (h j m)

lemma to_sheet (finite : (Set.range u).Finite) (h : (model k s).Gives s u v) :
    Sheet.Gives u v := by
  obtain ⟨p, _, b, h⟩ := h
  let := finite.fintype
  obtain ⟨a, e⟩ := (base k s).op_enlarge (cyclic.support)
    (fun i : Set.range u => i.val) (Finset.subset_univ p) b
  choose L eq using fun i => Mat.exists_entries (a i)
  refine ⟨L, fun j m => ?_⟩
  have hj : (base k s).op Finset.univ a (u j) = v j :=
    (e ⟨_, j, rfl⟩).trans (h j)
  rw [← entry_formula a L eq (u j) m, hj]

end

theorem delivery_iff (p : Finset I) (t : Test k I) (n : ℕ)
    {a b} (x : Fin a → k) (y : Fin b → k) :
    Delivery (model k (p : Set I)) t n (diag p x) (diag p y) ↔
    Sheet.Gives (Sheet.rows p t.Q x n) (Sheet.rows p t.P y n) := by
  rw [rows_eq, rows_eq]
  exact ⟨to_sheet (rows_range (model k (p : Set I)) t.Q (diag p x) n), of_sheet⟩

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
