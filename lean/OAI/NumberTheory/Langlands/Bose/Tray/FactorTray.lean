module

public import OAI.NumberTheory.Langlands.Bose.Tray
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product

/-! # Splitting trays into independent factors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

namespace Tray


variable {K L : Type} [Field K] [Fintype L]

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  (e : L ≃ (∀ i, J i))

def repl (i : ι) : (J i → K) →+* (L → K) where
  toFun v l := v (e l i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem repl_label (z : Space) :
    ∏ i, (label z id).map (repl (K := K) e i) = label z id := by
  classical
  simp only [label, id_eq, Sheet.map_mk, Sheet.prod_mk]
  refine Sheet.reindex e.symm ?_ ?_ ?_
  · simp [funext_iff, imp_forall_iff]
  · simp
  · intro j; ext l
    simp [repl, ← e.apply_eq_iff_eq, funext_iff]
    split_ifs with h
    · symm
      exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
    · obtain ⟨i, hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem repl_labels (t : Finset Space) :
    ∏ i, (labels t id).map (repl (K := K) e i) = labels t id := by
  simp only [labels, Sheet.map_prod_hom]
  rw [Finset.prod_comm]; simp_rw [repl_label]

theorem repl_sale (σ : Stage Space K) (x : ∀ i, Sheet Space (J i → K)) :
    sale σ (∏ i, (x i).map (repl e i)) = ∑ i, sale σ (x i) := by
  classical
  simp only [sale_eq]
  rw [← σ.sheet.finset_prod]
  congr 1
  rw [show x = fun i => Sheet.mk (x i).shape (x i).val by simp]
  simp only [Sheet.map_mk, Sheet.prod_mk]
  congr 1
  funext j
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  simp [repl]

theorem factor_sale (σ : Stage Space K) (t) (x : ∀ i, Sheet Space (J i → K)) :
    sale σ (labels t id * ∏ i, (x i).map (repl e i)) =
      ∑ i, sale σ (labels t id * x i) := by
  rw [← repl_sale e]
  simp only [Sheet.map_mul_hom, Finset.prod_mul_distrib, repl_labels]

end

variable {ι C : Type} [Fintype ι] [Fintype C] [Fintype K]

theorem split_sale (σ : Stage Space K) (t) (l : ι → Lens Space)
    (e : L ≃ C × (ι → K)) :
    sale σ (layout t σ.b l (fun i z => (e z).2 i)) =
      sale σ (labels t (id : C → C)) +
      ∑ i, sale σ (labels t id * (l i).sheet σ.b (id : K → K)) := by
  let J (i : Option ι) := i.elim C (fun _ => K)
  let inst : ∀ i, Fintype (J i) := Option.rec (inferInstance : Fintype C) (fun _ => (inferInstance : Fintype K))
  let d : L ≃ (∀ i, J i) := e.trans (Equiv.piOptionEquivProd (β := J)).symm
  let x : ∀ i, Sheet Space (J i → K) := Option.rec 1 (fun i => (l i).sheet σ.b (id : K → K))
  have eq (i) : (x (some i)).map (repl d (some i)) =
      (l i).sheet σ.b (fun z => (e z).2 i) :=
    (l i).map_sheet σ.b (show J (some i) → K from id) (repl d (some i))
  have h := factor_sale d σ t x
  rw [Fintype.prod_option, Fintype.sum_option] at h
  simp only [eq, show x none = 1 from rfl, Sheet.map_one_hom, one_mul, mul_one] at h
  exact h

end Tray
end OAI.NumberTheory.Langlands.Bose
