module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow

/-! Window printing respects one-sided cylinders. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)
variable (A B C : R.Bundle)

variable {v} in
lemma print_lft {f : Mor A.gen C.gen} (h : v.Printable A C f) :
    v.printMap a b (A.tensor B) (C.tensor B) (f ▷ₐ B.gen) =
      v.lftMap A B C (v.printMap a b A C f) := by
  obtain ⟨D,p,j,_,m,k⟩ := h.present
  apply (v.lftMap_iso C B D (m a b)).cancel_right.mp
  rw [←lftMap_seq, h.print_square a b D k, lftMap_reduce, lftMap_reduce]
  refine (h.tensor (v.printable_aid B)).print_square
    a b (D.tensor B) ?_
  rw [Bundle.map_tensor,Bundle.map_tensor,Bundle.map_aid,tMap_seq_tMap,k,Mor.aid_seq]

variable {v} in
lemma print_rgt {f : Mor B.gen C.gen} (h : v.Printable B C f) :
    v.printMap a b (A.tensor B) (A.tensor C) (A.gen ◁ₐ f) =
      v.rgtMap A B C (v.printMap a b B C f) := by
  obtain ⟨D,p,j,_,m,k⟩ := h.present
  apply (v.rgtMap_iso A C D (m a b)).cancel_right.mp
  rw [←rgtMap_seq, h.print_square a b D k, rgtMap_reduce, rgtMap_reduce]
  refine ((v.printable_aid A).tensor h).print_square
    a b (A.tensor D) ?_
  rw [Bundle.map_tensor,Bundle.map_tensor,Bundle.map_aid,tMap_seq_tMap,k,Mor.aid_seq]

lemma print_tensor {D : R.Bundle} {f : Mor A.gen C.gen} {g : Mor B.gen D.gen}
    (h : v.Printable A C f) (k : v.Printable B D g) :
    v.printMap a b (A.tensor B) (C.tensor D) (f ⊗ₐ g) =
      v.lftMap A B C (v.printMap a b A C f) ≫ₐ v.rgtMap C B D (v.printMap a b B D g) := by
  rw [← print_lft _ _ _ _ _ h,← print_rgt _ _ _ _ _ k]
  rw [←wr_seq_wl f g]
  exact print_seq _ _ (h.tensor (v.printable_aid _)) ((v.printable_aid _).tensor k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
