module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox

/-!
# Splitting positive diagonal arguments
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {s t : Finset ℕ}

lemma splitDP_add {α : Sort*} {A B : HMat ℕ}
    (x : HMat ℕ → HMat ℕ → α)
    (hd : Disjoint s t) (ha : A.DP s) (hb : B.DP t) :
    splitDP s t x (A+B) = x A B := by
  have h := ha.add_union hb
  unfold splitDP
  congr 1
  · apply (h.piece Finset.subset_union_left).ext ha
    intro i hi
    rw [HMat.diagonal_diagOn, ite_eq_left hi, HMat.diagonal_add,
      hb.on.diagonal_eq_zero (Finset.disjoint_left.mp hd hi), add_zero]
  · apply (h.piece Finset.subset_union_right).ext hb
    intro i hi
    rw [HMat.diagonal_diagOn, ite_eq_left hi, HMat.diagonal_add,
      ha.on.diagonal_eq_zero (Finset.disjoint_right.mp hd hi), zero_add]

namespace Pen

lemma boxDom_dpDom (hd : Disjoint s t) :
    boxDom (dpDom s) (dpDom t) = dpDom (s ∪ t) := by
  ext D
  constructor
  · rintro ⟨A, ha, B, hb, rfl⟩
    exact HMat.DP.add_union ha hb
  · intro h
    obtain ⟨A, B, ha, hb, rfl⟩ := HMat.DP.split h hd
    exact mem_boxDom ha hb

variable {T : Tower} [T.BasicLaws] {C : Sheet} {F G : Pen T C}
  {a : HMat ℕ → HMat ℕ → C.Arr}

theorem HomBox.splitDP (ha : F.HomBox G a (dpDom s) (dpDom t)) (hd : Disjoint s t)
    (hf : F.Act) (hg : G.Act) (hD : dpDom (s ∪ t) ⊆ F.dom ∩ G.dom) :
    F.HomOn G (splitDP s t a) (dpDom (s ∪ t)) := by
  rw [← boxDom_dpDom hd] at hD ⊢
  have hs := (dp_grid s).toWidths
  have ht := (dp_grid t).toWidths
  apply (ha.uncurryBox hs ht hd hf hg hD).congr
  rintro _ ⟨A, hA, B, hB, rfl⟩
  rw [uncurryBox_add hs ht hd _ hA hB, splitDP_add _ hd hA hB]

end Pen
end OAI.NumberTheory.BSD.RADCOM
