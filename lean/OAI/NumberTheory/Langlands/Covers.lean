module

public import OAI.NumberTheory.Langlands.AF.Covers
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensor squares with isomorphisms on the sides
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} [SemTensor C] [SemTensor D]

/-- Combine two vertical comparisons. -/
def STFun.pairCmp (F : STFun C D) {X Y : C} {x y : D}
    (i : Mor (F X) x) (j : Mor (F Y) y) :
    Mor (F (X ⊗ₒ Y)) (x ⊗ₒ y) :=
  (F.mul X Y).inv ≫ₐ i ⊗ₐ j

theorem STFun.pairCmp_isIso (F : STFun C D) {X Y : C} {x y : D}
    {i : Mor (F X) x} {j : Mor (F Y) y} (hi : i.IsIso) (hj : j.IsIso) :
    (F.pairCmp i j).IsIso :=
  (F.mul X Y).inv_isIso.seq (hi.iso.tensor hj.iso).hom_isIso

theorem STFun.covers_tensor (F : STFun C D) {X Y Z W : C} {x y z w : D}
    {i : Mor (F X) x} {j : Mor (F Y) y} {k : Mor (F Z) z} {l : Mor (F W) w}
    {f g u v}
    (h : F.Covers i k f u) (h' : F.Covers j l g v) :
    F.Covers (F.pairCmp i j) (F.pairCmp k l) (f ⊗ₐ g) (u ⊗ₐ v) where
  src := F.pairCmp_isIso h.src h'.src
  tgt := F.pairCmp_isIso h.tgt h'.tgt
  eq := by
    unfold pairCmp
    rw [← Mor.seq_assoc, F.mul_inv_nat, Mor.seq_assoc, Mor.seq_assoc, ← tMap_seq,
      h.eq, h'.eq, tMap_seq]

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.AF.Covers

open scoped Ac

variable {C D : Ac} {X Y Z : C} {x y z : D}
variable {F : AF C D} {i : Mor (F X) x} {j : Mor (F Y) y}
  {f : Mor X Y} {u : Mor x y} {k : Mor (F Z) z} {g : Mor Y Z} {v : Mor y z}
variable [Abel D]

theorem of_pre (h : F.Covers i k (f ≫ₐ g) (u ≫ₐ v))
    (h' : F.Covers i j f u) (hu : u.Epic) : F.Covers j k g v := by
  refine ⟨h'.tgt, h.tgt, (h'.map_epic hu).cancel.mp ?_⟩
  rw [← Mor.seq_assoc, ← F.map_seq, h.eq, ← Mor.seq_assoc, ← h'.eq, Mor.seq_assoc]

theorem of_post (h : F.Covers i k (f ≫ₐ g) (u ≫ₐ v))
    (h' : F.Covers j k g v) (hv : v.Monic) : F.Covers i j f u := by
  refine ⟨h.src, h'.src, hv.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← h'.eq, ← Mor.seq_assoc, ← F.map_seq, h.eq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.AF.Covers
