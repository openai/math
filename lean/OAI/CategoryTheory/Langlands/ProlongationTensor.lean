module

public import OAI.CategoryTheory.Langlands.Prolongation.ProlongBasic
public import OAI.NumberTheory.Langlands.Ac.Quiver.Tensor
public import OAI.NumberTheory.Langlands.Serre.Tensor
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tensor on prolongation
-/

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal

variable {C : Ac} [Abel C]

instance [SemTensor C] [TensorExact C] (Q : Ac.Quiver) :
    TensorExact (Q.cat C) where
  tLeft_exact X := fun _ _ _ _ _ h => Q.short_iff.mpr fun i =>
    (tLeft_exact (Q.eval i X)) (Q.short_iff.mp h i)
  tRight_exact X := fun _ _ _ _ _ h => Q.short_iff.mpr fun i =>
    (tRight_exact (Q.eval i X)) (Q.short_iff.mp h i)

namespace SeqA

variable [Tensor C]

omit [Abel C] in
theorem tr_tensor (X Y : SeqA C) {i j : ℕ} (h : i ≤ j) :
    tr (X ⊗ₒ Y) h = tr X h ⊗ₐ tr Y h := by
  induction h using Nat.leRec with
  | refl => simp
  | le_succ_of_le h ih => rw [tr_succ _ h, tr_succ _ h, tr_succ _ h, ih, tMap_seq]; rfl

variable [Measured C] [TensorMeasured C]

private theorem rk_tensor {A B D E : C} (f : Mor A B) (g : Mor D E) :
    (len C).rk (f ⊗ₐ g) = (len C).rk f * (len C).rk g := by
  have ep : (f.factor ⊗ₐ g.factor).Epic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact _).map_epic f.factor_epic).seq ((tLeft_exact _).map_epic g.factor_epic)
  have mn : (f.range.incl ⊗ₐ g.range.incl).Monic := by
    rw [← wr_seq_wl]
    exact ((tRight_exact _).map_monic f.range.incl_monic).seq
      ((tLeft_exact _).map_monic g.range.incl_monic)
  calc
    _ = (len C).rk (f.factor ⊗ₐ g.factor ≫ₐ f.range.incl ⊗ₐ g.range.incl) := by
      rw [tMap_seq_tMap, Mor.factor_incl, Mor.factor_incl]
    _ = _ := by
      rw [(len C).rk_epic_seq ep, (len C).rk_monic mn, len_tObj]; rfl


theorem live_tensor (X Y : SeqA C) (i) :
    live (X ⊗ₒ Y) i = live X i * live Y i := by
  let k (X : SeqA C) (j : Set.Ici i) := ENNReal.ofReal ((len C).rk (tr X (show i ≤ j from j.2)))
  have hfin (X) : ∃ j, k X j ≠ ⊤ := ⟨⟨i,le_refl i⟩,ENNReal.ofReal_ne_top⟩
  have ha (X) : Antitone (k X) := by
    intro j j' h
    apply ENNReal.ofReal_le_ofReal
    rw [← tr_tr X (show i ≤ j from j.2) h]
    exact (len C).rk_seq_le_left _ _
  rw [live_eq, live_eq X, live_eq Y, ENNReal.iInf_mul_iInf (hfin X) (hfin Y)]
  · refine iInf_congr fun j => ?_
    rw [tr_tensor, rk_tensor, ENNReal.ofReal_mul ((len C).rk_nonneg _)]
  · exact fun j j' =>
      ⟨max j j', mul_le_mul' (ha X (le_max_left ..)) (ha Y (le_max_right ..))⟩

theorem length_tensor (X Y : SeqA C) :
    length C (X ⊗ₒ Y) = length C X * length C Y := by
  simp only [length_eq, live_tensor]
  apply le_antisymm
  · exact iSup_le fun i => mul_le_mul' (le_iSup _ _) (le_iSup _ _)
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun i => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun j => le_iSup_of_le (max i j)
      (mul_le_mul' (live_monotone X (le_max_left ..)) (live_monotone Y (le_max_right ..)))

end SeqA

namespace Prolongation

universe u
variable [Serre.Available.{u}] (C : Ac.{u}) [Abel C] [Measured C] [Tensor C] [TensorMeasured C]

theorem monoidal : (SeqA.length C).serre.Monoidal :=
  (quotient C).monoidal_of_exact fun X Y (h : SeqA.length C Y = 0) => by
    change SeqA.length C _ = 0
    rw [SeqA.length_tensor, h, mul_zero]

instance : Tensor (Prolongation C) := (quotient C).tensor (monoidal C)

instance : TensorExact (Prolongation C) := (quotient C).tensorExact (monoidal C)

@[expose, instance_reducible]
def QT : TFun (SeqA C) (Prolongation C) := (quotient C).tFun (monoidal C)

@[expose, instance_reducible]
def incT : TFun C (Prolongation C) := (SeqA.shape.constT C).seq (QT C)

@[simp] theorem length_unit : length C (tUnit (Prolongation C)) = 1 := by
  rw [(length C).iso (incT C).unit]
  change length C (inc C _) = 1
  simp

variable {C}

@[simp] theorem length_tensor (X Y : Prolongation C) :
    length C (X ⊗ₒ Y) = length C X * length C Y :=
  SeqA.length_tensor (repr X) (repr Y)

theorem Q_map_tensor {X Y X' Y' : SeqA C} (f : Mor X X') (g : Mor Y Y') :
    (Q C).map (f ⊗ₐ g) = (Q C).map f ⊗ₐ (Q C).map g :=
  ((quotient C).tensor_map (monoidal C) f g).symm

end Prolongation
end OAI.CategoryTheory.Langlands
