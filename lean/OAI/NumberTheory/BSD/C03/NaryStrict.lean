module

public import OAI.NumberTheory.BSD.C03.TensorStrict
public import OAI.NumberTheory.BSD.C03.Nary
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.Cat.NVol
import Mathlib.Algebra.BigOperators.Fin

/-!
# Strictness and degrees under finite tensors
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} [A.Tensor] {n : ℕ} {ι : Type*}

namespace Hom

section

variable {X Y : Fin n → A.Bundle} {f : ∀ i, X i ⟶ᵦ Y i}

theorem pack_injective (h : ∀ i, Injective (f i).obj) : Injective (pack f).obj :=
  Obj.Hom.pack_injective_of_flat h (fun i => (X i).flat) (fun i => (Y i).flat)

theorem pack_surjective (h : ∀ i, Surjective (f i).obj) : Surjective (pack f).obj :=
  Obj.Hom.pack_surjective h

theorem IsStrict.pack (h : ∀ i, (f i).IsStrict) : (Hom.pack f).IsStrict := by
  induction n with
  | zero =>
      rw [← (packZero Y).isStrict_comp_left, packZero_nat,
          (packZero X).isStrict_comp]
      exact id_isStrict _
  | succ n ih =>
      rw [← (packSucc Y).isStrict_comp_left, packSucc_nat,
          (packSucc X).isStrict_comp]
      exact (h 0).tens (ih (fun i => h i.succ))

end

variable [Finite ι] {X Y : ι → A.Bundle} {f : ∀ i, X i ⟶ᵦ Y i}

theorem tensor_injective (h : ∀ i, Injective (f i).obj) : Injective (tensor f).obj :=
  Obj.Hom.tensor_injective_of_flat h (fun i => (X i).flat) (fun i => (Y i).flat)

theorem tensor_surjective (h : ∀ i, Surjective (f i).obj) : Surjective (tensor f).obj :=
  Obj.Hom.tensor_surjective h

theorem IsStrict.tensor (h : ∀ i, (f i).IsStrict) : (Hom.tensor f).IsStrict :=
  IsStrict.pack (fun i => h (Cat.enumFin ι i))

end Hom

theorem rank_pack (X : Fin n → A.Bundle) :
    (pack X).rank = ∏ i, (X i).rank :=
  vol_pack (fun i => (X i).fiber)

@[simp] theorem rank_tensor [Fintype ι] (X : ι → A.Bundle) :
    (tensor X).rank = ∏ i, (X i).rank :=
  vol_tensor (fun i => (X i).fiber)

theorem rank_tensor_pos [Finite ι] {X : ι → A.Bundle} (h : ∀ i, 0 < (X i).rank) :
    0 < (tensor X).rank :=
  vol_tensor_pos (X := fun i => (X i).fiber) h

theorem mass_pack_of_rate (X : Fin n → A.Bundle) (r : Fin n → ℝ)
    (h : ∀ i, (X i).mass = r i * (X i).rank) :
    (pack X).mass = (∑ i, r i) * (pack X).rank := by
  induction n with
  | zero =>
      simp [(packZero X).mass_eq]
  | succ n ih =>
      rw [(packSucc X).mass_eq, (packSucc X).rank_eq, mass_tens, rank_tens,
          h 0, ih _ (fun i => r i.succ) (fun i => h i.succ), Fin.sum_univ_succ]
      ring

variable [Fintype ι] (X : ι → A.Bundle)

theorem mass_tensor_of_rate (r : ι → ℝ)
    (h : ∀ i, (X i).mass = r i * (X i).rank) :
    (tensor X).mass = (∑ i, r i) * (tensor X).rank := by
  rw [← (Cat.enumFin ι).sum_comp r]
  exact mass_pack_of_rate _ _ (fun i => h _)

omit [A.Tensor] in
theorem mass_div_rank_mul (B : A.Bundle) :
    B.mass / B.rank * B.rank = B.mass := by
  by_cases h : B.rank = 0
  · rw [h, mul_zero]
    exact (A.degree_zero (B.free.subsingleton (B.vol_obj.trans h))).symm
  · exact div_mul_cancel₀ _ h

theorem mass_tensor_eq :
    (tensor X).mass = (∑ i, (X i).mass / (X i).rank) * (tensor X).rank :=
  mass_tensor_of_rate _ _ (fun i => (X i).mass_div_rank_mul.symm)

theorem mass_tensor [DecidableEq ι] :
    (tensor X).mass =
      ∑ i, (X i).mass * ∏ j ∈ Finset.univ.erase i, (X j).rank := by
  rw [mass_tensor_eq, rank_tensor, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ _ hi, ← mul_assoc, mass_div_rank_mul]

end Bundle
end OAI.NumberTheory.BSD.AC
