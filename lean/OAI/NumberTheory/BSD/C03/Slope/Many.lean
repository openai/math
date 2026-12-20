module
public import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C03.Nary

/-!
# Slopes for finite tensors
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} [A.Tensor] {n : ℕ} {ι : Type*} [Fintype ι]

theorem law_unit : A.unit.law = 1 := by
  simpa [Law.amp] using neutral_iff_law.mp A.neutral_unit

variable [A.Conv]

theorem law_pack (B : Fin n → A.Bundle) : (pack B).law = ∏ i, (B i).law := by
  induction n with
  | zero => simp [(packZero B).law_eq, law_unit]
  | succ n ih => rw [(packSucc B).law_eq, law_tens, ih, Fin.prod_univ_succ]

theorem law_tensor (B : ι → A.Bundle) : (tensor B).law = ∏ i, (B i).law := by
  rw [tensor, law_pack]
  exact Equiv.prod_comp (Cat.enumFin ι) (fun i => (B i).law)

theorem slopesLE_pack {B : Fin n → A.Bundle} {s : Fin n → ℝ}
    (h : ∀ i, (B i).SlopesLE (s i)) :
    (pack B).SlopesLE (∑ i, s i) := by
  induction n with
  | zero =>
    rw [(packZero B).slopesLE_iff, Finset.univ_eq_empty, Finset.sum_empty]
    exact A.neutral_unit.slopesLE
  | succ n ih =>
    rw [(packSucc B).slopesLE_iff, Fin.sum_univ_succ]
    exact (h 0).tens (ih fun i => h i.succ)

theorem slopesLE_tensor {B : ι → A.Bundle} {s : ι → ℝ}
    (h : ∀ i, (B i).SlopesLE (s i)) :
    (tensor B).SlopesLE (∑ i, s i) := by
  rw [tensor, ← Equiv.sum_comp (Cat.enumFin ι) s]
  exact slopesLE_pack fun _ => h _

theorem slopesGE_pack {B : Fin n → A.Bundle} {s : Fin n → ℝ}
    (h : ∀ i, (B i).SlopesGE (s i)) :
    (pack B).SlopesGE (∑ i, s i) := by
  induction n with
  | zero =>
    rw [(packZero B).slopesGE_iff, Finset.univ_eq_empty, Finset.sum_empty]
    exact A.neutral_unit.slopesGE
  | succ n ih =>
    rw [(packSucc B).slopesGE_iff, Fin.sum_univ_succ]
    exact (h 0).tens (ih fun i => h i.succ)

theorem slopesGE_tensor {B : ι → A.Bundle} {s : ι → ℝ}
    (h : ∀ i, (B i).SlopesGE (s i)) :
    (tensor B).SlopesGE (∑ i, s i) := by
  rw [tensor, ← Equiv.sum_comp (Cat.enumFin ι) s]
  exact slopesGE_pack fun _ => h _

theorem semistable_pack {B : Fin n → A.Bundle} {s : Fin n → ℝ}
    (h : ∀ i, (B i).Semistable (s i)) :
    (pack B).Semistable (∑ i, s i) :=
  (pack B).semistable_iff_slopes.mpr
    ⟨slopesLE_pack fun i => (h i).slopesLE, slopesGE_pack fun i => (h i).slopesGE⟩

theorem semistable_tensor {B : ι → A.Bundle} {s : ι → ℝ}
    (h : ∀ i, (B i).Semistable (s i)) :
    (tensor B).Semistable (∑ i, s i) :=
  (tensor B).semistable_iff_slopes.mpr
    ⟨slopesLE_tensor fun i => (h i).slopesLE, slopesGE_tensor fun i => (h i).slopesGE⟩

end OAI.NumberTheory.BSD.AC.Bundle
