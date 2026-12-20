module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Energy
import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.CS

/-!
# Evaluating auxiliary Gram forms

Incidence identifies lanes of the same direction. Lemmas here
describe the individual entries, support and positivity, and
pairing against the Gram matrix.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame
open scoped RealInnerProductSpace

variable {a : ℕ} (b : Frame a)

theorem incidence_μ {l : Lane a} (h : l ∈ b.slots) (j t) :
    b.incidence (μ l j) t = if t = (l.1,j) then 1 else 0 := by
  simp only [incidence, QMat.sum_apply, QMat.single_apply, μ_inj]
  rw [Finset.sum_eq_single_of_mem _ h, Finset.sum_eq_single j]
  · simp
  · intro j' _ h'
    simp [Ne.symm h']
  · simp
  · intro l' _ h'
    simp [Ne.symm h']

theorem rows_incidence : b.incidence.Rows b.aux := by
  intro i t h
  by_contra hi
  apply h
  simp only [incidence, QMat.sum_apply]
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun j _ => ?_
  simp [QMat.single_apply, show i ≠ μ l j from (ne_of_mem_of_not_mem (μ_mem_aux.mpr hl) hi).symm]


theorem unitRow_mul_incidence {l : Lane a} (h : l ∈ b.slots) (j) :
    QMat.unitRow (μ l j) * b.incidence = QMat.unitRow (l.1,j) := by
  refine QMat.ext fun _ _ => ?_
  rw [QMat.unitRow_mul_apply, incidence_μ b h, QMat.unitRow_apply]

theorem gram_nonneg : 0 ≤ b.gram :=
  b.incidence.cov_nonneg

theorem gram_on : b.gram.On b.aux :=
  b.rows_incidence.cov

theorem gram_apply_μ_μ {l l' : Lane a} (h : l ∈ b.slots) (h' : l' ∈ b.slots) (j j') :
    b.gram (μ l j) (μ l' j') =
      if l.1 = l'.1 ∧ j = j' then 1 else 0 := by
  change (b.incidence * b.incidence.adj) _ _ = _
  rw [← QMat.unitRow_mul_apply _ _ (), ← QMat.mul_assoc, unitRow_mul_incidence b h]
  rw [QMat.unitRow_mul_apply, QMat.adj_apply, incidence_μ b h']
  simp [apply_ite (star : _ → _)]


theorem inner_sq_gram {γ : Type} (M : QMat γ ℕ) :
    ⟪M.sq, b.gram⟫ = ‖M * b.incidence‖ ^ 2 :=
  M.inner_sq_cov _

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
