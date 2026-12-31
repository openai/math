module

public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.TensorStrip
import OAI.NumberTheory.Langlands.SbFactor

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording

variable {C : Ac.{0}} [Abel C] [Tensor C]
variable {J : Type} [Fintype J]

private lemma meet_kernel [TensorRightExact C] {X Y : C} (U : J → Sb X) (V : J → Sb Y) :
    (∑ j, ((U j).proj ≫ₐ bipro.incl (fun k => (U k).quot) j) ⊗ₐ
      ((V j).proj ≫ₐ bipro.incl (fun k => (V k).quot) j)).ker =
    Finset.univ.inf fun j => (U j).tensor ⊤ ⊔ Sb.tensor ⊤ (V j) := by
  let f j := (U j).proj ⊗ₐ (V j).proj
  let i j := bipro.incl (fun k => (U k).quot) j ⊗ₐ bipro.incl (fun k => (V k).quot) j
  let p j := bipro.proj (fun k => (U k).quot) j ⊗ₐ bipro.proj (fun k => (V k).quot) j
  have e (j) : (∑ k, f k ≫ₐ i k) ≫ₐ p j = f j := by
    rw [Mor.sum_seq, Finset.sum_eq_single j]
    · simp [i, p, tMap_seq_tMap]
    · intro k _ h
      simp [i, p, tMap_seq_tMap, bipro.incl_proj_ne _ h]
    · simp

  simp_rw [← tMap_seq_tMap, ← Sb.ker_proj_tensor]
  change (∑ k, f k ≫ₐ i k).ker = Finset.univ.inf fun k => (f k).ker

  refine eq_of_forall_le_iff (fun S => ?_)
  simp only [Finset.le_inf_iff, Mor.le_ker_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h j
    rw [← e, ← Mor.seq_assoc, h, Mor.zero_seq]
  · intro h
    rw [Mor.seq_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [← Mor.seq_assoc, h k, Mor.zero_seq]

variable [Measured C]

omit [Tensor C] in
private lemma cost {X : C} (U : J → Sb X) :
    len C (bipro fun k => (U k).quot) ≤ Fintype.card J * len C X := by
  rw [Length.apply_bipro]
  exact (Finset.sum_le_sum (fun k _ => (len C).epic_le (U k).proj_epic)).trans_eq (by simp)

/-- Approximation by meets of joins of local cylinders implies
eligibility for a Record test, with the same bound on complexity. -/
theorem test_of_cylinders [TensorRightExact C] {I : Type}
    {A : Room I C} {S : A.Cuts} {δ : ℝ}
    (U : J → ∀ i, Sb (A.left i)) (V : J → ∀ j, Sb (A.right j))
    (h : A.Close S (fun i j => Finset.univ.inf fun k =>
      (U k i).tensor ⊤ ⊔ Sb.tensor ⊤ (V k j)) δ) :
    A.Test S δ (Fintype.card J) := by
  let B : Room I C :=
    ⟨fun i => bipro fun k => (U k i).quot, fun j => bipro fun k => (V k j).quot⟩
  let left (k i) : Mor (A.left i) (B.left i) :=
    (U k i).proj ≫ₐ bipro.incl (fun k => (U k i).quot) k
  let right (k j) : Mor (A.right j) (B.right j) :=
    (V k j).proj ≫ₐ bipro.incl (fun k => (V k j).quot) k
  refine ⟨B,_,⟨fun i => cost (U · i),fun j => cost (V · j)⟩,
    ⟨J,_,left,right,le_rfl,rfl⟩,?_⟩
  intro i j
  simp only [Finset.sum_apply]
  have e : (∑ k, left k i ⊗ₐ right k j).ker =
      Finset.univ.inf (fun k => (U k i).tensor ⊤ ⊔ Sb.tensor ⊤ (V k j)) :=
    meet_kernel (U · i) (V · j)
  erw [e]
  exact h i j

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
