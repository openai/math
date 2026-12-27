module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

/-!
# Real Betti vectors

Split off from `Melody`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped _root_.Matrix ComplexConjugate

namespace Primary
variable (V : Primary)

abbrev mirror := V.obj.conj.castInt ℂ

lemma mirror_sq : V.mirror * V.mirror = 1 := by simp [mirror, ← Matrix.castInt_mul]

abbrev EvenCol (z : V.obj.ι → ℂ) : Prop := V.mirror *ᵥ z = fun i => conj (z i)
abbrev EvenRow (r : V.obj.ι → ℂ) : Prop := r ᵥ* V.mirror = fun i => conj (r i)

lemma real_dot {z r} (hz : V.EvenCol z) (hr : V.EvenRow r) :
    (((r ⬝ᵥ z).re) : ℂ) = r ⬝ᵥ z := by
  apply Complex.conj_eq_iff_re.mp
  have h : conj (r ⬝ᵥ z) = (fun i => conj (r i)) ⬝ᵥ (fun i => conj (z i)) := by
    simp [dotProduct]
  rw [h, ← hz, ← hr, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, mirror_sq,
    Matrix.vecMul_one]

lemma span_even :
    ∃ A B : Matrix V.obj.ι V.obj.ι ℂ, A * B = 1 ∧ ∀ i, V.EvenCol (A.col i) := by
  let a := (1+Complex.I)/2
  let b := (1-Complex.I)/2
  have p : a*a + b*b = 0 := by unfold a b; linear_combination Complex.I_sq / 2
  have q : a*b + b*a = 1 := by unfold a b; linear_combination -Complex.I_sq / 2
  have p' : conj a = b := by simp [a,b, sub_eq_add_neg,map_ofNat]
  have q' : conj b = a := by rw [← p', Complex.conj_conj]
  let A := a • 1 + b • V.mirror
  have h : A * A = V.mirror := by
    calc
      _ = (a*a + b*b) • 1 + (a*b + b*a) • V.mirror := by
        rw [add_smul, add_smul]
        unfold A
        rw [add_mul,mul_add,mul_add]
        repeat rw [Matrix.smul_mul]
        simp only [Matrix.mul_smul,mul_one,one_mul,mirror_sq,smul_smul]
        abel
      _ = _ := by rw [p,q,zero_smul,one_smul,zero_add]
  refine ⟨A,A * V.mirror,by rw [← mul_assoc,h,mirror_sq], fun i => ?_⟩
  funext j
  change (V.mirror * A) j i = conj (A j i)
  unfold A
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,mirror_sq, add_comm]
  simp [Matrix.one_apply,p',q',mirror,apply_ite conj]

end Primary

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
