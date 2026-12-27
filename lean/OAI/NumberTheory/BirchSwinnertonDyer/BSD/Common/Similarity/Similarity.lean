module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
Purity and semisimplicity from integral similarity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Module LinearMap

open scoped TensorProduct ComplexConjugate

namespace BSD.Common.Similarity

section Rat

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable {B : LinearMap.BilinForm ℚ V} (symm : LinearMap.IsSymm B) (pos : ∀ x, x ≠ 0 → 0 < B x x)

variable {T : Module.End ℚ V} {q : ℚ} (hq : q ≠ 0)
variable (h : ∀ x y, B (T x) (T y) = q * B x y)

include pos hq h in
lemma semisimple : T.IsSemisimple := by
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    by_contra nx
    exact mul_ne_zero hq (pos x nx).ne' (by rw [← h,hx]; simp)
  rw [Module.End.isSemisimple_iff]
  intro W hW
  let f := W.subtype.dualMap.comp B
  have ortho {x} (hx : x ∈ f.ker) (w : W) : B x w = 0 :=
    congrArg (fun z : Dual ℚ W => z w) (mem_ker.mp hx)
  have disj : Disjoint W f.ker :=
    Submodule.disjoint_def.mpr fun x hx hy =>
      not_not.mp fun nx => (pos x nx).ne' (ortho hy ⟨x,hx⟩)
  refine ⟨f.ker, ?_, disj, codisjoint_iff.mpr ?_⟩
  · rw [Module.End.mem_invtSubmodule] at *
    let g : Module.End ℚ W := T.restrict fun _ hx => hW hx
    have surj : Function.Surjective g :=
      surjective_of_injective fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    intro x hx
    change f (T x) = 0
    refine LinearMap.ext fun y => ?_
    obtain ⟨w,rfl⟩ := surj y
    change B (T x) (T w) = 0
    rw [h,ortho hx,mul_zero]
  · apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    have hd := W.finrank_sup_add_finrank_inf_eq f.ker
    rw [disj.eq_bot, finrank_bot,add_zero] at hd
    rw [hd,← f.finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (f.range.finrank_le.trans_eq Subspace.dual_finrank_eq) _

private def conjTensor : Module.End ℚ (ℂ ⊗[ℚ] V) :=
  TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id

omit [Module.Finite ℚ V] in
private lemma conj_tmul (a : ℂ) (x : V) :
    conjTensor (a ⊗ₜ[ℚ] x) = conj a ⊗ₜ[ℚ] x :=
  TensorProduct.map_tmul _ _ _ _

include symm pos in
private lemma positive (x : ℂ ⊗[ℚ] V) (ne : x ≠ 0) :
    B.baseChange ℂ x (conjTensor x) ≠ 0 := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis symm
  let c := (b.baseChange ℂ).repr x
  have E : ∑ i, c i ⊗ₜ[ℚ] b i = x := by
    simpa [Basis.baseChange_apply, TensorProduct.smul_tmul'] using
      (b.baseChange ℂ).sum_repr x
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! g
    exact ne (by rw [← E]; simp [g])
  suffices E' : B.baseChange ℂ x (conjTensor x) =
      Complex.ofReal (∑ i, B (b i) (b i) * Complex.normSq (c i)) by
    obtain ⟨i,hi⟩ := hn
    have hp (i) : 0 < (B (b i) (b i) : ℝ) := Rat.cast_pos.mpr (pos _ (b.ne_zero _))
    rw [E']
    exact_mod_cast (Finset.sum_pos' (fun i _ =>
      mul_nonneg (hp i).le (Complex.normSq_nonneg (c i))) ⟨i,Finset.mem_univ _,
        mul_pos (hp i) (Complex.normSq_pos.mpr hi)⟩).ne'
  rw [← E,map_sum,LinearMap.sum_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,map_sum,Finset.sum_eq_single i]
  · rw [conj_tmul,LinearMap.BilinForm.baseChange_tmul]
    simp [Algebra.smul_def,Complex.mul_conj]
  · intro j _ hji
    have : B (b i) (b j) = 0 := hb hji.symm
    rw [conj_tmul,LinearMap.BilinForm.baseChange_tmul,this,zero_smul]
  · simp

include symm pos h in
lemma pure (z : ℂ) (hz : aeval z T.charpoly = 0) : z * conj z = q := by
  have eigen : Module.End.HasEigenvalue (T.baseChange ℂ) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,charpoly_baseChange,
      Polynomial.IsRoot, eval_map_algebraMap]
    exact hz
  obtain ⟨x,hx⟩ := eigen.exists_hasEigenvector
  let P := B.baseChange ℂ
  let S := T.baseChange ℂ
  have ext (x y : ℂ ⊗[ℚ] V) : P (S x) (S y) = q * P x y := by
    induction x with
    | add _ _ ih ig => simp [ih,ig,mul_add]
    | tmul a x =>
      induction y with
      | add _ _ ih ig => simp [ih,ig,mul_add]
      | tmul b y =>
        unfold P S
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h]
        simp [Algebra.smul_def,mul_assoc]
  have conjT (x : ℂ ⊗[ℚ] V) : S (conjTensor x) = conjTensor (S x) := by
    induction x with
    | add _ _ ih ig => simp [ih,ig]
    | tmul a x => simp [S,conj_tmul]
  have conj_smul (x : ℂ ⊗[ℚ] V) : conjTensor (z • x) = conj z • conjTensor x := by
    induction x with
    | add _ _ ih ig => simp [smul_add,ih,ig]
    | tmul a x => rw [TensorProduct.smul_tmul',conj_tmul,conj_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,map_mul,smul_eq_mul]
  apply mul_right_cancel₀ (positive symm pos x hx.2)
  rw [← ext,conjT,hx.apply_eq_smul,conj_smul]
  simp [mul_assoc]
  exact mul_left_comm ..

end Rat

variable {M : Type*} [AddCommGroup M]

lemma polarize (Q : M → ℕ)
    (hQ : ∀ x y, Q (x+y) + Q (x-y) = 2 * (Q x + Q y)) :
    ∃ B : LinearMap.BilinForm ℤ M, LinearMap.IsSymm B ∧
      (∀ x, B x x = 4 * Q x) ∧ (∀ x y, B x y = (Q (x+y):ℤ) - Q (x-y)) := by
  have h0 : Q 0 = 0 := by
    have := hQ 0 0
    simp at this; omega
  have hn (x) : Q (-x) = Q x := by
    have := hQ 0 x
    simp [h0] at this; omega
  let b x y := (Q (x+y):ℤ) - Q (x-y)
  have sym (x y) : b x y = b y x := by
    unfold b
    rw [add_comm,← neg_sub y x,hn]
  have neg (x y) : b x (-y) = - b x y := by simp [b,sub_eq_add_neg]
  have dbl (x y z) : b x (y+z) + b x (y-z) = 2 * b x y := by
    have f := hQ (x+y) z
    have g := hQ (x-y) z
    rw [add_assoc,add_sub_assoc] at f
    rw [show x-y+z = x-(y-z) by abel, show x-y-z = x-(y+z) by abel] at g
    unfold b; omega
  have add (x y z) : b x (y+z) = b x y + b x z := by
    have f := dbl x y z
    have g := dbl x z y
    rw [add_comm z y, ← neg_sub y z, neg] at g
    omega
  let f x : M →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (b x) (add x)).toIntLinearMap
  have hf (x y) : f (x+y) = f x + f y := by
    ext z
    change b (x+y) z = b x z + b y z
    rw [sym _ z, add, sym z x,sym z y]
  refine ⟨(AddMonoidHom.mk' f hf).toIntLinearMap, ⟨fun x y => sym x y⟩, ?_, fun _ _ => rfl⟩
  intro x
  change b x x = _
  have := hQ x x
  simp [b,h0] at *
  omega

private lemma exists_tmul (x : ℚ ⊗[ℤ] M) : ∃ (a : ℚ) (y : M), x = a ⊗ₜ[ℤ] y := by
  obtain ⟨⟨y,d⟩,h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1) x
  have nz : ((d:ℤ):ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.prop
  change (d:ℤ) • x = (1:ℚ) ⊗ₜ[ℤ] y at h
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  refine ⟨((d:ℤ):ℚ)⁻¹,y,?_⟩
  rw [← inv_smul_smul₀ nz x,h,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- A separable integral annihilator with pure roots. -/
theorem annihilator (T : Module.End ℤ M) (q : ℕ) (hq : q ≠ 0) (Q : M → ℕ)
    (hQ : ∀ x y, Q (x+y) + Q (x-y) = 2 * (Q x + Q y))
    (pos : ∀ x, x ≠ 0 → 0 < Q x)
    (hT : ∀ x, Q (T x) = q * Q x) :
    ∃ f : ℤ[X], f.Monic ∧ (f.map (algebraMap ℤ ℚ)).Separable ∧ aeval T f = 0 ∧
      ∀ z : ℂ, aeval z f = 0 → z * conj z = q := by
  let S := T.baseChange ℚ
  obtain ⟨B,symm,diag,form⟩ := polarize Q hQ
  let D := B.baseChange ℚ
  have symm' : LinearMap.IsSymm D :=
    LinearMap.BilinForm.IsSymm.baseChange _ symm
  have pos' (x) (hx : x ≠ 0) : 0 < D x x := by
    obtain ⟨a,y,rfl⟩ := exists_tmul x
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hy : y ≠ 0 := by rintro rfl; simp at hx
    rw [LinearMap.BilinForm.baseChange_tmul, diag,zsmul_eq_mul,← sq]
    exact mul_pos (by exact_mod_cast Nat.mul_pos (by decide) (pos y hy)) (sq_pos_of_ne_zero ha)
  have sim (x y) : D (S x) (S y) = q * D x y := by
    obtain ⟨a,x,rfl⟩ := exists_tmul x
    obtain ⟨b,y,rfl⟩ := exists_tmul y
    unfold S D
    rw [baseChange_tmul, baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
      LinearMap.BilinForm.baseChange_tmul,form,form,← map_add,← map_sub,hT,hT,
      zsmul_eq_mul,zsmul_eq_mul]
    push_cast
    ring
  have sem : Module.End.IsSemisimple S :=
    semisimple pos' (by exact_mod_cast hq) sim
  have int : IsIntegral ℚ S := .of_finite _ _
  have dvd : minpoly ℚ S ∣ T.charpoly.map (algebraMap ℤ ℚ) := by
    rw [← charpoly_baseChange]
    exact minpoly.dvd _ _ (aeval_self_charpoly _)
  obtain ⟨f,hf⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ T.charpoly_monic dvd
  rw [(minpoly.monic int).leadingCoeff,map_one,mul_one] at hf
  refine ⟨f,?_,?_,?_,?_⟩
  · have i := IsFractionRing.injective ℤ ℚ
    apply i
    rw [← leadingCoeff_map_of_injective i,hf,(minpoly.monic int).leadingCoeff,map_one]
  · rw [hf]
    exact PerfectField.separable_iff_squarefree.mpr sem.minpoly_squarefree
  · have he : (aeval T f).baseChange ℚ = 0 := by
      change Module.End.baseChangeHom ℤ ℚ M (aeval T f) = 0
      rw [← aeval_algHom_apply, ← aeval_map_algebraMap ℚ, hf]
      exact minpoly.aeval _ S
    refine LinearMap.ext fun x => ?_
    have e : TensorProduct.mk ℤ ℚ M 1 (aeval T f x) = TensorProduct.mk ℤ ℚ M 1 0 := by
      rw [map_zero]
      exact (baseChange_tmul ..).symm.trans (DFunLike.congr_fun he _)
    obtain ⟨d,hd⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ) e
    rw [smul_zero] at hd
    exact (smul_eq_zero.mp (show (d:ℤ) • aeval T f x = 0 from hd)).resolve_left
      (nonZeroDivisors.ne_zero d.prop)
  · intro z hz
    have ez : aeval z S.charpoly = 0 := by
      rw [charpoly_baseChange]
      obtain ⟨u,hu⟩ := dvd
      rw [hu, ← hf, map_mul, aeval_map_algebraMap, hz,zero_mul]
    exact_mod_cast pure symm' pos' sim z ez

end BSD.Common.Similarity

end OAI.NumberTheory.BirchSwinnertonDyer
