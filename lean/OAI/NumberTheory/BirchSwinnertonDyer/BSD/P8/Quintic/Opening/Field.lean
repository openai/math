module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.FieldData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.CaseField
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.GramIndex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# An integral basis
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open NumberField BSDSpec.Quintic.Theta

private def term (b : Eleven) (i : Five) :=
  x (digit i * b) + x (-digit i * b)

private lemma term_sum (b : Eleven) :
    ∑ i, term b i = (if b = 0 then 11 else 0) - 1 := by
  apply eq_sub_of_add_eq'
  have h := AddChar.sum_mulShift (ψ := x) b (ZMod.isPrimitive_stdAddChar _)
  rw [ZMod.card, sum_eleven, zero_mul, x.map_zero_eq_one] at h
  push_cast at h
  exact h

private lemma term_beta (i j) : beta (j+i) = term (digit j) i := by
  have h := beta_ind (mul_ne_zero (digit_ne i) (digit_ne j))
  rw [ind_mul _ _ (digit_ne i) (digit_ne j), ind_digit, ind_digit, add_comm] at h
  rw [h, term, neg_mul]

private lemma product (i : Five) (a b : Eleven) :
    term a i * term b i = term (a+b) i + term (a-b) i := by
  simp only [term, sub_eq_add_neg, mul_add, x.map_add_eq_mul, neg_mul, mul_neg, neg_neg]
  ring

private lemma gram (j k) :
    ∑ i, beta (j+i) * beta (k+i) = (if j=k then 11 else 0) - 2 := by
  have ne : ∀ j k, digit j + digit k ≠ 0 := by decide
  have eq : ∀ j k, (digit j - digit k = 0) = (j=k) := by
    exact fun j k => propext ((show ∀ j k, digit j - digit k = 0 ↔ j=k by decide) j k)
  simp_rw [term_beta, product]
  rw [Finset.sum_add_distrib, term_sum, term_sum, _root_.ite_eq_right (ne j k)]
  simp only [eq]
  ring

private def root (i : Five) : H := fieldData.rot i fieldData.b

lemma root_eq (i : Five) : root i = B ℚ i :=
  (orbit.push i 0).trans (by rw [zero_add])

lemma term_rot (i j) : H.val.toRingHom (rot i (root j)) = beta (j+i) := by
  rw [root_eq]
  exact congrArg Subtype.val (orbit.push i j)

lemma trace_root (j : Five) : Algebra.trace ℚ H (root j) = -1 := by
  apply (algebraMap ℚ H).injective
  rw [trace_eq_sum_automorphisms, ← rot.sum_comp, map_neg, map_one]
  apply H.val.injective
  simp_rw [map_sum, term_rot, term_beta, term_sum, map_neg, map_one]
  rw [_root_.ite_eq_right (digit_ne _), zero_sub]

lemma trace_gram (i j : Five) :
    Algebra.trace ℚ H (root i * root j) = (if i=j then 11 else 0) - 2 := by
  apply (algebraMap ℚ H).injective
  rw [trace_eq_sum_automorphisms, ← rot.sum_comp]
  apply H.val.injective
  rw [map_sum]
  simp_rw [map_mul, term_rot]
  rw [gram]
  split <;> simp only [map_sub,map_ofNat,map_zero]

lemma discr_root : Algebra.discr ℚ root = 11^4 := by
  let X : Matrix Five Unit ℚ := Matrix.of fun _ _ => -2/11
  let Y : Matrix Unit Five ℚ := Matrix.of fun _ _ => 1
  have e : Algebra.traceMatrix ℚ root = (11 : ℚ) • (1 + X * Y) := by
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,trace_gram,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_unique,
      smul_eq_mul,X,Y, Matrix.of_apply]
    split <;> norm_num
  rw [Algebra.discr_def,e,Matrix.det_smul,Matrix.det_one_add_mul_comm,Matrix.det_unique]
  norm_num [Matrix.mul_apply,X,Y,ZMod.card]

variable [NumberField H]

lemma discr_field : (discr H).natAbs = 11^4 := by
  revert ‹NumberField H›
  rw [← base_eq]
  exact χ.discr_natAbs

lemma basis_root : ∃ b : Module.Basis Five ℤ (𝓞 H), ∀ i, (b i : H) = root i := by
  refine integral_test ((ZMod.card _).trans finrank_H.symm) root (fun i => ?_) ?_
  · rw [root_eq]
    exact (isIntegral_algHom_iff (H.val.restrictScalars ℤ) H.val.injective).mp (integral_beta ℤ i)
  intro m e
  rw [discr_root] at e
  have : (11:ℤ)^4 = m^2 * discr H := by exact_mod_cast e
  replace this := congrArg Int.natAbs this
  rw [Int.natAbs_mul, discr_field] at this
  norm_num at this
  exact Int.isUnit_iff.mpr (by omega)

public lemma field_lattice : FieldLattice fieldData := by
  obtain ⟨b,s⟩ := basis_root
  let f := algebraMap (𝓞 H) H
  have eq (v) : pack fieldData v = f (b.equivFun.symm v) := by
    rw [b.equivFun_symm_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul]
      exact congrArg _ (s i).symm
  refine ⟨?_,?_,?_,trace_gram,?_⟩
  · intro v w h
    rw [eq,eq] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  · intro x
    simp_rw [eq]
    refine (b.equivFun.symm.surjective.exists (p := fun y => f y = x)).symm.trans ?_
    exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  · intro v
    change Algebra.trace ℚ H (∑ i, v i • root i) = _
    simp_rw [map_sum,map_zsmul,trace_root]
    simp
  · rw [pack, show Finset.univ = ({0,1,2,3,4} : Finset Five) by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, show fieldData.rot 0 fieldData.b = fieldData.b from root_eq 0,
      show vector 0 = 3 from rfl, show vector 1 = 4 from rfl, show vector 2 = 0 from rfl,
      show vector 3 = -4 from rfl, show vector 4 = -3 from rfl]
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
      BSDSpec.Quintic.Fourier.α]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
