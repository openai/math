module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Euler

/-!
# Change of variables for moments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Page FP Polynomial

def slant (n j : ℕ) := (((2*X-X^2)^j : Polynomial ℝ)).coeff n

def comb (n j : ℕ) := invN (n+1) slant n j

lemma slant_eq (n j : ℕ) :
    slant n j = if j ≤ n then
      (-1)^j * ((-2)^(j-(n-j)) * (chooseZ j (n-j) : ℝ)) else 0 := by
  have : (2*X-X^2 : Polynomial ℝ) = C (-1) * (X + C (-2)) * X := by
    simp only [map_neg,map_one,map_ofNat]
    ring
  rw [slant,this,mul_pow,coeff_mul_X_pow',mul_pow,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  simp [chooseZ]

lemma slant_hi {n j} (h : n < j) : slant n j = 0 := by rw [slant_eq,_root_.ite_eq_right h.not_ge]

lemma slant_unit (d : ℕ) : IsUnit (matN d slant).det := by
  rw [_root_.Matrix.det_of_isLowerTriangular,isUnit_iff_ne_zero]
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp [slant_eq, chooseZ]
  · exact fun i j h => slant_hi h

variable {α : Type} [Code α] {n j : α → ℕ}

@[fun_prop] lemma slant_FR (hn : F n) (hj : F j) :
    FR (fun x => slant (n x) (j x)) := by
  simp only [slant_eq]
  with_reducible_and_instances fun_prop

@[fun_prop] lemma comb_CR (hn : R n) (hj : R j) :
    CR (fun x => comb (n x) (j x)) := by
  have h : FR (fun x : ℕ × ℕ => comb x.1 x.2) := by
    unfold comb
    exact FE.invN' (a:=fun _ => slant) (by fun_prop) (by fun_prop) .first .second
  exact CR.comp (u:=fun x => (n x,j x)) (CR.ofAR h.af) (hn.pair hj)

lemma apply_comb {P : Page} {a} (h : P.Moments a) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), comb n i * P.h a i) = P.g a n := by
  let u (i : Fin (n+1)) := P.g a i
  let v (i : Fin (n+1)) := P.h a i
  have t : v = (matN (n+1) slant).mulVec u := by
    funext i
    change P.h a i = (∑ j : Fin (n+1), slant i j * P.g a j)
    rw [Fin.sum_univ_eq_sum_range (fun j => slant i j * P.g a j),h.triangle]
    apply Eq.trans (b:=∑ j ∈ Finset.range (i.val+1), slant i j * P.g a j)
    · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    · refine Finset.sum_subset (Finset.range_mono i.isLt) fun j _ hj => ?_
      rw [slant_hi,zero_mul]
      simpa using hj
  rw [← Fin.sum_univ_eq_sum_range]
  change (matN (n+1) (invN (n+1) slant)).mulVec v (Fin.last n) = _
  rw [t,Matrix.mulVec_mulVec,matN_invN,Matrix.nonsing_inv_mul _ (slant_unit _),
    Matrix.one_mulVec]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
