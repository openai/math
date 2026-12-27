module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen

open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

theorem pderiv_fermat (i : Fin (d+1)) : pderiv i (fermat d R).Q =
    monomial (Finsupp.single i (branchDegree d - 1)) (fermatSign R i * branchDegree d) := by
  rw [fermat_Q, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_pow]
    simp only [pderiv_X_self, mul_one, ← mul_assoc]
    rw [show _ * (branchDegree d : MvPolynomial (Fin (d+1)) R) =
      C (fermatSign R i * branchDegree d) by simp,
      X_pow_eq_monomial, C_mul_monomial, mul_one]
  · intro j _ h
    rw [pderiv_C_mul, pderiv_pow]
    simp [pderiv_X, h]
  · simp

/-!
Test smoothness by a single discriminant minor: the partials times monomials
span in high degree provided this minor is a unit. At the Fermat point the minor
is diagonal with nonvanishing diagonal.
-/


namespace Trial

def N (d : ℕ) := (d+1)*(branchDegree d - 1)

abbrev Ex (d : ℕ) := {u : Fin (d+1) →₀ ℕ // u.degree = N d}

abbrev enum : Fintype (Ex d) := (Finsupp.finite_of_degree_eq _).fintype
attribute [local instance] enum

theorem exists_big (u : Ex d) : ∃ i, branchDegree d - 1 ≤ u.val i := by
  by_contra! h
  have k := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [← Finsupp.degree_eq_sum, u.property] at k
  simp [N] at k

def big (u : Ex d) := (exists_big u).choose

def rem (u : Ex d) := u.val - Finsupp.single (big u) (branchDegree d - 1)

theorem rem_add (u : Ex d) :
    rem u + Finsupp.single (big u) (branchDegree d - 1) = u.val :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (exists_big u).choose_spec)

/-- Column polynomial: a partial times a monomial of the complementary degree. -/
def column (p : Specimen d R) (u : Ex d) :=
  monomial (rem u) 1 * pderiv (big u) p.Q

theorem column_homog (p : Specimen d R) (u : Ex d) : (column p u).IsHomogeneous (N d) := by
  rw [← u.property, ← rem_add u, map_add, Finsupp.degree_single]
  exact (isHomogeneous_monomial _ rfl).mul p.homog.pderiv

theorem column_fermat (u : Ex d) : column (fermat d R) u =
    monomial u.val (fermatSign R (big u) * branchDegree d) := by
  rw [column,pderiv_fermat,_root_.MvPolynomial.monomial_mul_monomial,rem_add,one_mul]

def M (p : Specimen d R) : Matrix (Ex d) (Ex d) R :=
  Matrix.of fun v u => AddMonoidAlgebra.coeff (column p u) v.val

theorem M_fermat : M (fermat d R) =
    Matrix.diagonal (fun u => fermatSign R (big u) * branchDegree d) := by
  ext v u
  rw [M, Matrix.of_apply, column_fermat, coeff_monomial, Matrix.diagonal_apply]
  by_cases h : v = u
  · subst u; simp
  · rw [_root_.ite_eq_right fun e => h (Subtype.ext e.symm), _root_.ite_eq_right h]

theorem column_sum (p : Specimen d R) (u : Ex d) :
    column p u = ∑ v : Ex d, monomial v.val (M p v u) := by
  ext e
  simp only [coeff_sum, coeff_monomial]
  by_cases he : e.degree = N d
  · rw [Finset.sum_eq_single (⟨e,he⟩ : Ex d)]
    · rw [_root_.ite_eq_left rfl]; rfl
    · exact fun v _ h => _root_.ite_eq_right fun h' => h (Subtype.ext h')
    · simp
  · rw [(column_homog p u).coeff_eq_zero he, Finset.sum_eq_zero]
    intro v _
    exact _root_.ite_eq_right (by rintro rfl; exact he v.property)

theorem col_eval_eq {k : Type} [Field k] (p : Specimen d k) (h : IsUnit (M p))
    (x : Fin (d+1) → k) (hx : ∀ i, eval x (pderiv i p.Q) = 0) : x = 0 := by
  let a := fun (v : Ex d) => eval x (monomial v.val 1)
  have ha : a = 0 := by
    apply Matrix.vecMul_injective_of_isUnit h
    dsimp only
    rw [Matrix.zero_vecMul]
    funext u
    calc
      _ = eval x (column p u) := by
        rw [column_sum, map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [eval_monomial, mul_comm]; simp [a,eval_monomial]
      _ = 0 := by rw [column,map_mul,hx,mul_zero]
  funext i
  have e := congrFun ha ⟨Finsupp.single i (N d), Finsupp.degree_single ..⟩
  change eval x (monomial (Finsupp.single i _) _) = 0 at e
  rw [← X_pow_eq_monomial,map_pow,eval_X] at e
  exact of_not_not fun h => pow_ne_zero _ h e

end Trial

open Trial
attribute [local instance] Trial.enum

def minor (p : Specimen d R) : R := (M p).det

theorem map_minor (p : Specimen d R) (f : R →+* S) :
    f p.minor = (p.bc f).minor := by
  rw [minor, RingHom.map_det, minor]
  congr 1
  ext v u
  change f (AddMonoidAlgebra.coeff (column p _) _) = AddMonoidAlgebra.coeff (column _ _) _
  rw [← coeff_map, column, column, bc_Q, pderiv_map, map_mul, map_monomial, map_one]

theorem minor_fermat (d : ℕ) {k : Type} [Field k] [CharZero k] :
    (fermat d k).minor ≠ 0 := by
  rw [minor, M_fermat, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (branchDegree_pos d).ne')
  unfold fermatSign; split <;> simp

theorem good_of_minor (f₀ : ℚ →+* R) (p : Specimen d R) (h : IsUnit p.minor) : p.Good where
  charZero f := ⟨fun m n e => Nat.cast_injective (R := ℚ) ((f.comp f₀).injective (by rw [map_natCast,map_natCast]; exact e))⟩
  grad f := col_eval_eq _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (show IsUnit (p.bc f).minor from p.map_minor f ▸ h.map f))

theorem fermat_good (d : ℕ) (k : Type) [Field k] [CharZero k] : (fermat d k).Good :=
  good_of_minor (Rat.castHom _) _ (minor_fermat d).isUnit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
