module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal

import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Changing root conventions -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial BSD BSD.Common BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem BSD.Common.frobPoly_constant_ne {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (geo) (ρ : Representation k (GalAbs K) V) (v : FPlace K) :
    (frobPoly geo ρ v).coeff 0 ≠ 0 := by
  unfold frobPoly
  split
  · have h : IsUnit (frobOp geo ρ v) :=
      (Group.isUnit (v.frob geo)).map (inertiaRep ρ _)
    intro hz
    apply ((LinearMap.isUnit_iff_isUnit_det _).mp h).ne_zero
    rw [LinearMap.det_eq_sign_charpoly_coeff, hz, mul_zero]
  · simp

theorem BSD.Common.GS.euler_constant_ne (A : GS K) (v : FPlace K) :
    (A.euler v).coeff 0 ≠ 0 :=
  frobPoly_constant_ne _ _ _

namespace BSDSpec.Abelian

variable (E : Euler (FPlace K)) (v : FPlace K)

theorem ofCovariant_degree (h : (E v).coeff 0 ≠ 0) :
    (ofCovariant E v.toPrime).natDegree = (E v).natDegree := by
  have hz : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  have ht : (E v).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr h)
  rw [ofCovariant_apply, natDegree_comp, reverse_natDegree, ht, Nat.sub_zero,
    natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hz), natDegree_X, mul_one]

theorem ofCovariant_roots (h : (E v).coeff 0 ≠ 0) :
    (ofCovariant E v.toPrime).reverse.roots = (E v).roots.map (fun z : ℂ => v.q * z) := by
  have hz : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  rw [← roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hz)]
  congr 1
  ext n
  rw [coeff_reverse, ofCovariant_degree _ _ h, ofCovariant_apply, comp_C_mul_X_coeff,
    coeff_reverse, revAt_invol, coeff_scaleRoots]
  rcases le_or_gt n (E v).natDegree with hn | hn
  · rw [revAt_le hn]
  · rw [coeff_eq_zero_of_natDegree_lt hn, zero_mul, zero_mul]

end BSDSpec.Abelian

theorem BSD.Common.AV.spec_euler_roots (A : AV K) (v : FPlace K) :
    (A.spec.euler v.toPrime).reverse.roots = (A.euler v).roots.map (fun z : ℂ => v.q * z) := by
  rw [A.spec_euler, ofCovariant_roots _ _ (A.euler_constant_ne v)]

open BSDSpec.Sonar

theorem BSD.Common.AV.spec_tones (A : AV K) (v : FPlace K) (j : ℕ) :
    tones A.spec.euler v.toPrime j = (v.q : ℂ) ^ j * A.euler.tr v j := by
  rw [tones, jet, reciprocalRoots, A.spec_euler_roots, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_left, Euler.tr]

end OAI.NumberTheory.BirchSwinnertonDyer
