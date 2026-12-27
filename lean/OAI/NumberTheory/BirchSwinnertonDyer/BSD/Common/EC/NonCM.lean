module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Def
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
Verification of the transvection criterion for non-CM elliptic curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC


open Filter P6 Patch _root_.Matrix Matrix
open Nat (Primes)

variable (E : EC ℚ)

/-- SL(2,ℤp) is obtained even from the closed commutator subgroup. -/
def Broad (p : Primes) : Prop :=
  ∀ x : Matrix E.cof.ι E.cof.ι ℤ_[p], x.det = 1 →
  ∃ g ∈ (commutator (GalAbs ℚ)).topologicalClosure, E.cof.act p g = x

private lemma of_full {p : Primes} (large : 5 ≤ p.val)
    (h : Function.Surjective (E.ρₙ p)) : E.Broad p := by
  refine Rise.derive E.card_cof large _ (E.cof.continuous_act p) ?_
  intro a ha
  obtain ⟨b,hb⟩ := E.exists_basis_cof p
  obtain ⟨g,hg⟩ := h (a.toLinearEquiv (E.basisShort p b) (ha ▸ isUnit_one))
  refine ⟨g, ?_⟩
  rw [← hb]
  refine (E.basisShort_ρₙ p b g).trans ?_
  rw [hg]
  exact LinearMap.toMatrix_toLin _ _ _

variable {E} {p : Primes}

/-- Full GL also follows using the determinant. -/
theorem Broad.full (h : E.Broad p) (x : Matrix E.cof.ι E.cof.ι ℤ_[p]) (hx : IsUnit x.det) :
    ∃ g, E.cof.act p g = x := by
  obtain ⟨σ,-,e⟩ := cyc_surjective_localInertia p hx.unit
  let g := (ratPlace p).loc σ
  have d : (E.cof.act p g).det = x.det := by
    rw [E.det_cof_act,cyc_loc]
    exact congrArg Units.val e
  obtain ⟨f,-,hf⟩ := h (x * E.cof.act p g⁻¹)
    (by rw [det_mul, ← d, ← det_mul, ← map_mul, mul_inv_cancel, map_one,det_one])
  exact ⟨f*g, by rw [map_mul,hf,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]⟩

theorem Broad.rake (h : E.Broad p) (odd : 3 ≤ p.val) : Rake (E.cof.act p) := by
  let e := (Fintype.equivFinOfCardEq E.card_cof).symm
  have ne : e 0 ≠ e 1 := e.injective.ne zero_ne_one
  refine ⟨odd, h _ (by simp [det_neg,E.card_cof]), _, _, ne, h _ ?_⟩
  exact (Matrix.SpecialLinearGroup.transvection ne (1 : ℤ_[p])).2

open CategoryTheory

theorem broad (E : EC ℚ) (hc :
    ∀ f : End (E.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ))), ∃ m : ℤ, f = m • 1) :
    ∀ᶠ p in cofinite, 3 ≤ (p : Primes).val ∧ E.Broad p := by
  have hp : ∀ᶠ p : Primes in cofinite, 5 ≤ p.val :=
    ((Set.finite_Iio 5).preimage Subtype.val_injective.injOn).subset fun _ h => lt_of_not_ge h
  filter_upwards [hp,E.eventually_surjective_ρₙ E.dim_eq_one hc] with p hi hs
  exact ⟨(by decide : 3 ≤ 5).trans hi, of_full E hi hs⟩

theorem rake (E : EC ℚ) (hc :
    ∀ f : End (E.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ))), ∃ m : ℤ, f = m • 1) :
    ∀ᶠ p in cofinite, Rake (E.cof.act p) := (E.broad hc).mono fun _ h => h.2.rake h.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
