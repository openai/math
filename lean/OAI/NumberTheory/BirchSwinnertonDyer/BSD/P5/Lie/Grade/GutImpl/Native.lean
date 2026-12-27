module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module Common P4
open scoped _root_.Matrix


namespace GutImpl
open OneMotive

section
variable (G : GS ℚ) [G.IsSemiAV] (n : ℕ) [NeZero n]

private lemma tors (x) : n • G.emptyMotive.endpoint n x = 0 := by
  rw [smul_endpoint _ (NeZero.ne n), show G.emptyMotive.proj x = 0 from Subsingleton.elim ..,
    map_zero, map_zero]

private lemma divide (x) (h : G.emptyMotive.endpoint n x = 0) : ∃ v, x = n • v := by
  obtain ⟨v, e⟩ := (endpoint_eq_zero_iff (NeZero.ne n) (Subsingleton.elim ..)).mp h
  exact ⟨_, e⟩

private lemma lift (z : G.pts (AlgebraicClosure ℚ)) (hz : n • z = 0) :
    ∃ x, G.emptyMotive.endpoint n x = z := by
  obtain ⟨x,-,e⟩ := G.emptyMotive.exists_endpoint (NeZero.ne n) 0 z
    (by rw [hz,map_zero,map_zero])
  exact ⟨_,e⟩

end

variable (A : AV ℚ)

private def reduction (n : ℕ) (x y) :=
  A.poincare.weil _ n (A.emptyMotive.endpoint n x) (A.dual.emptyMotive.endpoint n y)

private theorem root_iff (n : ℕ) [NeZero n] (x y) (z : ℤ) :
    bettiRootUnit n ^ z = reduction A n x y ↔
    Complex.exp (2 * Real.pi * Complex.I / n) ^ z =
      (A.poincare.weil _ n (A.bettiEnd n (A.toBetti x)) (A.dual.bettiEnd n (A.dual.toBetti y))).val := by
  have e := A.poincare.weil_map qbarComplex.toRingHom qbarComplex.comp_algebraMap
    (tors _ n x) (tors _ n y)
  change A.poincare.weil _ n (A.mapPts qbarComplex _) (A.dual.mapPts qbarComplex _) = _ at e
  rw [map_endpoint,map_endpoint] at e
  change A.poincare.weil _ n (A.bettiEnd n (A.toBetti x)) (A.dual.bettiEnd n (A.dual.toBetti y)) = _ at e
  rw [e, Units.ext_iff, ← qbarComplex.injective.eq_iff, Units.val_zpow_eq_zpow_val,
    bettiRootUnit_val, map_zpow₀, ← bettiRoot_complex]
  rfl

private def pairing : Pairing A.emptyMotive A.dual.emptyMotive where
  val := reduction A
  add_left n _ x x' y := by
    rw [reduction, endpoint_add]
    exact A.poincare.weil_add_left (tors ..) (tors ..) (tors ..)
  add_right n _ x y y' := by
    rw [reduction, endpoint_add]
    exact A.poincare.weil_add_right (tors ..) (tors ..) (tors ..)
  integral x y := by
    refine ⟨A.poincare.betti (A.toBetti x) (A.dual.toBetti y), ?_⟩
    intro n _
    exact (root_iff ..).mpr (A.poincare.exp_betti ..)
  transform {σ n} _ {x y x' y'} hx hy := by
    rw [reduction, hx.endpoint, hy.endpoint]
    exact congrArg Units.val (A.poincare.weil_map σ.toAlgHom.toRingHom
      σ.toAlgHom.comp_algebraMap (tors ..) (tors ..))

private theorem right : (pairing A).Nondeg := by
  intro n _ y h
  apply divide
  apply A.weil_nondeg_right (NeZero.ne _) (tors ..)
  intro z hz
  obtain ⟨x,rfl⟩ := lift _ n z hz
  exact h x

private theorem left : (pairing A).transpose.Nondeg := by
  intro n _ x h
  apply divide
  apply A.weil_nondeg_left (NeZero.ne _) (tors ..)
  intro z hz
  obtain ⟨y,rfl⟩ := lift _ n z hz
  exact h y

/-- Matrix (rows: A, columns: dual). -/
@[no_expose] noncomputable def chain : MIso A.cof.ι A.dual.cof.ι ℤ := by
  exact Coeff.toMIso (B := A.cof.cartier) ((pairing A).iso (right A) (left A))

theorem chain_simil (p : Nat.Primes) (g) :
    (A.cof.act p g)ᵀ * (chain A).val.castInt ℤ_[p] * A.dual.cof.act p g =
      (cyc ℚ p g).val • (chain A).val.castInt ℤ_[p] := by
  rw [Matrix.mul_assoc]
  exact (pairing A).act ..

theorem chain_mod (x y) (n : ℕ) [NeZero n] :
    bettiRootUnit n ^ (x ⬝ᵥ (chain A).val *ᵥ y) =
      A.poincare.weil (algebraMap ℚ (AlgebraicClosure ℚ)) n
        (A.emptyMotive.endpoint n x) (A.dual.emptyMotive.endpoint n y) := by
  have h := (pairing A).root_pair x y n
  rw [(pairing A).pair_eq] at h
  exact h

theorem chain_exp (x y) (n : ℕ) [NeZero n] :
    Complex.exp (2 * Real.pi * Complex.I / n) ^ (x ⬝ᵥ (chain A).val *ᵥ y) =
      (A.poincare.weil (algebraMap ℚ ℂ) n
        (A.expOver ℂ ((n : ℂ)⁻¹ • A.perZ x))
        (A.dual.expOver ℂ ((n : ℂ)⁻¹ • A.dual.perZ y))).val := by
  apply (root_iff A n x y _).mp
  exact chain_mod A x y n

end GutImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
