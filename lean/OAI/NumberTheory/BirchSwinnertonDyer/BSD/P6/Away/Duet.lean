module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag

/-!
# Off-diagonal formula, in terms of dual Euler factors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
open _root_.CategoryTheory CategoryTheory Common

variable {p q : Nat.Primes}
    (X Y : CRep ℚ_[p] (GalAbs ℚ_[q]))

/-- Geometric Frobenius on inertia invariants. -/
abbrev flume :=
  X.ρ.toInvariants (localInertia ℚ_[q]) (localFrob ℚ_[q])⁻¹

variable [Module.Finite ℚ_[p] X] [IsModuleTopology ℚ_[p] X] [Module.Finite ℚ_[p] Y]

lemma ash_poly (hne : p ≠ q) (e : Y ≅ X.tateDual p) :
    LinearMap.charpoly ((q.val : ℚ_[p])⁻¹ • X.ash (localFrob ℚ_[q])) =
      LinearMap.charpoly (flume Y) := by
  let B : Y ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] X :=
    (CRep.forgetModule.mapIso e).toLinearEquiv
  have h (g y x) :
      B (Y.ρ g y) (X.ρ g x) = tateChar ℚ_[q] p ℚ_[p] 1 g * B y x := by
    rw [show B (Y.ρ g y) = (X.tateDual p).ρ g (B y) from e.hom.comm g y,
      CRep.tateDual_ρ_apply]
  rw [← one_smul ℚ_[p] (flume Y)]
  refine charpoly_duet _ _ B ?_ _ _ _ ?_
  · intro g hg y x
    rw [h, tateChar_inertia hne hg, one_mul]
  · intro y x
    rw [h, tateChar_frob hne, zpow_one, ← mul_assoc, inv_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr q.2.ne_zero

/-- Euler ratio in terms of both invariant spaces. -/
lemma duet (hne : p ≠ q) (L : X.ZLattice p)
    (h : LinearMap.det (1 - flume X) ≠ 0)
    (h' : LinearMap.det (1 - flume (X.tateDual p)) ≠ 0) :
    (alog p L.T.H1 : ℤ) - alog p (L.T.H 2) =
      (LinearMap.det (1 - flume X)).valuation -
        (LinearMap.det (1 - flume (X.tateDual p))).valuation := by
  have e : mill X = LinearMap.det (1 - flume (X.tateDual p)) := by
    have g := congrArg (Polynomial.eval 1) (ash_poly X _ hne (Iso.refl _))
    simp only [LinearMap.eval_charpoly, map_one] at g
    exact g
  rw [← e] at h' ⊢
  exact ratio L hne h h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
