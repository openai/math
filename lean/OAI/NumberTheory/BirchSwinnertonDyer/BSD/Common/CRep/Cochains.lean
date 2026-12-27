module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map

/-!
# Reduction of integral cochains

A finite type p-adic continuous coefficient module has termwise-complete
cochains. If torsion-free, reduction of the coefficients agrees with
derived reduction of cochains (here expressed by the actual termwise SES).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : CRep ℤ_[p] G) [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M]

local instance (N : CRep ℤ_[p] G) (j : ℕ) :
    Subsingleton (N.cochains.X (.negSucc j)) :=
  ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg (by omega))

lemma cochains_limit (i : ℤ) : IsTowerLimit
    (fun n ↦ (M.modPowDesc (Nat.le_succ n)).cochains.f i)
    (fun n ↦ (M.toModPow n).cochains.f i) := by
  cases i with
  | ofNat j =>
    have := FGP.compact p M
    exact (FGP.towerLimit p M).continuousMap (B := Fin j → G)
      (fun n ↦ ModPow.continuous_mk p n)
      (fun _ ↦ continuous_of_discreteTopology)
  | negSucc j =>
    exact .of_subsingleton

variable [Module.IsTorsionFree ℤ_[p] M]

lemma cochains_reduction (n : ℕ) : IsReduction n (M.toModPow n).cochains := by
  refine IsSES.of_f ?_
  rintro (j|j)
  · have := FGP.compact p M
    have := FGP.t2Space p M
    let c : ℤ_[p] := (p : ℤ_[p]) ^ n
    have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
    have he := (continuous_const_smul (T := M) c).isClosedEmbedding (smul_right_injective _ hc)
    refine .of_module ?_ ?_ ?_
    · intro x y hxy
      change M.Cochain j at x y
      change c • x = c • y at hxy
      exact ContinuousMap.ext fun z ↦ he.injective (DFunLike.congr_fun hxy z)
    · intro x
      change M.Cochain j at x
      constructor
      · intro hx
        choose a ha using fun z ↦ (M.toModPow_exact n (x z)).mp (DFunLike.congr_fun hx z)
        have ca : Continuous a := by
          rw [he.isEmbedding.continuous_iff,
            show (fun y : M ↦ c • y) ∘ a = x from funext ha]
          exact x.continuous
        exact ⟨(⟨a,ca⟩ : M.Cochain j), ContinuousMap.ext ha⟩
      · rintro ⟨a,rfl⟩
        change M.Cochain j at a
        exact ContinuousMap.ext fun z ↦ (M.toModPow_exact n).apply_apply_eq_zero (a z)
    · intro y
      change (M.modPow n).Cochain j at y
      obtain ⟨s,hs⟩ := (M.toModPow_surjective n).hasRightInverse
      have cs : Continuous s := continuous_of_discreteTopology
      exact ⟨(⟨s ∘ y, cs.comp y.continuous⟩ : M.Cochain j), ContinuousMap.ext fun _ ↦ hs _⟩
  · exact .of_module
      (fun _ _ _ ↦ Subsingleton.elim ..)
      (fun _ ↦ iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩)
      (fun _ ↦ ⟨0, Subsingleton.elim ..⟩)

lemma cochains_tower :
    IsReductionTower (fun n ↦ (M.modPowDesc (Nat.le_succ n)).cochains)
      (fun n ↦ (M.toModPow n).cochains) :=
  ⟨M.cochains_reduction, M.cochains_limit⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
