module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Closure of pinned scenes

Spectator argument: insert a spectator Y next to X; if X pinned then
every CompatibleOperator acts as identity ⊗ its action at Y.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open MatrixApprox

namespace FlagCategory

variable {K : Type} [Field K] [CharZero K] (C : FlagCategory K)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

lemma pinned_one : C.one.HasScalarAction := by
  intro _ D
  ext _ _
  simp [CompatibleOperator.scalar]

variable {C} {X : C.FlagObject I} {Y : C.FlagObject J}

lemma FlagObject.HasScalarAction.plus (hx : X.HasScalarAction) (hy : Y.HasScalarAction) : (X.plus Y).HasScalarAction := by
  intro m D
  have h₁ := D.natural (X.hom_fst Y)
  have h₂ := D.natural (X.hom_snd Y)
  rw [hx, Matrix.smul_mul, Matrix.one_mul, castL, map_matFst] at h₁
  rw [hy, Matrix.smul_mul, Matrix.one_mul, castL, map_matSnd] at h₂
  apply mat_rows_ext
  · rw [Matrix.mul_smul, Matrix.mul_one, ← h₁]
  · rw [Matrix.mul_smul, Matrix.mul_one, ← h₂]

lemma FlagObject.HasScalarAction.spectator (hx : X.HasScalarAction) (Y : C.FlagObject J) {m : ℤ} (D : C.CompatibleOperator m) :
    D.mat (X.tensor Y) = 1 ⊗ₖ D.mat Y := by
  ext1 ⟨i,j⟩ ⟨i',j'⟩
  obtain ⟨G, hg⟩ := Y.hasTest
  obtain ⟨a, ha⟩ := hg.good.top
  obtain ⟨b, hb⟩ := hg.good.bot
  let D' : C.CompatibleOperator (m + (b - a)) := {
    mat := fun Z => (D.mat (Z.tensor Y)).submatrix (·, j) (·, j')
    natural := by
      intro M N _ _ _ _ Z Z' f hf
      ext1 k k'
      have h := congrFun (congrFun (D.natural (hf.tensor Y)) (k,j)) (k',j')
      simpa [castL, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
        apply_ite (algebraMap K K⸨X⸩)] using h
    loss := by
      intro M _ _ Z F hf p v hv
      let w := vecTensor v (Pi.single j' (1 : K⸨X⸩))
      have hw : w ∈ F.tensor G (p+a) := apply_mem_convSub _ hv (by rw [ha]; trivial)
      have hDw := D.loss (hf.tensor hg) _ _ hw
      let sel (z : M × J → K⸨X⸩) (k) := z (k,j)
      have e : (D.mat (Z.tensor Y)).submatrix (·, j) (·, j') *ᵥ v =
          sel (D.mat (Z.tensor Y) *ᵥ w) := by
        funext k
        simp [sel, w, mulVec, dotProduct, Fintype.sum_prod_type, vecTensor_apply,
          Pi.single_apply]
      rw [e]
      apply tensor_induction hDw (p := fun z => sel z ∈ F (p - (m + (b-a))))
      · exact (F _).zero_mem
      · exact fun _ _ hg₁ hg₂ => Submodule.add_mem _ hg₁ hg₂
      · intro r s hrs x h₁ y h₂
        by_cases h : b ≤ s
        · rw [hg.good.bot_of_le hb h, Submodule.mem_bot] at h₂
          rw [h₂, map_zero]
          exact (F _).zero_mem
        · have hs : sel (vecTensor x y) = y j • x := funext fun _ => mul_comm _ _
          rw [hs]
          exact (F _).smul_mem _ (hf.good.anti (by omega) h₁) }
  have e : D'.scalar = D.mat Y j j' := by
    have h := D.natural Y.hom_unitor
    rw [castL, basisMap_map, mul_basisMap, basisMap_mul] at h
    exact congrFun (congrFun h.symm j) ((),j')
  change D'.mat X i i' = (1 : Matrix I I _) i i' * D.mat Y j j'
  rw [hx, e, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma FlagObject.HasScalarAction.tensor (hx : X.HasScalarAction) (hy : Y.HasScalarAction) : (X.tensor Y).HasScalarAction := by
  intro m D
  rw [hx.spectator, hy, kronecker_smul, one_kronecker_one]

lemma FlagObject.HasScalarAction.dual (hx : X.HasScalarAction) : X.dual.HasScalarAction := by
  intro m D
  have h := D.natural X.hom_ev
  rw [hx.spectator, castL, map_matEv, C.pinned_one, Matrix.smul_mul, Matrix.one_mul] at h
  ext1 i j
  simpa [matEv, matCoev, one_apply, mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, eq_comm] using congrFun (congrFun h.symm ()) (i,j)

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
