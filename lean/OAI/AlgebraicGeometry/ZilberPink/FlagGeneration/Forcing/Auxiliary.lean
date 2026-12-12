module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Detection
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Laurent
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Criterion for pinning via exists_legendre detector

To apply for a loss m, one may choose n = max m 0.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open Function PeriodBounds.MarkedSystems

namespace FlagCategory

variable {K : Type} [Field K] [CharZero K] {C : FlagCategory K}
  {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
  {X : C.FlagObject J} {m : ℤ}

lemma CompatibleOperator.of_scalar (T : C.CompatibleOperator m) {u} (hu : C.one.Hom X u) (mono : Injective u.mulVec)
    (h : ∃ a : K⸨X⸩, T.mat X = a • (1 : Matrix J J _)) :
    T.mat X = T.scalar • (1 : Matrix J J _) := by
  obtain ⟨a,e⟩ := h
  have eq : T.mat C.one = a • (1 : Matrix Unit Unit _) :=
    (mat_cancel_left ((injective_mulVec_map_iff _ (algebraMap K K⸨X⸩)).mpr mono)) (by
      change castL u * _ = castL u * _
      rw [← T.natural hu, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one])
  simpa [CompatibleOperator.scalar, eq]

theorem CompatibleOperator.routed {I : Type} [Fintype I]
    {N : Matrix I I K} {π : Matrix J I K} {F : K → ModuleFlag K⸨X⸩ I}
    (T : C.CompatibleOperator m) {u} (hu : C.one.Hom X u) (mono : Injective u.mulVec)
    {n : ℤ} (le : m ≤ n) (test : Detects N π F n) (doubles : Doubles F)
    {E : C.FlagObject L} {p} (hp : E.Hom X p) {q : Matrix L I K}
    (epi : Surjective q.mulVec) (ex : Exact N.mulVec q.mulVec) (pq : p*q = π)
    (hF : ∀ c, E.Test ((F c).map (castL q))) :
    T.mat X = T.scalar • (1 : Matrix J J _) := by
  have epi' : Surjective (castL q).mulVec := (surjective_mulVec_map_iff ..).mpr epi
  have ex' : Exact (castL N).mulVec (castL q).mulVec := (mat_exact_scalar ..).mpr ex
  obtain ⟨s,hs⟩ := mulVec_surjective_iff_exists_right_inverse.mp epi'
  let H := s * (T.mat E * castL q)
  have eq : castL q * H = T.mat E * castL q := by
    unfold H; rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  apply T.of_scalar hu mono
  apply test.laurent doubles H
  · unfold H; rw [Matrix.mul_assoc, Matrix.mul_assoc, mat_exact_mul ex',
        Matrix.mul_zero, Matrix.mul_zero]
  · have cq : castL π = castL p * castL q := by rw [← pq]; exact Matrix.map_mul ..
    rw [cq, Matrix.mul_assoc, eq, ← Matrix.mul_assoc, ← T.natural hp, Matrix.mul_assoc]
  · intro c i v hv
    have h := T.loss (hF c) i _ (ModuleFlag.mem_map.mpr ⟨v,hv,rfl⟩)
    have hg := C.lr_good (hF c).1
    obtain ⟨w,hw,e⟩ := ModuleFlag.mem_map.mp
      (hg.anti (show i-n ≤ i-m by omega) h)
    refine Submodule.mem_sup.mpr ⟨w,hw,H *ᵥ v - w,?_,add_sub_cancel ..⟩
    exact (ex' _).mp (by rw [mulVec_sub, e, mulVec_mulVec, eq, ← mulVec_mulVec, sub_self])

lemma FlagObject.HasScalarAction.of_mono {Y : C.FlagObject L} {p}
    (hy : Y.HasScalarAction) (hp : X.Hom Y p) (mono : Injective p.mulVec) :
    X.HasScalarAction := by
  intro m T
  have inj : Injective (castL p).mulVec := (injective_mulVec_map_iff ..).mpr mono
  apply mat_cancel_left inj
  rw [← T.natural hp, hy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma FlagObject.HasScalarAction.of_epi {Y : C.FlagObject L} {p}
    (hy : Y.HasScalarAction) (hp : Y.Hom X p) (epi : Surjective p.mulVec) :
    X.HasScalarAction := by
  intro m T
  have surj : Surjective (castL p).mulVec := (surjective_mulVec_map_iff ..).mpr epi
  apply mat_cancel_right surj
  rw [T.natural hp, hy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
