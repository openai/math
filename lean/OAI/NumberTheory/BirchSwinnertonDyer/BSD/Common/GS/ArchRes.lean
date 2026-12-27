module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie

/-!
# Archimedean period data for Weil restriction to ℚ
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] [Places K] (G : GS K) [HasRes ℚ G]

variable (K) in
theorem ringPushout_arch :
    RingPushout (algebraMap ℚ K) (algebraMap ℚ ℝ)
      (.pi fun v : IPlace K => algebraMap K v.Completion)
      (.pi fun v : IPlace K => algebraMap ℝ v.Completion) :=
  .flip ((RingPushout.iff_algebra _ _ _ _).mpr (IPlace.isPushout_arch K))

abbrev resArchCoord (v : IPlace K) :=
  G.resCoord (algebraMap ℚ v.Completion) (algebraMap K v.Completion) (Subsingleton.elim _ _)

def resArchPts : (G.res ℚ).archPts ≃+ G.archPts :=
  (G.res ℚ).ratArchPts.trans (G.resPtPi (ringPushout_arch K))

lemma resArchPts_apply (x : (G.res ℚ).archPts) (v : IPlace K) :
    G.resArchPts x v =
      (G.resArchCoord v).app (.id _) ((G.res ℚ).extend ℝ v.Completion (x ratInf)) :=
  (G.resCoord_app_map (algebraMap K v.Completion) _ (.id _)
    (algebraMap ℝ v.Completion) _ (x ratInf)).symm

def resArchLieMap : (G.res ℚ).archLie →ₗ[ℝ] G.archLie :=
  LinearMap.pi fun v =>
    (((G.resArchCoord v).lie.restrictScalars ℝ).comp
      ((G.res ℚ).lieExtendOver ℝ v.Completion)).comp
        (G.res ℚ).ratArchLie.toLinearMap

lemma resArchLieMap_archDiagonal (x : (G.res ℚ).Lie) :
    G.resArchLieMap ((G.res ℚ).archDiagonal x) = G.archDiagonal (G.resLie ℚ x) := by
  funext v
  change (G.resArchCoord v).lie ((G.res ℚ).lieExtendOver ℝ v.Completion
    ((G.res ℚ).lieExtend ℝ x)) = _
  rw [lieExtendOver_lieExtend]
  exact resCoord_lieBaseChange _ _ x

variable [G.IsSmooth] [(G.res ℚ).IsSmooth]

lemma bijective_resArchLieMap : Function.Bijective G.resArchLieMap := by
  have h : Function.Surjective G.resArchLieMap := by
    intro x
    change x ∈ G.resArchLieMap.range
    exact G.denseRange_archDiagonal.induction_on x
      G.resArchLieMap.range.closed_of_finiteDimensional (fun y => by
        obtain ⟨z,rfl⟩ := (G.resLie ℚ).surjective y
        exact ⟨_, G.resArchLieMap_archDiagonal z⟩)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr h, h⟩
  rw [finrank_archLie, finrank_archLie]
  exact (G.resLie ℚ).finrank_eq

def resArchLie : (G.res ℚ).archLie ≃ₗ[ℝ] G.archLie :=
  LinearEquiv.ofBijective _ G.bijective_resArchLieMap

lemma resArchLie_archDiagonal (x : (G.res ℚ).Lie) :
    G.resArchLie ((G.res ℚ).archDiagonal x) = G.archDiagonal (G.resLie ℚ x) :=
  G.resArchLieMap_archDiagonal x

lemma resArchLie_apply (x : (G.res ℚ).archLie) (v : IPlace K) :
    G.resArchLie x v = (G.resArchCoord v).lie
      ((G.res ℚ).lieExtendOver ℝ v.Completion (x ratInf)) := rfl

lemma resArchPts_archExp (x : (G.res ℚ).archLie) :
    G.resArchPts ((G.res ℚ).archExp x) = G.archExp (G.resArchLie x) := by
  funext v
  let := v.rclike
  rw [resArchPts_apply, ← ratArchPts_apply _ ((G.res ℚ).archExp x),
    ratArchPts_archExp, extend_expOver,
    archExp_apply, resArchLie_apply, ratArchLie_apply]
  exact (G.resArchCoord v).app_exp _

theorem archComponents_res : (G.res ℚ).archComponents = G.archComponents :=
  index_range_eq_of_equiv _ _ G.resArchLie.toAddEquiv G.resArchPts G.resArchPts_archExp

lemma resArchLie_mem (x : (G.res ℚ).archLie) :
    G.resArchLie x ∈ G.archLattice ↔ x ∈ (G.res ℚ).archLattice := by
  rw [mem_archLattice, mem_archLattice, ← resArchPts_archExp, EmbeddingLike.map_eq_zero_iff]

theorem map_resArchLie_archLattice :
    (G.res ℚ).archLattice.map (G.resArchLie.restrictScalars ℤ).toLinearMap =
      G.archLattice := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (G.resArchLie_mem x).mpr hx
  · obtain ⟨x,rfl⟩ := G.resArchLie.surjective y
    intro hy
    exact ⟨x,(G.resArchLie_mem x).mp hy,rfl⟩

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
