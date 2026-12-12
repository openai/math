module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.FilteredComparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Shifts
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import all OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlagLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Recovering realization from endomorphism data
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

namespace RealizationRules
open MatrixApprox

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

omit [DecidableEq J] in
lemma peelF {k : Type} [Field k] {F G : ModuleFlag k I}
    {π : Matrix J I k} {u : Matrix J Unit k}
    (hf : F.Good) (hg : Antitone G) (epi : Surjective π.mulVec)
    (e : (F.map π).comap u = ModuleFlag.jump 0) :
    let D := (G.tensor (dualF F)).comap ((1 : Matrix I I k) ⊗ₖ πᵀ)
    let E := D.map ((1 : Matrix I I k) ⊗ₖ uᵀ)
    E.map (basisMap k (Equiv.prodPUnit _)) = G := by
  dsimp only
  rw [ModuleFlag.comap_tensor_right _ (dualF_good hf) (minj_transpose.mpr epi),
      ModuleFlag.map_tensor, ModuleFlag.map_one_mat, ← dualF_map, ← dualF_comap, e,
      dualF_jump, neg_zero, tintor hg, ModuleFlag.shift_zero]

variable {R : Diagram}

lemma unitd : (ComparisonFamily.unit R).dual = ComparisonFamily.unit R := by
  apply ComparisonFamily.ext <;> funext <;> exact map_one _

lemma leave (Z : ComparisonFamily R I) :
    (Z.tensor (ComparisonFamily.unit R).dual).Realizes Z (basisMap R.K (Equiv.prodPUnit _))
      (fun _ => basisMap ℚ (Equiv.prodPUnit _)) (basisMap R.D (Equiv.prodPUnit _)) := by
  rw [unitd]
  have h := (Z.tensor (ComparisonFamily.unit R)).realizes_reindex (Equiv.prodPUnit _)
  rwa [ComparisonFamily.reindex_prodPUnit] at h

variable {S : RealizationRules R} {low : Set R.Pick} {d : ℕ}

lemma peel_map {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f b c F W} (h : X.Realizes Y f b c)
    (epi : Surjective f.mulVec) (s : S.See low d X F W) :
    S.See low d Y (F.map (castL f)) (fun p => (W p).map (b p)) := by
  rw [h.rat]
  exact S.see_map h.goodMap epi s

lemma peel_comap {X : ComparisonFamily R I} {Y : ComparisonFamily R J} {f b c F W} (h : X.Realizes Y f b c)
    (mono : Injective f.mulVec) (s : S.See low d Y F W) :
    S.See low d X (F.comap (castL f)) (fun p => (W p).comap (b p)) := by
  rw [h.rat]
  exact S.see_comap h.goodMap mono s

open PeriodBounds.MarkedSystems (map_kron)

variable [CharZero R.K]
variable {Z : FilteredComparison R I} {X : FilteredComparison R J}
variable {π : Matrix J I R.K} {u : Matrix J Unit R.K}

lemma peelFL {G : ModuleFlag R.K⸨X⸩ I}
    (proj : Z.To X π) (inc : (FilteredComparison.unit R).In X u)
    (hf : Z.F.Good) (hg : Antitone G) :
    let D := (G.tensor (dualF Z.L)).comap (castL ((1 : Matrix I I R.K) ⊗ₖ πᵀ))
    let E := D.map (castL ((1 : Matrix I I R.K) ⊗ₖ uᵀ))
    G = E.map (castL (basisMap R.K (Equiv.prodPUnit _))) := by
  have ex : (Z.L.map (castL π)).comap (castL u) = ModuleFlag.jump 0 := by
    rw [FilteredComparison.L, castL, castL, ← ModuleFlag.scale_map, ← ModuleFlag.scale_comap, proj.F, inc.F]
    exact scale_jump ..
  simp only [castL]
  rw [basisMap_map, map_kron, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (peelF ((ModuleFlag.scale_good ..).mpr hf) hg ((surjective_mulVec_map_iff ..).mpr proj.epi) ex).symm

/-- Peeling off the constant dual factor. -/
public lemma peel {G : ModuleFlag R.K⸨X⸩ I}
    (proj : Z.Out X π) (inc : (FilteredComparison.unit R).In X u)
    (hf : Z.F.Good) (hw : Z.W.Good) (hg : Antitone G)
    (s : S.See low d (Z.snap.tensor Z.snap.dual)
      (G.tensor (dualF Z.L)) (fun _ => Z.W.tensor (dualF Z.W))) :
    S.See low d Z.snap G (fun _ => Z.W) := by
  obtain ⟨_,a⟩ := proj.goodMap.realizes
  obtain ⟨_,b⟩ := inc.goodMap.realizes
  have i := Z.snap.realizes_id
  have h := peel_map (leave Z.snap) (mbij_basisMap _).2 <|
    peel_map (i.tensor b.dual) (msurj_kronecker msurj_one (msurj_transpose.mpr inc.mono)) <|
    peel_comap (i.tensor a.dual) (minj_kronecker minj_one (minj_transpose.mpr proj.epi)) s
  convert h using 1
  · exact peelFL proj.toTo inc hf hg
  · symm; funext p
    exact peelF hw hw.anti (u := (FilteredComparison.unit R).snap.rat X.snap u p)
      ((proj.goodMap.msurj p).mpr proj.epi) (by rw [proj.W]; exact inc.W p)

public lemma peel_lr {G : ModuleFlag R.K⸨X⸩ I}
    (proj : Z.To X π) (inc : (FilteredComparison.unit R).In X u)
    (hf : Z.F.Good) (hg : Antitone G)
    (s : S.LR (Z.snap.tensor Z.snap.dual) (G.tensor (dualF Z.L))) :
    S.LR Z.snap G := by
  rw [peelFL proj inc hf hg]
  have i := Z.snap.goodMap_id
  exact S.lr_map (leave Z.snap).goodMap (mbij_basisMap _).2 <|
    S.lr_map (i.tensor inc.goodMap.dual)
      (msurj_kronecker msurj_one (msurj_transpose.mpr inc.mono)) <|
    S.lr_comap (i.tensor proj.goodMap.dual)
      (minj_kronecker minj_one (minj_transpose.mpr proj.epi)) s

public lemma peel_see (proj : Z.Out X π) (inc : (FilteredComparison.unit R).In X u)
    (hf : Z.F.Good) (hw : Z.W.Good)
    (s : S.See low d (Z.snap.tensor Z.snap.dual)
      (Z.L.tensor (dualF Z.L)) (fun _ => Z.W.tensor (dualF Z.W))) :
    S.See low d X.snap X.L (fun _ => X.W) := by
  rw [FilteredComparison.L, ← proj.F, ModuleFlag.scale_map, ← funext proj.W]
  exact S.see_map proj.goodMap proj.epi
    (peel proj inc hf hw ((ModuleFlag.scale_good ..).mpr hf).anti s)

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
