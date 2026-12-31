module

public import OAI.NumberTheory.Langlands.AG.ChowSegre
public import OAI.NumberTheory.Langlands.AG.BundTensor

import OAI.NumberTheory.Langlands.AG.BShortOps
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.AG.DualGrassMass

/-! # The dual sign -/

open CategoryTheory PowerSeries
namespace OAI.NumberTheory.Langlands.AG
namespace VolumeDual

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChernAPI k] {X : Space k}

private def Rule (E : Bund X) : Prop :=
  totalChern (QC.dual E) = rescale (-1) (totalChern E.obj)

private lemma small (E : Bund X) {n : ℕ} (hn : n ≤ 1)
    (h : E.obj.HasRank n) : Rule E := by
  apply PowerSeries.ext
  intro i
  rw [coeff_totalChern,coeff_rescale,coeff_totalChern]
  by_cases hi : n < i
  · rw [chern_above h.dual hi,chern_above h hi,mul_zero]
  by_cases hz : i = 0
  · rw [hz,chern_zero h.isBundle,chern_zero h.dual.isBundle,pow_zero,one_mul]
  obtain rfl : n = 1 := by omega
  obtain rfl : i = 1 := by omega
  rw [chern_dual_one E h,pow_one,neg_one_mul]

private lemma ses {E F G : QC X} {f : E ⟶ F} {g : F ⟶ G} (s : QC.BShort f g) :
    totalChern F = totalChern E * totalChern G :=
  totalChern_ses s.left s.mid s.right f g
    (fun _ x => sePair_module_iff.mp (s.ev x))

private lemma glue {E F G : QC X} {f : E ⟶ F} {g : F ⟶ G} (s : QC.BShort f g)
    (h : Rule ⟨_,s.left⟩) (i : Rule ⟨_,s.right⟩) :
    Rule ⟨_,s.mid⟩ := by
  unfold Rule at *
  rw [ses s.dual,i,h,mul_comm]
  change _ = rescale _ (totalChern F)
  rw [ses s,map_mul]

private lemma step_down (E : Bund X) {Y : Space k} (f : Y ⟶ X)
    (hf : Function.Injective (A.pull f))
    (h : Rule ((Bund.pull f).obj E)) : Rule E := by
  apply PowerSeries.ext
  intro i
  apply hf
  have g : totalChern ((QC.pull f).obj (QC.dual E)) =
      rescale (-1) (totalChern ((QC.pull f).obj E.obj)) := h
  rw [totalChern_pull (QC.dual_isBundle _), totalChern_pull E.property] at g
  have gi := congrArg (coeff i) g
  rw [coeff_map,coeff_rescale,coeff_map] at gi
  rw [coeff_rescale,map_mul,map_pow,map_neg,map_one]
  exact gi

open Grass

private lemma sign [ProjChowAPI k] (E : Bund X) {n : ℕ}
    (he : E.obj.HasRank n) : Rule E := by
  induction n generalizing X with
  | zero => exact small E (by decide) he
  | succ n ih =>
    refine step_down E (π E.obj 1) (projLaw he).pull_injective ?_
    have hk : (K E.obj 1).HasRank n := by simpa using hasRank_K 1 he
    have hq := hasRank_Q E.obj 1
    have s : QC.BShort (ι E.obj 1) (q E.obj 1) :=
      ⟨hk.isBundle,E.property.pull _,hq.isBundle,fun x =>
        sePair_module_iff.mpr ⟨injective_ι x,exact_ι_q x,surjective_q _ _ x⟩⟩
    exact glue s (ih _ hk) (small _ le_rfl hq)

public lemma mul [ProjChowAPI k] (E : Bund X) {n : ℕ} (he : E.obj.HasRank n) :
    segreDual E.obj * totalChern (QC.dual E) = 1 := by
  rw [show _ = _ from sign E he,segreDual_mul E.property]

end VolumeDual
end OAI.NumberTheory.Langlands.AG
