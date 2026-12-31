module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Spark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MaskCost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Scalar construction from masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {r : AbsGal ℚ → ℤ_[p]}
variable {C : Set (Paint K)} {L : GField} {σ : L.G} {d' : Paint K}
variable {f : F.Op F {seam x y e} d}

structure Prism (F : Fabric R (Paint K)) : Prop extends Spark F where
  mask {x y : ℕ} (hne : x ≠ y) {e : Seam K} {l h b : ℝ} (he : e.Sash l h b)
    (L : GField) {g : Pin} (hg : MaskCost e L b g) (σ : L.G) :
    ∃ f : F.Op F {seam x y e} (tack K x g),
      f.restrict (hueCover F x y he.nonneg L σ) =
        (Op.id F _).pay ((tack_nonneg ..).mpr hg.nonneg) ∧
      ∀ τ ≠ σ, f.restrict (hueCover F x y he.nonneg L τ) = 0

variable {l h b : ℝ} {g : Pin}

lemma Prism.exists_mark (hpr : Prism F) (hc : Clips (p^m) F)
    (hne : x ≠ y) (he : e.Sash l h b) (hr : Focus m r L) (hg : MaskCost e L b g) :
    ∃ f : F.Op F {seam x y e} (tack K x g), Mark m r f := by
  choose u hit off using hpr.mask hne he L hg
  choose a ha using L.surjective_proj
  choose k hk using fun σ => ZMod.intCast_surjective (PadicInt.toZModPow m (r (a σ)))
  refine ⟨∑ σ, k σ • u σ, Mark.of_hue hpr.toSpark hc hne he L (fun τ b hb => ?_)⟩
  have hk' : (k τ : ZMod _) = PadicInt.toZModPow m (r b) :=
    (hk τ).trans (hr _ _ ((ha τ).trans hb.symm))

  refine ⟨(tack_nonneg ..).mpr hg.nonneg, k τ, hk', ?_⟩
  rw [Op.restrict_sum, Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)]
  · rw [zres, hit]
  · intro σ _ hστ
    rw [zres, off σ τ (Ne.symm hστ), smul_zero]

