module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tinted.Form

/-!
# Reversal equation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}
variable {G : Fabric R (Paint K)} {m n : ℕ} {L : GField} {d' : Paint K}
variable {l h b : ℝ} {S : Finset (Place ℚ)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
variable {f : Matrix I I (F.Op F {seam x y e} d)}

lemma flipHue (F : Fabric R (Paint K)) (x y) (e : Seam K) {C}
    {σ : L.G} (hs : F.Covers {seam x y (e.piece L σ)} C) :
    F.Covers {seam y x (e.flip.piece L σ⁻¹)} C := by
  rw [← Seam.flip_piece]
  exact (ofRevCover F x y (e.piece L σ)).trans hs

lemma Tinted.reverse (hf : Tinted m ρ f)
    {g : Matrix I I (F.Op F {seam y x e.flip} d')} (hg : Tinted m ρ g)
    (hr : Sound ρ S) (hc : Clips (p^m) F) (hs : Spark F)
    (hxy : x ≠ y) (he : Neat e) (i k : I) :
    ∑ j, ((g i j).restrict (ofRevCover F x y e)).comp (f j k) =
      if i = k then (Op.id F _).pay (add_nonneg (hf i k).nn (hg i k).nn) else 0 := by
  obtain ⟨l,h,b,he'⟩ := he
  have he := (show Neat e from ⟨_,_,_,he'⟩)
  apply hs.detect hxy he' (hr.banner m)
  intro σ
  obtain ⟨u,hu⟩ := (hr.banner m).surjective_proj σ
  have H := hg.dot hf hr le_rfl he.flip he (ofRevCover F x y e) (Covers.refl F _)
    (hueCover F _ _ he'.nonneg _ σ)
    (flipHue F _ _ _ (Covers.refl F _)) (Covers.refl F _)
    (a := u⁻¹) (by rw [map_inv,hu]) hu i k
  simp only [Op.restrict_refl, inv_mul_cancel, hr.one, map_one, Matrix.one_apply] at H
  apply H.unique _ hc
  split
  · rw [Op.restrict_pay, Op.restrict_id]
    exact Cash.id.pay _
  · simpa using Cash.zero (add_nonneg (hf i k).nn (hg i k).nn)
