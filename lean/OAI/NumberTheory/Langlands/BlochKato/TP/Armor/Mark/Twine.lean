module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Spark

/-!
# Product rule for scalar marks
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

variable {s r' : AbsGal ℚ → ℤ_[p]} {l h b : ℝ}
variable {g : F.Op F {seam x y e} d'} {L' : GField}

/-- Pointwise multiplication of colors, as needed e.g. to factor movements
of a twisted representation into two simpler ones. -/
lemma Mark.comp (hf : Mark m r f) (hg : Mark m s g)
    (ha : Spark F) (hc : Clips (p^m) F)
    (hne : x ≠ y) (he : e.Sash l h b)
    (hr : Focus m r L) (hs : Focus m s L') (hm : ∀ σ, r' σ = r σ * s σ) :
    Mark m r' (f.comp g) := by
  apply of_hue ha hc hne he (L ⊔ L')
  intro σ u hu
  rw [hm, map_mul, Op.restrict_comp _ _ _
    (hueCover F x y he.nonneg (L ⊔ L') σ)]
  exact (hf.hueCash (hr.mono le_sup_left) he.nonneg hu _ (Covers.refl _ _)).comp
    (hg.hueCash (hs.mono le_sup_right) he.nonneg hu _ (Covers.refl _ _))

lemma Mark.rev_back {f : F.Op F {seam y x e.flip} d} (hf : Mark m r f) :
    Mark m (fun σ => r σ⁻¹) (f.restrict (ofRevCover F x y e)) :=
  Mark.ofRev (by simpa)
