module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Duty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Optics
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mantle

/-!
# Supplying Tinted matrices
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

variable {C : ℝ} {hr : Sound ρ S}

lemma ward (hd : hr.Duty C) (hp : Prism F) (hc : Clips (p^m) F)
    (hne : x ≠ y) (he : e.Sash l h b) {g : Pin} (hg : Fee p m S C e b g) :
    ∃ f : Matrix I I (F.Op F {seam x y e} (tack K x g)), Tinted m ρ f := by
  choose f hf using fun i j =>
    hp.exists_mark hc hne he (hr.focus m i j) (hd.mask he.thick hg)
  exact ⟨Matrix.of f, hf⟩

lemma ward_right (hd : hr.Duty C) (hp : Prism F) (hc : Clips (p^m) F)
    (hne : x ≠ y) (he : e.flip.Sash l h b) {g : Pin} (hg : Fee p m S C e.flip b g) :
    ∃ f : Matrix I I (F.Op F {seam x y e} (tack K y g)), Tinted m ρ f := by
  choose f hf using fun i j =>
    hp.exists_mark hc (Ne.symm hne) he (hr.focus m i j).rev (hd.mask he.thick hg)
  exact ⟨Matrix.of fun i j => (f i j).restrict (ofRevCover F x y e),
    fun i j => (hf i j).ofRev⟩

lemma ward_mantle {A : ℕ → Fabric R (Paint K)} (hd : hr.Duty C)
    (hp : ∀ m, Prism (A m)) (hc : ∀ m, Clips (p^m) (A m)) :
    Mantle ρ S C A :=
  fun m _ _ hne _ _ _ _ he _ hg => ward hd (hp m) (hc m) hne he hg

