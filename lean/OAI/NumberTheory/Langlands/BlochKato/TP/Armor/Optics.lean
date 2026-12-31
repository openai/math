module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Spark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Field

/-!
# Tinted matrices and naturality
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

section
omit [Fintype I] [DecidableEq I]

lemma Tinted.pay (hf : Tinted m ρ f) (h : d ≤ d') :
    Tinted m ρ (f.map fun u => u.pay h) := fun i j => (hf i j).pay h

lemma Tinted.restrict (hf : Tinted m ρ f) {e' : Seam K} (hn : 0 ≤ e') (hl : e' ≤ e) :
    Tinted m ρ (f.map fun u => u.restrict (edgeCover F x y hn hl)) :=
  fun i j => (hf i j).restrict hn hl

lemma Tinted.rev (hf : Tinted m ρ f) :
    Tinted m (fun σ => ρ σ⁻¹) (f.map fun u => u.restrict (revCover F x y e)) :=
  fun i j => (hf i j).rev

end

lemma Sound.focus (hr : Sound ρ S) (m : ℕ) (i j) :
    Focus m (fun σ => ρ σ i j) (hr.banner m) := fun _ _ he =>
  congrArg (fun A => A i j) (hr.through m he)

lemma Tinted.unique (hf : Tinted m ρ f)
    {g : Matrix I I (F.Op F {seam x y e} d)} (hg : Tinted m ρ g)
    (hs : Spark F) (hr : Sound ρ S) (hne : x ≠ y) (he : e.Sash l h b) : f = g :=
  Matrix.ext fun i j => (hf i j).unique (hg i j) hs (hr.focus m i j) hne he

lemma Tinted.natural (hf : Tinted m ρ f)
    {g : Matrix I I (G.Op G {seam x y e} d')} (hg : Tinted n ρ g)
    (hs : Spark G) (hr : Sound ρ S) (hne : x ≠ y) (he : e.Sash l h b)
    {a t : Paint K} (w : F.Op G {seam x y e} a) (i j : I) (hl : d+a ≤ t) (hl' : a+d' ≤ t) :
    (w.comp (f i j)).pay hl = ((g i j).comp w).pay hl' :=
  (hf i j).natural (hg i j) hs (hr.focus _ i j) hne he w hl hl'

lemma Tinted.commutes (hf : Tinted m ρ f)
    (hs : Spark F) (hr : Sound ρ S) (hne : x ≠ y) (he : e.Sash l h b)
    {a : Paint K} (w : F.Op F {seam x y e} a) (i j : I) :
    w.comp (f i j) = ((f i j).comp w).pay (add_comm ..).le :=
  hf.natural hf hs hr hne he w i j le_rfl _

