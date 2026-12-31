module

public import OAI.NumberTheory.Langlands.AG.WP.Basic
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.BivReal

/-! # Chow normalization for WP -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.WP

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {X : Space k} {I : Type}

def xi [Finite I] (w : Weights I) (E : I → QC X) (h : ℝ) : RA (space w E) :=
  (h / w.D) • RA.of (c1 (line w E))

def Weights.speed (w : Weights I) (h : ℝ) (i : I) : ℝ := w.b i / h

lemma Weights.speed_pos (w : Weights I) {h : ℝ} (hh : 0 < h) (i : I) :
    0 < w.speed h i := div_pos (Nat.cast_pos.mpr (w.pos i)) hh

structure Normalization [Fintype I] (w : Weights I) (E : I → QC X) (h : ℝ) : Prop where
  small (n : ℕ) (hn : n < Fintype.card I) :
    RA.integral (flatOp (π w E)) ((xi w E h)^n) = 0
  top : RA.integral (flatOp (π w E)) ((xi w E h)^(Fintype.card I)) =
    algebraMap ℝ _ (∏ i, (w.speed h i)⁻¹)
  rel : (∏ i, (xi w E h - RA.pull (π w E)
    ((w.speed h i)⁻¹ • RA.of (chern (E i) 1)))) * xi w E h = 0

variable (k) in
class WPFlatAPI : Prop where
  bproper {X : Space k} {I : Type} [Finite I] (w : Weights I) {E : I → QC X}
    (h : ∀ i, (E i).IsBundle) : BProper (π w E)
  bflat {X : Space k} {I : Type} [Fintype I] (w : Weights I) {E : I → QC X}
    {n : I → ℕ} (h : ∀ i, (E i).HasRank (n i)) : BFlat (π w E) (∑ i, n i)

variable (k) in
class WPChowAPI : Prop extends WPFlatAPI k where
  normalization {X : Space k} {I : Type} [Fintype I] (w : Weights I) {E : I → QC X}
    (hE : ∀ i, (E i).HasRank 1) {h : ℝ} (hh : 0 < h) : Normalization w E h

export WPFlatAPI (bproper bflat)
export WPChowAPI (normalization)

lemma bflat_line [Fintype I] [WPFlatAPI k] (w : Weights I) {E : I → QC X}
    (hE : ∀ i, (E i).HasRank 1) :
    BFlat (π w E) (Fintype.card I) := by
  simpa using bflat w hE

end OAI.NumberTheory.Langlands.AG.WP
