module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

-- The last binder i : I n binds a single coordinate.
example (p q : HP I K) (h : p ≤ q) : |p ⊓ q| = |p| := by
  ultra [h] with n hn i
  exact congrArg _ (inf_eq_left.mpr (hn i))

-- Coordinates of an expression.
example (d : HD I K) (p : HP I K) :
    Draw (d + mark 0 p) (fun n i => reps d n i + mark 0 (reps p n i)) := by
  ultra with n i; rfl

-- Width after a seam increment, with explicit representatives.
example (P : Packets K) (b) (r : Pair) (x : HS I K)
    (f : RowSeq I (Paint K)) (hf : PaintFit f) (j : ℕ) :
    Draw ((P.hbed I b).w (HD.mk f hf + stitch r x) j)
      (fun n i => (P.bed b).w (f n i + stitch r (reps x n i)) j) := by
  ultra with n i; rfl

-- Tell `ultra` to use explicit representatives instead of the default.
example (d : HD I K) (f : RowSeq I (Paint K)) (hf : Draw d f) (p : Pole K) :
    Draw (d + mark 0 (HP.const I p)) (fun n i => f n i + mark 0 p) := by
  change Draw (reel hf + mark 0 (HP.const I p)) _
  ultra with n i; rfl

-- State AE formulas directly.
example (d : HD I K) (h : ∀ᶠ n in uf.f, ∀ i, 0 ≤ reps d n i) : 0 ≤ d := by
  ultra; exact h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
