module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpPow

/-!
# Envelope interfaces: bare coefficient modifications

Lowest layer; pure data on slots of the single-axis modifications, for use as
the indexing input for the diagrams in p-adic comparisons (TP FIN, etc.).
The two cutoffs are for the effective coefficient and its negative Tate factor
respectively. The maps are totalized (not asserting properties like meromorphic
invertibility outside prescribed ranges of cutoffs, prices, seam support).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio

variable {K R : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [Ring R]

structure Staff (F : Warp R (Paint K)) (I : Type) [Fintype I] [DecidableEq I] where
  /-- Modification at x; unmodified elsewhere. -/
  patch (x : ℕ) (A C : ℝ) : Warp R (Paint K)
  /-- Raise cutoff A and/or lower cutoff C. -/
  raise (x : ℕ) (A C A' C' : ℝ) :
    (patch x A C).CoOp (patch x A' C') ∅ 0
  /-- From the scalar object to the patch at zero cutoffs. -/
  light (x : ℕ) : (F.pow I).CoOp (patch x 0 0) ∅ 0
  /-- Inverse. -/
  bare (x : ℕ) : (patch x 0 0).CoOp (F.pow I) ∅ 0
  /-- Across a seam from y to x. -/
  move (x y : ℕ) (E : Seam K) (Ax Cx Ay Cy : ℝ) (fee : Paint K) :
    (patch y Ay Cy).CoOp (patch x Ax Cx) {seam x y E} fee

variable {F : Warp R (Paint K)} {I : Type} [Fintype I] [DecidableEq I]

/-- Maps from a negative Tate coefficient into a modified coefficient,
one per basis vector. -/
structure Rib (S : Staff F Unit) (T : Staff F I) where
  feed (x : ℕ) (r A C : ℝ) (i : I) :
    (S.patch x 0 r).CoOp (T.patch x A C) ∅ 0

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
