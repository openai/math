module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DyeCast

/-!
# Woven scores
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Envelope Bar Lens
open scoped ENNReal


namespace Envelope

section
variable {P S B : Type}
  [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [Lattice P] [PartialOrder S] [Turn S] [Lattice B]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {s : Score (Twist P S)}

theorem Woven.of_loud (hs : s.Loud t.bed) : Woven t s where
  loud := hs
  generate h := (((dye_paint _ hs).cast h.toSource).start h).generated

end
end Envelope

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

lemma Packets.woven (P : Packets K) (I : ℕ → Type) (b : ℕ → ℝ) :
    Woven (P.hbar I b) (hyperScore I K) :=
  Woven.of_loud (P.hyperScore_loud I b)

namespace Raw

theorem OK.surj [RawPortal] {V : Raw P b T} (hu : U.OK) (hv : V.OK)
    (au : U.Air I) (av : V.Air I) (batch : QBatch I)
    (f : U.ambient I →ₗ[T.target.R] V.ambient I)
    (step : ∀ e, (P.hbar I b).High e → (U.w e).map f = V.w e)
    (d : HD I K) :
    ((U.F I).w d).map (Lens.map f) = (V.F I).w d :=
  (P.woven I b).surj (hv.fueled av batch) (hu.fueled au batch).toSeed f step d

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
