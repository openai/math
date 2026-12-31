module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study.Album
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.API

/-!
# Measured reconstruction and saturation — targets
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream Crown
open scoped ENNReal

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} (E : Point) {J : Type}
  {F : Fabric E.R (HD I K)} [Fintype J]

variable (b : ℕ → ℝ) (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin)

/-- Saturation for every pair of observers, at some choice of active set. -/
structure Stock (w : ℝ≥0∞) : Prop where
  infinite : {x | b x = 1}.Infinite
  finite : w ≠ ⊤
  mass {x x'} (hx : b x = 1) (hx' : b x' = 1) :
    ∃ A : Set ℕ, A.Nontrivial ∧ x ∈ A ∧ x' ∈ A ∧
      (Gaze.duo (gaze x : Gaze E (Volume S 0.06 A M spin 0)) (gaze x')).mass = w

abbrev baseline : Study E F J := ⟨b, S, M, spin, 0, 0⟩

/-- Raw recovery, and measured reconstruction/identification. -/
structure Library (w : ℝ≥0∞) : Prop extends Book E b S M spin where
  edition {v : Poles K} (hv : Warm b v) {d} (e : d = offset I v) :
    (⟨b, S, M, spin, v, d⟩ : Study E F J).Edition (w * ratio b v)

variable {E b S M spin} {w : ℝ≥0∞}

lemma Library.baseline (h : Library E b S M spin w) :
    (REC.baseline E b S M spin).Edition w := by
  simpa only [ratio_zero, mul_one] using h.edition (warm_zero h.positive) (d:=0) (by simp)

end

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

class LibraryAPI : Prop where
  library {p : Panel K} {I : Batch} {E : Point} {J : Type} [Fintype J] [DecidableEq J]
      {F : Fabric E.R (HD I K)} {S : Finset (Place ℚ)} {M : Roll F J} {spin} {w} :
    Rig p S M spin → Stock E p.b S M spin w → Library E p.b S M spin w

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
