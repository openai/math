module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletHead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck

/-!
# Scalar linkage axioms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Mallet

variable {T} {L : Fabric T.target.R (Paint K)}
    {P : ∀ i, Fabric (src i).R (Paint K)}

/-- Scalar linkage axioms used for synchronization.
The endpoint `P` should separately have good geometric bounds. -/
structure Valid (m : Mallet T L P) (Q : Packets K) (b : ℕ → ℝ) : Prop extends m.Aligned where
  deck : Q.Deck b L
  epi (d : Paint K) : d.2 = 0 → (∀ i, 0 ≤ (Q.bed b).w d i) → Surjective (m.head ∅ d 0)
  inj {J d j} : Forest (shortRoad K) J →
    (∀ {R : Type} [Ring R] {A : Fabric R (Paint K)}, Q.Deck b A → (A.slot J d).Pure j) →
    Injective (m.head J d j)

end Mallet

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
