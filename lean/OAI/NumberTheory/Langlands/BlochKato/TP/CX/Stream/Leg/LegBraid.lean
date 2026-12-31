module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Leg
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.BridgeMeet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXMap

/-!
# Braiding legs

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio DC Function


namespace Stream

open Fabric Fabric.Op _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] {F : Fabric R (HD I K)}


variable {L : Type} [Fintype L]

/-- Braid the meeting equality with a zero-fee matrix on both inputs.
The square is the braid hypothesis at this seam and toll. -/
theorem Leg.braid
    {S : Finset (Place ℚ)} {x y : ℕ} {e : Seam K}
    {r u v t a b : HD I K} {f : F.Op F (edge x y e) r}
    {α : L → (F.slot ∅ u).H 1} {β : L → (F.slot ∅ v).H 1}
    {M : Roll F J} {N : Roll F L} {C : Matrix J L (F.Op F ∅ 0)}
    (h : Leg S N x y e t f α β)
    (hf : f.Relay a) (hm : F.Monic (edge x y e) b) (price : a ≤ r+b)
    (sq : mcompPay (M.move x y (HS.const I e) (toll S x))
            (mcut C (Set.empty_subset _)) (zero_add _).le =
      mcompPay (mcut C (Set.empty_subset _))
            (N.move x y (HS.const I e) (toll S x)) (add_zero _).le) :
    Leg S M x y e t f (cxMap C u α) (cxMap C v β) :=
  WouldMeet.bridge h hf hm price sq

end Stream


end OAI.NumberTheory.Langlands.BlochKato.TP.CX
