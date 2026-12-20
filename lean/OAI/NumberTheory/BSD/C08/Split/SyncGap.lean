module

public import OAI.NumberTheory.BSD.C08.Split.EdgeTest
public import OAI.NumberTheory.BSD.C08.Split.IsUnitary
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage
open MeasureTheory

/-- Ability to host countably many tensor slots by a tower of objects. -/
class HasTower (C : Stage) [C.Tensor] : Prop where
  exists_tower (X : C.Obj) (h : X.vol = 1) : ∃ Y : ℕ → C.Obj,
    (∀ n, (Y n).vol = 1) ∧ ∀ n, Nonempty (X ⊗ₒ Y (n+1) ≅ₒ Y n)

variable {C : Stage} [C.Tensor] [C.Full]
variable {V W A : C.Obj} {K : Type} [Group K] [MeasurableSpace K]

/-- Readings on a triangle, edges 01, 12, 02 respectively. -/
def TestSlots.triangle (s : TestSlots V W A (Fin 3) (Fin 3))
    (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K) : Label A.Cut ((K × K) × K) :=
  (s.read R 0 1 0 (by decide)).triple
    (s.read R 1 2 1 (by decide)) (s.read R 0 2 2 (by decide))

/-- Uniform bound on triangle cocycle defect. -/
def DefectLE [MetricSpace K] (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K) (d : ℝ) : Prop :=
  ∀ (A : C.Obj), A.vol = 1 → ∀ s : TestSlots V W A (Fin 3) (Fin 3),
    ∫ t, dist (t.1.1 * t.1.2) t.2 ∂(s.triangle R).law ≤ d

/-- Producing an exact cocycle from an edge test nearly satisfying the
cocycle identity.

The new vertex Y already includes the W spectator used for comparison:
the new cocycle and the old test (via q) are commuting labels on
the same tensor product Y ⊗ Y.
-/
class SyncGap : Prop where
  synchronize
    {C : Stage} [C.Tensor] [C.Full] [C.TensorVol] [C.TensorFlat] [HasTower C]
    {K : Type} [Group K] [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K] (hK : IsUnitary K)
    {V W : C.Obj} (hV : V.vol = 1) (hW : W.vol = 1)
    (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K) (hR : IsEdgeTest R)
    (δ : ℝ) (hδ : 0 < δ) (herr : DefectLE R (δ ^ 2)) :
    ∃ (Y : C.Obj) (p : Slot V Y)
      (q : Slot ((V ⊗ₒ V) ⊗ₒ W) (Y ⊗ₒ Y)) (Z : Label (Y ⊗ₒ Y).Cut K),
      Y.vol = 1 ∧ q.comp (Slot.left _ _) = p.tens p ∧ Z.IsCocycle ∧
      Z.Comm (R.push q.cut) ∧
      ∫ t, dist t.1 t.2 ∂(Z.pair (R.push q.cut)).law ≤ 10000 * δ

end OAI.NumberTheory.BSD.C08.Split
