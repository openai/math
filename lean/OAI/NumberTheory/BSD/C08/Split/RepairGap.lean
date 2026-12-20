module

public import OAI.NumberTheory.BSD.C08.Split.EdgeTest
public import OAI.NumberTheory.BSD.C08.Split.GadgetGap
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {K : Type} {L : ℕ}

section
variable {D : Stage} [D.Full] [D.Tensor] {T : D.Obj}
variable [MetricSpace K] [MeasurableSpace K] [Nonempty K]

/-- Existence of an exactly commuting edge test at Prokhorov gap ≤ ε
from the target. -/
def Repaired (t : Target T L K) (ε : ℝ) : Prop :=
  ∃ (V W : D.Obj) (p : Slot T V) (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K),
    V.vol = 1 ∧ W.vol = 1 ∧ IsEdgeTest R ∧
    ∀ J : Set (Fin L),
      gap (((Slot.left _ W).comp (p.tens p)).cut (t.event J))
        (R.ev (Metric.thickening ε (t.val '' J))) ≤ ε

end

section
variable {C D : Stage} [C.Tensor] [D.Tensor] {T : C.Obj} {X : D.Obj}
variable {P : Transport (fun _ : ℕ => C) D} [P.Exact] [P.Monoidal]

def Target.diag (t : Target T L K) (l : P.Link (fun _ => T) X) : Target X L K where
  val := t.val
  event J := (l.tens l).cut (fun _ => t.event J)

end

class RepairGap : Prop where
  exists_repair
    (K : Type) [Group K] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L →
      ∃ α : ℝ, 0 < α ∧
        ∀ (C D : Stage)
          [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Rational] [MRP.Catalyst C]
          [D.Full] [D.Tensor] [D.TensorFlat] [D.TensorVol] [D.Rational]
          (P : Transport (fun _ : ℕ => C) D) [P.Exact] [P.Monoidal]
          (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ Filter.atTop → P.Ultra u →
          (∀ x : ℝ, 0 < x → ∃ X : C.Obj, X.vol = x) →
          ∀ (T : C.Obj), T.vol = 1 → ∀ (X : D.Obj) (l : P.Link (fun _ => T) X)
            (M : Measurement (T ⊗ₒ T) L K),
            Good7 M δ α → Repaired (M.target.diag l) ε

end OAI.NumberTheory.BSD.C08.Split
