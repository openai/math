module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Sound.RawPanel
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase
import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarSeq
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.PigmentLaw.PigmentLawUL

/-!
# Canonical panel validity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable [AddCommGroup P] [Lattice P]
variable [Module ℝ P] [Poles P]
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

variable [∀ i, Scalar (C i)] {h : V → ℝ} {a : ∀ i, Raw (C i) P}

theorem Raw.Sound.panel_valid (ha : Sound U (fun p => max (width p) 0) a)
    (γ : ∀ i, Pigment V (a i).Y)
    (hγ : Raw.PigmentLaw U.f width h a γ) : (ha.panel γ).Valid h where
  meet := ha.meet
  size := ha.len_eq
  inc hp := funext (fun l => ha.coding.cols_inc hp (fun i => γ i l))
  good p :=
    hγ.limitOf (U.ranked C) (Scalar.pres_q _) (Scalar.pres_eval _) (U.ranked_transfers C)
      p (ha.grid.obj p) _ (ha.coding.onto p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
