module

public import OAI.NumberTheory.BSD.C11.H.W.Pick
public import OAI.NumberTheory.BSD.C11.Script.Warps
public import OAI.NumberTheory.BSD.C11.E.Site.Badge
public import OAI.NumberTheory.BSD.C11.C.Inputs.Power
public import OAI.NumberTheory.BSD.C11.C.GrLim.Mass

/-!
# Initial families for interpolation

An input at RawW level, independent of any degeneration choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.RawW
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Filter
open scoped Topology

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]

structure Garden (R : RawW C) where
  letter (n : ℕ) : Gauge (R.P n).X (Fin 2)
  word (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n : ℕ) :
    Gauge (tensor (fun _ : J => (R.P n).X)) (J × Fin 2)

variable {R : RawW C}

/-- Compatibility, integrality, and finite estimate for the projection property. -/
structure Garden.Good (g : R.Garden) (k : ∀ n, (C n).KLin Kalg) : Prop where
  letter (n) : (g.letter n).Good (k n).toScalars
  badge (n) : (g.letter n).Badged (R.P n).initial.base.Integral
  word (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n) :
    (g.word J n).Good (k n).toScalars
  word_badge (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n) :
    (g.word J n).Badged ((R.P n).initial.col (.of _ _ J)).Integral
  power (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n) :
    Nonempty ((g.letter n).Power (g.word J n))
  scalars (n) : (R.P n).initial.Scalars (k n).toScalars
  loss (w) (_ : Prim w) (d) (_ : (Offset.letter R.T).Positive w d)
    (t H) (_ : AuxGeom.Deg H d)
    (A) (_ : (Offset.letter R.T).Large w d A) (l B) (_ : B ⊆ A)
    (_ : (B.card : ℤ) = d + (Offset.letter R.T).slope l w) :
    Tendsto (fun n => gapLoss (R.P n).net ((g.letter n).code t w H A)
      (fun i => {r : A | (R.P n).color i = l → r.val ∈ B})) wFilter (𝓝 0)

end OAI.NumberTheory.BSD.C11.RawW
