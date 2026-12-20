module

public import OAI.NumberTheory.BSD.C03.ExtD.CostTens
public import OAI.NumberTheory.BSD.C03.ExtD.Chart
public import OAI.NumberTheory.BSD.Cat.Env.TensorData
public import OAI.NumberTheory.BSD.Cat.Env.TensorOver
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
# Realizing a monoidal seed in an AC

Wrapper specification: given warping (exact-grid) costs on the seed,
with tilted convolutions, realize this as an actual arithmetic category.
The construction is via the envelope theorem on the chart of these costs,
checking the tensor hypotheses using the monoidal seed and grid
and transferring tilted convolution via generation.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

variable {S : AddSeed.{2,_}} [S.Tensor] {G : Stage} [G.Tensor] (m : S.Model G) [m.Monoidal]

@[implicit_reducible] def paletteTensor : m.palette.TensorData where
  unit := S.unit
  unitIso := m.unitIso
  mul := ⟨fun x y => x ⊗ₚ y, m.tensIso⟩

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

namespace OAI.NumberTheory.BSD.C03.ExtD

class EnvelopeTheorem : Prop where
  realize {S : AddSeed.{2,1}} [S.Tensor]
    {G : Stage} [G.Full] [G.Bounded] [G.Tensor] [G.TensorFlat] [G.TensorVol]
    {m : S.Model G} [m.Monoidal] (c : Costs m)
    (ess : S.EssSmall)
    (char : ∀ n : ℕ, Function.Injective ((n+1) • G.unit.id))
    (grid : c.Grid) (tilted : c.Tilted) :
    ∃ (A : AC.Over G) (R : Envelope.Realization A.toAC c.chart),
      R.Generates ∧ ∃ t : A.Tensor,
        letI := t.toTensor
        R.Tensor m.paletteTensor ∧ A.toAC.Tilted

end OAI.NumberTheory.BSD.C03.ExtD
