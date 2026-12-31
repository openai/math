module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotShape

/-!
# Column law for wall shapes

On a positive-frequency band, any column on the summed mark
gives elements of wall order one by linear vanishing.
Compare Edges.ColumnAPI.cut. Here at constant costs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] [Phases]
variable {R : Type} [CommRing R] [Algebra K0 R] {U : Type} [AddCommGroup U] [Lattice U]

def Wall.Column (w : Wall R) (B : Budget R U) : Prop :=
  ∀ {I : Band}, I.Pos → ∀ (p : U)
    {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : P) (v : ι → R), (∀ i, v i ∈ B.wire I p) →
    (∀ i j, w.Rel 4 (Edges.shift4 (-η) (f i)) (Edges.shift4 (-η) (f j)) (v i) (v j)) →
    ∀ (c : ι → K0), ∑ i, c i * (f i : P → K0) 0 = 0 →
      ∑ i, c i • v i ∈ (w.shape B (red η)).level I p 1

end OAI.NumberTheory.Langlands.BlochKato.TP
