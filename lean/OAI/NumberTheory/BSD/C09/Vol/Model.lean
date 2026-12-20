module

public import OAI.NumberTheory.BSD.C09.Vol.Section
public import OAI.NumberTheory.BSD.C09.Vol.Profile
public import OAI.NumberTheory.BSD.C09.Vol.Regular
public import OAI.NumberTheory.BSD.C08.Diag.Def
public import OAI.NumberTheory.BSD.C09.Energy.Def
public import OAI.NumberTheory.BSD.C07.Haar.Pin

/-! # Numerical data from an arithmetic model -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09

variable {A : AC} [A.Tensor] {G : PhaseGroup}

/-- Properties used to establish all numerical laws on such a model.
Separately assume `T.Sound` (see `Sound`) and `Silks T` as needed. -/
structure Model (T : Kernel A G) (N : Numerics) : Prop where
  standard : G.Standard
  regular (p : WaveSum) : T.cost.Regular (p.profile G)
  bound : T.cost.WaveBound N.a N.C
  vol {ι : Type} [Fintype ι] (P : WGraph ι) (k : ι → ℝ) :
    N.vol P k = T.volume (P.profile G) k

variable {T : Kernel A G} {N : Numerics}

/-- Wave graphs are regular. -/
theorem Model.regular_graph (h : Model T N) {ι : Type} (P : WGraph ι) :
    (P.profile G).Regular T.cost :=
  fun _ _ => h.regular _

end OAI.NumberTheory.BSD.C09
