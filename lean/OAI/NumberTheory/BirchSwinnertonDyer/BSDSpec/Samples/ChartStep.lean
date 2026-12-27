module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Charts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

set_option autoImplicit false
open Filter TopologicalSpace Ports Disk

/-- For every guarded puncture set the one-step displacement
also equates germ cohomology lengths, degree by degree, under any
holomorphic substitution.

Lengths here are on the growth realization; by `Charted` one can use
the fixed levels there too. For `g` vs. `g+1` we simply use the same open
neighborhood — the substitution hypotheses for these two functions
are equivalent.
-/
def ChartStep (X : Machine) (T : Currents X.D) : Prop :=
  ∀ S (hs : Guard S) (H J : X.M.Entries S),
    (X.M.systemOf H).Shift (X.M.systemOf J) 1 →
    ∀ (i : Index) (d : Closed) (U : Opens ℂ) (g : ℂ → ℂ)
      (hg : Substitution d U g) (hg' : Substitution d U (fun z => g z + 1))
      (c : ((X.plant S hs).ambient J).Reading (T.atSubstitution i hg).union)
      (c' : ((X.plant S hs).ambient H).Reading (T.atSubstitution i hg').union),
      lengths (T.W i) c.chain = lengths (T.W i) c'.chain

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples
