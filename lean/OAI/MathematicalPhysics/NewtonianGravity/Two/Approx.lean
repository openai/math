module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp Filter
open scoped ContDiff

/-- Any two lists of disjoint symplectic patches can be matched
arbitrarily well by a *single* word. -/
structure KickApprox : Prop where
  approx {d : ℕ} {ι : Type} [Finite ι]
    (hd : 2 ≤ d)
    {K : ι → Set (PC d)} {f g : ι → PC d → PC d}
    (hf : Patches (std d) K f) (hg : Patches (std d) K g) :
    ∃ w : ℕ → Word d, (∀ n, (w n).Dyadic) ∧
      ∀ i, CConvOn ∞ atTop (K i) (fun n => (w n).act ∘ f i) (g i)

end OAI.MathematicalPhysics.NewtonianGravity.Two
