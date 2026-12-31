module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Hands
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth

/-! Inputs from transverse marker geometry for column alignment.
Assume this for a filled Cloth on a loft. Only the two locks and
simple transverse zeroes are needed for constructing the master
score meter. Künneth comparisons and Reactor sales are separate. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var
open scoped Ac

variable [Division] {M : ModeAlg} {w : Tree}
    {G : Ac.{0}} [Abel G] {S : Atelier G (Ticket M w)}
    {A : Diagram w.channel G}

/-- Row-by-row orthogonality to all probes in a ticket. -/
def Ticket.Transverse (t : Ticket M w) (n : w.channel → ℤ) : Prop :=
  ∀ x ∈ t.probes, ∀ i, ∑ j : Fin 2, n (i,j) * x (i,j) = 0

/-- Transverse directions are free in total-at-width test.
Use locks at the first-column probe (also second) by the
joint-preservation criterion with the diagonal probe. -/
structure Weft (F : Cloth S A) : Prop where
  across (t : Ticket M w) (n : w.channel → ℤ) :
    t.Transverse n → F.val t (twice (fun i => n i)) ⊤ = F.val t 0 ⊤
  left (b : Grip M w) : F.Locks b.x b.z
  right (b : Grip M w) : F.Locks b.y b.z

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
