module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridData
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Circle

/-! The specialization rule. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid Nonstandard

variable [M : World] [Arith M]

abbrev Scale.radius (S : Scale) (β : ★ ℝ) := sExp (-4 * S.k ^ β / 5)

namespace Protocol

variable [ExactWireKit M] {S : Scale} {P : Protocol S} {A : Wire}

/-- From sample to center by extending the s-circle measurement
over a larger disk, flat around 0. -/
def Refocus (x : P.Sample A) (y : P.Center A) : Prop :=
  ∀ q : P.GridSite, ∃ f : ★ ℂ → q.board.Obj A,
    q.bench.DiskRep (S.radius q.β) f ∧
    (∀ z : S.Phase q.β, f z.s = x ⟨q,z⟩) ∧
    ∃ C : ★ ℝ, Limited C ∧ ∀ z, cnorm z ≤ sExp (-C * S.k) → f z = y q

end Protocol
end OAI.AlgebraicGeometry.ZilberPink.Transport
