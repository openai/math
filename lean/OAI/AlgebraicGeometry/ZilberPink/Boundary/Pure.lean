module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Weight
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Cartan
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialConditions

/-!
# Pure seat
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

lemma nice : AdjointCondition S.hG :=
  fun _ _ hq => ⟨S.minimal hq, S.cartan hq, S.noncompact hq⟩

variable [Needs]

lemma exists_seat : ∃ (m : PointedDomain) (q : S.G.Hom m.P),
    m.Prime ∧ q.Adjoint ∧ m.h m.pt = S.hG.map q :=
  Needs.prime S.hG S.conn S.red S.hG_real S.types_hG S.central_scal S.nice

/-- Pure atom. -/
def pure : PointedDomain := S.exists_seat.choose

/-- Adjoint projection. -/
def q : S.G.Hom S.pure.P := S.exists_seat.choose_spec.choose

lemma prime : S.pure.Prime := S.exists_seat.choose_spec.choose_spec.1

lemma adj : S.q.Adjoint := S.exists_seat.choose_spec.choose_spec.2.1

lemma base : S.pure.h S.pure.pt = S.hG.map S.q :=
  S.exists_seat.choose_spec.choose_spec.2.2

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
