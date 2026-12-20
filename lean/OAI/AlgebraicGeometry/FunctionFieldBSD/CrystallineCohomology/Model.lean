module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Lift model input to the crystal

The AV need not lift individually—we require a direct summand in
a lifting AV, as supplied by the prime-to-p polarization trick.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {R k : Type} [CommRing R] [CommRing k]

structure Model (p : ℕ) (π : R →+* k) {A : AGp (Sp k)} (_U : A.UVE) where
  prime : p.Prime
  wc : WC p R
  regular : IsRegular (p : R)
  dagFinite : DagFinite p R
  reduction : Reduction p π
  domain : IsDomain k
  principal : IsPrincipalIdealRing k
  B : AGp (Sp R)
  UB : B.UVE
  i : HomOver A (.id k) B π
  r : HomOver B π A (.id k)
  retract : r.comp i = .id _ _

namespace Model

variable {p : ℕ} {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE} (m : Model p π U)

/-- Coordinate indices: left Lie, right vector. -/
abbrev Idx (_m : Model p π U) := Fin U.n ⊕ Fin U.n

include m in
lemma test : WTest p R := ⟨m.wc, Or.inr m.regular⟩

include m in
lemma kill : (p : k) = 0 := m.reduction.kill

end Model

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
