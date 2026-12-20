module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Model

/-! # Existence of models for the crystal -/

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Crystal

class ModelExists : Prop where
  pair {p : ℕ} {R k : Type} [CommRing R] [CommRing k] [IsDomain k]
    [IsPrincipalIdealRing k]
    {π : R →+* k} (hp : p.Prime) (wc : WC p R) (reg : IsRegular (p : R))
    (dagFinite : DagFinite p R) (red : Reduction p π)
    {A D : AGp (Sp k)} {P : Bi A D} (h : DualPair A D P) (U : A.UVE) :
    Nonempty (Model p π U)
  field {p : ℕ} {R k : Type} [CommRing R] [Field k]
    {π : R →+* k} (hp : p.Prime) (wc : WC p R) (reg : IsRegular (p : R))
    (dagFinite : DagFinite p R) (red : Reduction p π)
    {A : AGp (Sp k)} (U : A.UVE) :
    Nonempty (Model p π U)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
