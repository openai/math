module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs

/-!
# Weak universality spec

A universal vector extension remains universal on restriction of affine test category
to weakly complete rings, even requiring p zero or regular.

This is the overconvergence input for the crystal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open _root_.AlgebraicGeometry

class WeakUniversality : Prop where
  universal {K : Type} [CommRing K] {p : ℕ} (hK : DagFinite p K)
    {A : AGp (Sp K)} (U : A.UVE)
    {R : Type} [CommRing R] (hR : WTest p R) (s : K →+* R) :
    U.toUVBase.IsUniversal (WTest p) s

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
