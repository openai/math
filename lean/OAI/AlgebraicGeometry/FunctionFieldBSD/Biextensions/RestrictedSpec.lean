module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomFrob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The restricted power and Verschiebung differential
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.AGp

class RestrictedV : Prop where
  rpower_fro
    {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
    {Y X : AGp (Sp k)} {P : Bi Y X} (dual : DualPair Y X P)
    {R : Type} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hk : (p : k) = 0) (h : (p : R) = 0)
    {s t : k →+* R} (e : (fro p h).comp s = t)
    (v : Y.TanAt t) :
    Y.rpower p h _ v = Y.tanMapPt _ e ((HomOver.versch Y p h e).tanPt v)

end OAI.NumberTheory.Transcendence.AGp
