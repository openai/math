module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain

/-!
# Pure atoms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The class of pure atoms we use. Q-simple adjoint nontrivial with
absolutely irreducible defining representation. No extra labels. -/
structure PointedDomain.Prime (m : PointedDomain) : Prop where
  red : m.P.Red
  minimal : m.P.Minimal
  centerless : m.P.Centerless
  nontriv : Nontrivial m.P
  span : Submodule.span ℂ (range m.P.mat) = ⊤
  inj : Function.Injective m.D.h

namespace Hodge

variable {G : QGrp}

/-- Real homomorphism from the Deligne torus. -/
def Real (h : Hodge G) : Prop :=
  ∀ s, G.gal cc (h s) = h (twist cc s.swap)

/-- Pure adjoint input, before changing rep/indexing. -/
structure PureSeed (h : Hodge G) : Prop where
  conn : G.Conn
  red : G.Red
  minimal : G.Minimal
  centerless : G.Centerless
  nontriv : Nontrivial G
  real : h.Real
  weight (z) : h (z,z) = 1
  types : h.Types
  cartan : G.Cartan (h iDel)
  noncompact : ¬ G.CompactType

end Hodge
