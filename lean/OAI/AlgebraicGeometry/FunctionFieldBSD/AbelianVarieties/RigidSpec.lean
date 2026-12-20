module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Global functions on abelian schemes
-/

public section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class RigidTheory : Prop where
  appTop {S : Scheme.{0}} [IsLocallyNoetherian S] {A : AGp S} (h : A.AbVar) :
    Function.Bijective A.alg.π.appTop

end OAI.NumberTheory.Transcendence.AGp
