module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Existence of Weil restriction of group schemes along finite flat morphisms. -/
class WeilTheory : Prop where
  exists_res {X Y : Scheme.{0}} [IsNoetherian X] (f : Y ⟶ X) [IsFinite f] [Flat f]
    (G : AGp Y) (hq : IsQuasiProjective G.alg.π) :
    ∃ R, Nonempty (WeilRes f R G)

end OAI.AlgebraicGeometry.FunctionFieldBSD
