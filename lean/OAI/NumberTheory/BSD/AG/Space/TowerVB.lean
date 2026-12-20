module
public import OAI.NumberTheory.BSD.AG.Coh.VB
public import OAI.NumberTheory.BSD.AG.Space.TowerAffine
import OAI.NumberTheory.BSD.AG.Space.TowerMV

/-!
# Passing vanishing of cohomology to tower limits

Specialize the continuity result to vector bundles. In particular, if
a line on a division tower is acyclic at each level (of some tail), it
is acyclic.
-/

namespace OAI.NumberTheory.BSD.AG.Tower

variable {Y B : Space} {X : ℕ+ → Space} {T : Tower X Y} [QCS B]

public theorem Base.acyclic (b : T.Base B) (aff : ∀ i, (b.atLevel i).IsAff)
    (E : VB B) (h : ∀ i, (E.pull (b.atLevel i)).Acyclic) :
    (E.pull b.atTop).Acyclic := by
  let C : Coeff B :=
    { M := E.sh
      get f := (E.pull f).sh
      ι f := E.shPull f
      isPull f := E.isPull_shPull f }
  have v : C.AffineVanishing := by
    intro _ _ f
    exact (E.pull f).acyclic_affine
  exact C.acyclic v E.sh_locallyFree b aff h

public theorem Base.acyclic_line (b : T.Base B) (aff : ∀ i, (b.atLevel i).IsAff)
    (L : Line B) (h : ∀ i, (L.pull (b.atLevel i)).Acyclic) :
    (L.pull b.atTop).Acyclic :=
  b.acyclic aff L.vb h

end OAI.NumberTheory.BSD.AG.Tower
