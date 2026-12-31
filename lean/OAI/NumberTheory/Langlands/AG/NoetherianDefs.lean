module

public import Mathlib.RingTheory.Noetherian.Defs
public import OAI.NumberTheory.Langlands.AG.SchemeDefs

/-!
# (Locally) Noetherian schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k}

/-- Scheme with Noetherian affine charts. -/
class LocNoetherianScheme (X : Space k) : Prop extends IsScheme X where
  isNoetherianRing {A} (x : X A) (hx : IsChart x) : IsNoetherianRing A

/-- Noetherian scheme. -/
class NoetherianScheme (X : Space k) : Prop extends LocNoetherianScheme X where
  compact : CompactSpace X.Pt

attribute [instance] NoetherianScheme.compact

lemma IsChart.isNoetherianRing [LocNoetherianScheme X] {A} {x : X A} (hx : IsChart x) :
    IsNoetherianRing A :=
  LocNoetherianScheme.isNoetherianRing x hx

end OAI.NumberTheory.Langlands.AG
