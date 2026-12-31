module

public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh

/-!
# Theater seam: hydration

Separate from `Movie.Projected` as this is the capability
used in the SR argument only.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {S : Roll K}

/-- Freshness and hydration at all widths. -/
structure Theater.Dew (R : Theater C S) : Prop where
  hyd (k) : (R k).Hydrated
  flip (k) : (R k).flip.Hydrated
  fresh (k) : (R k).AxisFresh

lemma Theater.Dew.flip_fresh {R : Theater C S} (h : R.Dew) (k) :
    (R k).flip.AxisFresh :=
  (h.fresh k).flip

end OAI.NumberTheory.Langlands.BlochKato
