module

public import OAI.NumberTheory.Langlands.Digit.Geometry

/-!
A regular ray reads a fixed lattice to increasing depth at constant rate.
The key condition besides linear cost is **clipping**: shorter duration
just amounts to a join with a temperature shift of the standard lattice.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Digit.Geometry

variable {A : Type} [Lattice A]

/-- A regular ray through time T at rate r. -/
structure Ray (g : Geometry A) (T r : ℝ) (X : ℝ → A) : Prop where
  window {t} (h : t ∈ Set.Icc 0 T) : g.Window 0 t (X t)
  cost {t} (h : t ∈ Set.Icc 0 T) : g.cost (X t) = t * r
  rank_clip {s t} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    g.rank (X s) (X t ⊔ g.delta s g.std) = 0

end OAI.NumberTheory.Langlands.Digit.Geometry
