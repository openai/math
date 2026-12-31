module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Width geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

/-- Distance read from the profile. -/
def Profile.dist {k I : Type} [Field k] (φ : Profile k I) (a b : I) : ℝ :=
  φ.width {a, b}

theorem Profile.dist_eq {k I : Type} [Field k] [inst : DecidableEq I]
    (φ : Profile k I) (a b : I) : φ.dist a b = φ.width {a, b} := by
  obtain rfl : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rfl

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-- Basic patch geometry of width. -/
structure Profile.Geometry (φ : Profile k I) (s : Set I) : Prop where
  nonneg {p} (hp : Active s p) : 0 ≤ φ.width p
  singleton {a} (ha : a ∈ s) : φ.width {a} = 0
  mono {p q} (hp : Active s p) (hq : Active s q) (sub : p ⊆ q) :
    φ.width p ≤ φ.width q
  union {p q} (hp : Active s p) (hq : Active s q) (h : (p ∩ q).Nonempty) :
    φ.width (p ∪ q) ≤ φ.width p + φ.width q

class GeoAPI : Prop where
  geometry {k I : Type} [NormedField k] [IsUltrametricDist k]
    {φ : Profile k I} {s : Set I} (h : φ.Space s) : φ.Geometry s
  point {k I : Type} [NormedField k] [IsUltrametricDist k] (a : I) :
    ∃! φ : Profile k I, φ.Space {a}

end OAI.NumberTheory.Langlands.BlochKato.Price
