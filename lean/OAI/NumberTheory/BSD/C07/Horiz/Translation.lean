module

public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.Dyad
public import OAI.NumberTheory.BSD.C14.DCut

/-!
# Translation invariance of unary horizontal packets

This interface is independent of the plain pencil module; proof
later (via deck translation and unary packet identification with
torsion shortening).
-/

@[expose] public section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Horiz

class Translation : Prop where
  exists_shift {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) (w : ℚ) (P : Dyad) :
    ∃ e : Z C w ≅ᵦ Z C w, ∀ (g : Dyad) (r : ℝ),
      e.fiber.hom.dmap (pkt C E w g r) = pkt C E w (↑(g + P)) r
  exists_neg {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) (w : ℚ) :
    ∃ e : Z C w ≅ᵦ Z C w, ∀ (g : Dyad) (r : ℝ),
      e.fiber.hom.dmap (pkt C E w g r) = pkt C E w (↑(-g)) r

end OAI.NumberTheory.BSD.Horiz
