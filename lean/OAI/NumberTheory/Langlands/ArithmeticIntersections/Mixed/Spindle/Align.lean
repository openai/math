module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Alignment of spindles under extension

Strong retention witness. Just the data part; no strength
or local compatibility hypotheses here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Spindle

open scoped Ac

variable {R S : Arith}

/-- Transport of spindle data under an arithmetic extension. -/
structure Align (m : Arith.Map R S) (s : Spindle R) (t : Spindle S)
    (K : Set GField) where
  iso (w : ℝ) : 0 ≤ w → IsoA (m.c (s.X w).obj) (t.X w).obj
  L {w} (hw : 0 ≤ w) {e : Ix} : 0 ≤ e →
    ((m.bundle (s.X w)).map (t.X w) (iso w hw).hom).push
      (m.g.sub ((s.node w).L e)) = (t.node w).L e
  slot {w} (hw : 0 ≤ w) {F} : F ∈ K → ∀ f,
    ((m.bundle (s.X w)).map (t.X w) (iso w hw).hom).push
      (m.g.sub (s.slot w F f)) = t.slot w F f
  rad {w v e} (h : Hop w v e) :
    m.c.map (s.rad w v e) ≫ₐ (iso v h.tgt).hom =
      (iso w h.src).hom ≫ₐ t.rad w v e

end Spindle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
