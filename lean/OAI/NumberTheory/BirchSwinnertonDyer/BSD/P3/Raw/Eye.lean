module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Gaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.ColAccessor

/-!
# Edge columns

Scalar operators (Lens) give columns of the inserted band at a depth
given by fee and vanishing. Also detection by monochromatic restrictions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw
open P4 Common P2 Sense SharedCat

variable {C : Context}

namespace Cabin

namespace Looks

variable {r : Cabin C} {D : Sheet C} {a b : Spokes} {x y : ℝ} {E E' : Cut Seam}

/-- Evaluate on the edge. -/
noncomputable def eye (h : r.Looks D a x y E) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) (f : NNReal) :
    (A.obj.ι → (r.sonde p n).Pupil (r.axis x) (r.axis y) E f) →+
      (D.paper p n ⟶ (D.hull a A c p n).L) := by
  exact h.glance p n A c f

variable (h : r.Looks D a x y E) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) (f : NNReal)

lemma eye_depth (v) :
    ((D.hull a A c p n).depth (-(f:ℝ))).Factors (h.eye A c p n f v) := by
  exact h.glance_depth p n A c f v

lemma eye_dark (v) (k : ℕ) (d : ℝ)
    (le : d ≤ (k : ℝ) / (p:ℕ) * Real.log (p:ℕ) - f)
    (hv : ∀ i, v i ∈ Pupil.darkCone k) :
    ((D.hull a A c p n).depth d).Factors (h.eye A c p n f v) := by
  exact h.glance_dark p n A c f v k d le hv

@[reassoc] lemma eye_res (g : r.Looks D b x y E') (l : E' ≤ E) (u : a ≤ b) (v) :
    h.eye A c p n f v ≫ ((D.deckRes D a b A c c p n).localMap (.finite p)).mapL =
      g.eye A c p n f (Pupil.see l ∘ v) := by
  exact h.glance_res p n A c f g l u v

lemma eye_castP (v) :
    h.eye A c p n f ((r.sonde p n).castP _ _ _ _ ∘ v) = h.colL A c p n v := by
  rewrite [Covers.colL_eq_pipe]; exact h.glance_cast p n A c f v

lemma eye_sail (d) (t : r.Covers D (.single y))
    (w : (Stars.Aster.single y).CanSwitch a d c)
    (k : Wind (r.axis x) (r.axis y) E (A.obj.localRep p) c d f) (v) :
    h.eye A c p n f ((r.sonde p n).sail k v) =
      t.colL A d p n v ≫
        ((D.deckRes D (.single y) a A d c p n).localMap (.finite p)).mapL := by
  rewrite [Covers.colL_eq_pipe]; exact h.glance_sail p n A c f t d w k v

end Looks
end Cabin

/-- Detect by splitting the y-spoke according to locally
constant color. -/
lemma Sheet.hull_detect {D : Sheet C} {A : Primary} {a : Spokes}
    {c p n} {y : ℝ} {X : C.R.sat.RAb}
    {f g : X ⟶ (D.hull a A c p n).L}
    (ha : Valid C a) (hy : a.Leaf y)
    {α : Type*} {z : GQ → α} (hz : IsLocallyConstant z)
    (check : ∀ b : Spokes, Valid C b → a ≤ b →
      b.root = a.root → b.face = a.face → b.spoke y ≤ a.spoke y →
      ∀ h, (∀ g, b.wind y g ≠ 0 → z g = z h) →
      let t := ((D.deckRes D a b A c c p n).localMap (.finite p)).mapL
      f ≫ t = g ≫ t) : f = g := by
  exact deck_detect ha hy hz check

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
