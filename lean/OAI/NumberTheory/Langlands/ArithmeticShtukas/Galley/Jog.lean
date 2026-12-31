module

public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyLatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# A jog by a degree
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter LatticeModifications PIT Supply
open scoped Ac

namespace Jog

variable {I : Type} (M : Machine I) (i : I)

local notation "B" => M.bench i
local notation "R" => M.R i
local notation "N" => M.N i

private theorem cross {N₀ C : Ac} [Tensor N₀] {F : AF N₀ C} (A : Active F)
    {G : Type} [AddCommGroup G] {R₀ : Graded N₀ G}
    {g X Y} (f : Car R₀ A g X Y) :
    F.map (tRUnit X).inv ≫ₐ (f.whiskR (tUnit _)).arr =
      f.arr ≫ₐ A.wr (F.map (tRUnit Y).inv) _ := by
  -- Symmetric to PktPerm.right_nat's square.
  simp only [Car.whiskR, Car.whiskL, Car.arr_mk]
  streams A [aid _] <;> strings

variable {a b c a' b' : Grade} {X Y : M.N i}

theorem one_at {p q r} (f : Mat R (B).A p q) (g : Mat R (B).A q r)
    (x z) (y : q.idx) (e : ∀ y', y' = y) :
    (f.seq g).at x z = (f.at x y).seq (g.at y z) := by
  let : Unique q.idx := ⟨⟨y⟩, e⟩
  rw [Mat.seq_at, Fintype.sum_unique]; rfl

theorem clip_like {x y} (f : Mor (Atom.aux x) (Atom.aux y))
    (e : x.g = y.g) :
    (Latch.clip M i (a := x) (b := y) f).Like (Car.pure R (B).A ((B).F.map f)) := by
  rw [Latch.clip_of _ _ _ e]
  exact Car.like_ofEq ..

abbrev crate (g : Grade) (X : N) : Pkt N Grade := .single ⟨g, X⟩
abbrev pad (g) := crate M i g (tUnit _)

/-- One-by-one matrix. -/
abbrev dot (f : Ent R (B).A ⟨a, X⟩ ⟨b, Y⟩) :
    Mat R (B).A (crate M i a X) (crate M i b Y) := fun _ _ => f

/-- Unpack a jog. -/
abbrev lever (c a a') (X : N) :
    Mat R (B).A (crate M i a' X) ((crate M i a X).mul (pad M i c)) :=
  fun _ _ => Latch.clip M i (tRUnit X).inv

theorem lever_dot {f : Ent R (B).A ⟨a, X⟩ ⟨b, Y⟩} {g : Ent R (B).A ⟨a', X⟩ ⟨b', Y⟩}
    (e : a' = a+c) (e' : b' = b+c) (k : g.Like f) :
    (lever M i c a a' X).seq ((dot M i f).wr _) =
      (dot M i g).seq (lever M i c b b' Y) := by
  apply Mat.ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [one_at M i (lever M i c a a' X) _ _ _ ((), ()) (fun _ => rfl),
    one_at M i (dot M i g) _ _ _ () (fun _ => rfl), Mat.wr_same]
  exact Ent.square (clip_like _ _ _ e) (clip_like _ _ _ e') k
    ((Car.Like.refl f).wr _) (cross (B).A f)

private theorem clip_same {X : N} (e : a = b) :
    (Latch.clip M i (a := ⟨a, X⟩) (b := ⟨b, X⟩) (aid X)).Like
      (Car.pure R (B).A (aid ((B).F X))) := by
  rw [← (B).F.map_aid]
  exact clip_like _ _ _ e

abbrev pull (c a a') (X P : N) :
    Mat R (B).A (crate M i a' (X ⊗ₒ P)) ((crate M i a X).mul (crate M i c P)) :=
  fun _ _ => Latch.clip M i (aid _)

abbrev push (c a a') (X P : N) :
    Mat R (B).A ((crate M i a X).mul (crate M i c P)) (crate M i a' (X ⊗ₒ P)) :=
  fun _ _ => Latch.clip M i (aid _)

theorem repack_like (f : Ent R (B).A ⟨a, X⟩ ⟨b, Y⟩) (P)
    (e : a' = a+c) (e' : b' = b+c) :
    (((pull M i c a a' X P).seq (((dot M i f).wr _).seq
      (push M i c b b' Y P))).at () ()).Like (f.whiskR P) := by
  rw [one_at M i (pull M i c a a' X P) _ _ _ ((), ()) (fun _ => rfl),
    one_at M i _ (push M i c b b' Y P) _ _ ((), ()) (fun _ => rfl), Mat.wr_same]
  rw [← Car.thenTo_id (f.whiskR P), ← Car.id_thenTo ((f.whiskR P).thenTo _ _)]
  exact Car.Like.seq (clip_same _ _ e)
    (((Car.Like.refl f).wr _).seq (clip_same _ _ e'.symm) _) _

end Jog
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
