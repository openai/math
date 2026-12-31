module

public import OAI.NumberTheory.Langlands.Fock.GridShapes
public import OAI.NumberTheory.Langlands.DG.Shape.ShapePivot
public import OAI.NumberTheory.Langlands.DG.Shape.ShapeMark
public import OAI.NumberTheory.Langlands.Probe.Net

/-! Shape identities for a grid of slots of uniform shape. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock.Slots

open DG DG.Shape Probe

variable {s t u v w : Finset ℕ} {i j : ℕ}

theorem trail (e : Step s i t) : Cut s {i} t where
  disjoint := Finset.disjoint_singleton_right.mpr e.notMem
  mem := by intro; rw [e.mem, Finset.mem_singleton, or_comm]

theorem fresh (i : ℕ) : Step ∅ i {i} where
  notMem := by simp
  mem := by simp

variable (R : DG.Shape)

abbrev plane (s : Finset ℕ) := grid (fun _ => R) s

abbrev cut (p : Cut s t u) : CutK (plane R s) (plane R t) (plane R u) :=
  grid.cut (fun _ => R) p

abbrev split (p : Cut s t u) : Spl (plane R s) (plane R t) (plane R u) :=
  grid.split (fun _ => R) p

theorem cocomm (p : Cut s t u) : Cocomm (split R p) (split R p.flip) :=
  grid.cocomm (fun _ => R) p

theorem coassoc {x} (p : Cut s t v) (q : Cut v u x)
    (r : Cut t u w) (s' : Cut s w x) :
    Coassoc (split R p) (split R q) (split R r) (split R s') :=
  grid.coassoc (fun _ => R) p q r s'

theorem split_zero : split R (.lunit ∅) = diagOne := grid.zero _

theorem split_right (s) : split R (.runit s) = plainK (plane R s) := grid.runit _ s

/-- Marking the last slot, and marking the first slot. -/
abbrev tailK (e : Step s i t) : CutK (plane R s) R (plane R t) :=
  cut R (trail e)

abbrev headK (e : Step s i t) : CutK R (plane R s) (plane R t) :=
  cut R (trail e).flip

abbrev back (e : Step s i t) : Spl (plane R s) R (plane R t) :=
  (tailK R e).hom

abbrev fore (e : Step s i t) : Spl R (plane R s) (plane R t) :=
  (headK R e).hom

theorem back_fresh (i) : back R (fresh i) = markK R :=
  grid.lunit _ {i}

theorem fore_fresh (i) : fore R (fresh i) = plainK R :=
  grid.runit _ {i}

theorem splines_mark (p : Cut s t u) (q : Cut s v w)
    (a : Step t i v) (b : Step u i w) :
    Splines (split R q) (split R p ⊠ₖ markK R) (plainK _) (back R a) (back R b) :=
  (coassoc R p (trail b) (trail a) q).splines_mark

variable {R}

/-- Insert a vertex along one step. -/
@[instance_reducible]
def insertK (e : Step s i t) (x : R.Obj) : (plane R s).Hom (plane R t) :=
  (plane R s).inl x ≫ₖ (tailK R e).inv

section

variable (e : Step s i t) (x : R.Obj)

theorem insert_back : insertK e x ≫ₖ back R e = (plane R s).inl x := by
  rw [insertK, back, seq_assoc, (tailK R e).inv_hom, seq_id]

theorem insert_fore : insertK e x ≫ₖ fore R e = (plane R s).inr x := by
  have h : back R e ≫ₖ swap .. = fore R e := cocomm R (trail e)
  rw [← h, ← seq_assoc, insert_back, swap_inl]

theorem splines_back : Splines (split R (.runit s)) (back R e)
    (𝟙ₖ _) (one.atVertex x) (insertK e x) := by
  erw [Splines, Slide, insert_back, split_right]
  exact (Hom.tensor_inl (𝟙ₖ _) (one.atVertex x) one.v).symm

end

theorem splines_right (p : Cut s t u) (q : Cut s v w)
    (a : Step t i v) (b : Step u i w) (x : R.Obj) :
    Splines (split R p) (split R q) (𝟙ₖ _) (insertK a x) (insertK b x) :=
  .pivot (cut R (trail a)) (coassoc R p (.runit u) (.runit t) p)
    (coassoc R p (trail b) (trail a) q)
    (.refl _) (splines_back b x) (splines_back a x)

theorem splines_left (p : Cut s t u) (q : Cut v t w)
    (a : Step s i v) (b : Step u i w) (x : R.Obj) :
    Splines (split R p) (split R q) (insertK a x) (𝟙ₖ _) (insertK b x) :=
  (splines_right p.flip q.flip a b x).swap (cocomm R p.flip) (cocomm R q.flip)

section

variable (a : Step s i t) (b : Step t j v) (c : Step u i v) (d : Step s j u)
  (x y : R.Obj)

theorem splines_step : Splines (back R a) (back R c)
    (insertK d y) (𝟙ₖ R) (insertK b y) :=
  splines_left (trail a) (trail c) d b y

theorem insert_swap :
    insertK a x ≫ₖ insertK b y = insertK d y ≫ₖ insertK c x := by
  suffices (insertK a x ≫ₖ insertK b y) ≫ₖ back R c =
      (insertK d y ≫ₖ insertK c x) ≫ₖ back R c from
    (tailK R c).clear this
  rw [seq_assoc, seq_assoc, (splines_step a b c d y).eq,
    ← seq_assoc, insert_back, insert_back]
  exact Hom.tensor_inl _ (𝟙ₖ R) _

end
end OAI.NumberTheory.Langlands.Fock.Slots
