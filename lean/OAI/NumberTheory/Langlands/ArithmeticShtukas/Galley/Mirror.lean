module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.DG.Post
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Probe mirrors

Positive-roll calculations with total comparisons. The maps are oriented
into the evaluation. Agreement through positive readings includes any
declared live terms, not just unspecified tails.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open _root_.CategoryTheory LatticeModifications Probe DG

variable {σ : Type} {d : σ → ℕ} {C D : DGCat.{0}} {G : Graph}
    (R : Roll G (Line ℚ d) C.Obj) (X : G.Rep (Probe.cat ℚ d C).Obj)

/-- Typed access to a line arrow. -/
def belt (A : (Probe.cat ℚ d C).Obj) {t u : Line ℚ d} (k : t ⟶ u) :
    A.ob (corner d t.level) ⟶ A.ob (corner d u.level) :=
  (lines A).map k

abbrev Badge := ∀ i t, R.obj i t ⟶ (X.obj i).ob (corner d t.level)

variable {R X}

structure Mirror (p : Badge R X) : Prop where
  iso (i t) : R.live i t → IsIso (p i t)
  tick (i) {t u} (k : t ⟶ u) : R.live i t → R.live i u →
    R.map i k ≫ p i u = p i t ≫ belt (X.obj i) k
  edge {i j} (e : G.edge i j) (t) : R.live i t → R.live j t →
    R.stroke e t ≫ p j t = p i t ≫ atV (X.map e) (corner d t.level)

namespace Mirror

variable {p : Badge R X} (h : Mirror p)
include h

@[instance_reducible] def lens (i t) (g : R.live i t) := have := h.iso i t g; asIso (p i t)

set_option backward.isDefEq.lazyProjDelta false

omit h in
theorem reverseSquare {T : Type*} [Category* T] {A B C D : T}
    (i : A ≅ B) (j : C ≅ D) {f : A ⟶ C} {g : B ⟶ D}
    (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  rw [← cancel_mono j.hom, Category.assoc, Category.assoc, h]
  simp

@[instance_reducible] def frame :
    R.Frame (X.post (panel ℚ d C).flip) where
  vertex i :=
    ⟨fun t g => (h.lens i t g).symm,
      fun k g k' => reverseSquare (h.lens _ _ g) (h.lens _ _ k') (h.tick i k g k')⟩
  naturality e t g g' := reverseSquare (h.lens _ _ g) (h.lens _ _ g') (h.edge e t g g')

omit h in
theorem fromFrame (f : R.Frame (X.post (panel ℚ d C).flip)) :
    ∃ p : Badge R X, Mirror p ∧
      ∀ i t (g : R.live i t), p i t = ((f.vertex i).iso t g).inv := by
  classical
  let p : Badge R X := fun i t => if g : R.live i t then ((f.vertex i).iso t g).inv else 0
  have k (i t) (g : R.live i t) : p i t = ((f.vertex i).iso t g).inv := dite_eq_left g
  refine ⟨p, ⟨?_, ?_, ?_⟩, k⟩
  · intro i t g
    rw [k i t g]
    exact Iso.isIso_inv _
  · intro i t u m g g'
    rw [k i t g, k i u g']
    exact reverseSquare _ _ ((f.vertex i).naturality m g g')
  · intro i j e t g g'
    rw [k i t g, k j t g']
    exact reverseSquare _ _ (f.naturality e t g g')

omit h in
theorem line_naturality {A B : (Probe.cat ℚ d C).Obj} (f : A ⟶ B)
    {t u : Line ℚ d} (k : t ⟶ u) :
    belt A k ≫ atV f (corner d u.level) =
      atV f (corner d t.level) ≫ belt B k :=
  ((panel ℚ d C).flip.map f).naturality k

theorem natural : R.Natural := by
  intro i j e t u k a b c d
  have := h.iso j u d
  rw [← cancel_mono (p j u), Category.assoc, h.edge e u b d, ← Category.assoc,
    h.tick i k a b, Category.assoc, line_naturality, ← Category.assoc,
    ← h.edge e t a c, Category.assoc, ← h.tick j k c d,
    Category.assoc]

omit h in
theorem post_line (f : Enh C D) (A : (Probe.cat ℚ d C).Obj)
    {t u : Line ℚ d} (k : t ⟶ u) :
    belt (f.comp A) k = f.h.map (belt A k) := by
  have aux {P Q : Line ℚ d ⥤ D.Obj} (e : P = Q) : P.map k ≍ Q.map k := by cases e; rfl
  exact eq_of_heq (aux (lines_comp f A))

theorem post (f : Enh C D) :
    Mirror (R := R.post f.h) (X := X.post (f.post (shape ℚ d)).h)
      (fun i t => f.h.map (p i t)) where
  iso i t g := by have := h.iso i t g; exact f.h.map_isIso _
  tick := by
    intro i t u k a b
    change f.h.map _ ≫ _ = _ ≫ belt (f.comp _) _
    rw [post_line, ← f.h.map_comp, h.tick i k a b, f.h.map_comp]
  edge := by
    intro i j e t a b
    change f.h.map _ ≫ _ = _ ≫ atV ((f.post _).h.map _) _
    rw [atV_post_enh, ← f.h.map_comp, h.edge e t a b, f.h.map_comp]

theorem adjust {R' : Roll G (Line ℚ d) C.Obj} (e : ∀ i t, R'.live i t → R.live i t)
    (q : ∀ i t, R'.obj i t ⟶ R.obj i t)
    (iso : ∀ i t, R'.live i t → IsIso (q i t))
    (tick : ∀ i {t u} (k : t ⟶ u), R'.live i t → R'.live i u →
      R'.map i k ≫ q i u = q i t ≫ R.map i k)
    (edge : ∀ {i j} (f : G.edge i j) t, R'.live i t → R'.live j t →
      R'.stroke f t ≫ q j t = q i t ≫ R.stroke f t) :
    Mirror (R := R') (X := X) (fun i t => q i t ≫ p i t) where
  iso i t g := by
    have := h.iso _ _ (e _ _ g)
    have := iso i t g
    infer_instance
  tick i _ _ k a b := by
    rw [← Category.assoc, tick i k a b, Category.assoc, h.tick i k (e _ _ a) (e _ _ b),
      Category.assoc]
  edge f t a b := by
    rw [← Category.assoc, edge f t a b, Category.assoc, h.edge f t (e _ _ a) (e _ _ b),
      Category.assoc]

end Mirror

variable [Fintype σ] [PrismLaw] {M : Metal}

/-- Two mirror readings for the same roll compare with exact marks. -/
theorem Mirror.align {R : Roll G (Line ℚ d) M.C.Obj}
    {X Y : G.Rep (M.probe d).Obj} {p : Badge R X} {q : Badge R Y}
    (a : Mirror p) (b : Mirror q)
    (m : M.Good) (r : (M.portrait d).Positive R) :
    ∃ e : X ≅ Y, ∀ i t, R.live i t →
      p i t ≫ atV (e.hom.app i) (corner d t.level) = q i t := by
  obtain ⟨e, h⟩ := (PrismLaw.clean d m).agree r a.frame b.frame
  refine ⟨e, fun i t g => ?_⟩
  have c : atV (e.hom.app i) (corner d t.level) ≫ (b.lens i t g).inv =
      (a.lens i t g).inv := h i t g
  change (a.lens i t g).hom ≫ _ = (b.lens i t g).hom
  rw [← cancel_mono (b.lens i t g).inv, Category.assoc, c,
    Iso.hom_inv_id, Iso.hom_inv_id]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
