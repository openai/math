module

public import OAI.NumberTheory.BSD.Central.Point.Sum
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Isomorphisms across Points; two-term frame rows

A PWave is a generic isomorphism specializing to isomorphisms
at every Point; we bundle the whole family to simplify formulas.

A Deck consists of two arrows into a bundle; together they give a
basis (in this two-summand sense) at every Point. On specializing,
identify the bundle with the sum. Thus PWaves between pairs of
inputs glue to a PWave between outputs.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.C13

variable {A : AC} [A.Tensor]

structure PWave (B C : A.Bundle) where
  map (P : A.Point) : P.obj B ≅ₒ P.obj C
  sync (P : A.Point) : P.Sync B C (map A.genPoint).hom (map P).hom

namespace PWave

variable {B C D : A.Bundle}

abbrev gen (x : PWave B C) : B.fiber ≅ₒ C.fiber :=
  x.map A.genPoint

def refl (B : A.Bundle) : PWave B B where
  map _ := .refl _
  sync P := by exact P.sync_id B

def symm (x : PWave B C) : PWave C B where
  map P := (x.map P).symm
  sync P := by exact (x.sync P).symm

def trans (x : PWave B C) (y : PWave C D) : PWave B D where
  map P := (x.map P).trans (y.map P)
  sync P := by exact (y.sync P).comp (x.sync P)

def ofIso (e : B ≅ᵦ C) : PWave B C where
  map P := P.mapIso e
  sync P := by exact P.sync_map e.hom

end PWave

/-- Independent pair transport. -/
theorem desc_inj {C : Stage} {X Y U X' Y' U' : C.Obj}
    {s : X ⟶ₒ U} {t : Y ⟶ₒ U}
    {s' : X' ⟶ₒ U'} {t' : Y' ⟶ₒ U'}
    {x : X ≅ₒ X'} {y : Y ≅ₒ Y'} {u : U ≅ₒ U'}
    (hx : Sq x.hom u.hom s s') (hy : Sq y.hom u.hom t t')
    (h : Injective (Hom.desc s' t')) :
    Injective (Hom.desc s t) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have p : ((x.hom a, y.hom b) : X' ×ₒ Y') = (x.hom c, y.hom d) := by
    apply h
    simp only [Hom.desc_apply, ← hx.w_apply, ← hy.w_apply, ← map_add]
    exact congrArg u.hom e
  exact Prod.ext (x.injective (congrArg Prod.fst p)) (y.injective (congrArg Prod.snd p))

structure Deck (X Y U : A.Bundle) where
  s : X ⟶ᵦ U
  t : Y ⟶ᵦ U
  basis (P : A.Point) : Bijective (Hom.desc (P.map s) (P.map t))

namespace Deck

variable {X Y U X' Y' U' : A.Bundle}
variable (r : Deck X Y U) (r' : Deck X' Y' U') (P : A.Point)

theorem inj : Injective (P.map r.s) := by
  intro a b h
  have p : ((a,0) : P.obj X ×ₒ P.obj Y) = (b,0) := (r.basis P).injective (by simp [h])
  exact congrArg Prod.fst p

theorem spans (z : P.obj U) : ∃ a b, P.map r.s a + P.map r.t b = z := by
  obtain ⟨⟨a,b⟩,h⟩ := (r.basis P).surjective z
  exact ⟨a,b,h⟩

def row : X ×ᵦ Y ⟶ᵦ U :=
  r.s ∘ᵦ X.fst Y + r.t ∘ᵦ X.snd Y

theorem map_row : P.map r.row = Hom.desc (P.map r.s) (P.map r.t) ∘ₒ (P.prodIso X Y).hom := by
  rw [row, P.map_add, P.map_comp, P.map_comp, ← P.fst_prodIso, ← P.snd_prodIso]
  rfl

def rowIso : P.obj (X ×ᵦ Y) ≅ₒ P.obj U where
  hom := P.map r.row
  bijective := by
    rw [map_row]
    exact (r.basis P).comp (P.prodIso X Y).bijective

def basisIso : P.obj X ×ₒ P.obj Y ≅ₒ P.obj U :=
  ⟨_, r.basis P⟩

theorem basis_apply (a : P.obj X) (b : P.obj Y) :
    r.basisIso P (a,b) = P.map r.s a + P.map r.t b := rfl

variable {P} (x : P.obj X ≅ₒ P.obj X') (y : P.obj Y ≅ₒ P.obj Y')

/-- The induced isomorphism between fibers, given changes in both components. -/
def move : P.obj U ≅ₒ P.obj U' :=
  (r.basisIso P).symm.trans ((x.prod y).trans (r'.basisIso P))

theorem move_sum (a : P.obj X) (b : P.obj Y) :
    (r.move r' x y).hom (P.map r.s a + P.map r.t b) =
      P.map r'.s (x.hom a) + P.map r'.t (y.hom b) := by
  rw [← basis_apply, move, Iso.hom_apply, Iso.trans_apply, Iso.symm_apply_apply]
  rfl

theorem move_s :
    (r.move r' x y).hom ∘ₒ P.map r.s = P.map r'.s ∘ₒ x.hom := by
  ext a
  simpa only [map_zero, add_zero, Hom.comp_apply] using r.move_sum r' x y a 0

theorem move_comp :
    (r.move r' x y).hom ∘ₒ (r.rowIso P).hom =
      (P.map r'.s ∘ₒ x.hom ∘ₒ P.map (X.fst Y)) +
      (P.map r'.t ∘ₒ y.hom ∘ₒ P.map (X.snd Y)) := by
  change _ ∘ₒ P.map r.row = _
  rw [row, P.map_add, P.map_comp, P.map_comp]
  ext z
  simp only [Hom.comp_apply, Hom.add_apply, move_sum]

/-- Useful to trace cost: the induced change of basis when the inputs are unchanged. -/
theorem move_id (r' : Deck X Y U') (P : A.Point) :
    (r.move (P := P) r' (.refl _) (.refl _)).hom ∘ₒ (r.rowIso P).hom =
      (r'.rowIso P).hom := by
  rw [move_comp]
  change _ = P.map r'.row
  rw [row, P.map_add, P.map_comp, P.map_comp]
  rfl

/-- Extend across decks. -/
def glue (x : PWave X X') (y : PWave Y Y') : PWave U U' where
  map P := r.move r' (x.map P) (y.map P)
  sync P := by
    have h :
        P.Sync (X ×ᵦ Y) U'
          ((r.move r' (x.map A.genPoint) (y.map A.genPoint)).hom ∘ₒ (r.rowIso A.genPoint).hom)
          ((r.move r' (x.map P) (y.map P)).hom ∘ₒ (r.rowIso P).hom) := by
      rw [move_comp, move_comp]
      exact ((P.sync_map r'.s).comp ((x.sync P).comp (P.sync_map (X.fst Y)))).add
        ((P.sync_map r'.t).comp ((y.sync P).comp (P.sync_map (X.snd Y))))
    have k : P.Sync (X ×ᵦ Y) U (r.rowIso A.genPoint).hom (r.rowIso P).hom := P.sync_map r.row
    simpa only [Hom.assoc, Iso.hom_symm_comp, Hom.comp_id] using h.comp k.symm

variable {Z W V Z' W' V' : A.Bundle}
variable {r r' x y} {s : Deck Z W V} {s' : Deck Z' W' V'}
variable {z : P.obj Z ≅ₒ P.obj Z'} {w : P.obj W ≅ₒ P.obj W'}
variable {f : P.obj X ⟶ₒ P.obj Z} {f' : P.obj X' ⟶ₒ P.obj Z'}
variable {g : P.obj Y ⟶ₒ P.obj W} {g' : P.obj Y' ⟶ₒ P.obj W'}
variable {h : P.obj U ⟶ₒ P.obj V} {h' : P.obj U' ⟶ₒ P.obj V'}

theorem move_sq (hs : Sq f h (P.map r.s) (P.map s.s)) (ht : Sq g h (P.map r.t) (P.map s.t))
    (hs' : Sq f' h' (P.map r'.s) (P.map s'.s)) (ht' : Sq g' h' (P.map r'.t) (P.map s'.t))
    (hx : Sq x.hom z.hom f f') (hy : Sq y.hom w.hom g g') :
    Sq (r.move r' x y).hom (s.move s' z w).hom h h' := by
  apply Sq.of_apply
  intro p
  obtain ⟨a,b,rfl⟩ := r.spans P p
  rw [map_add h, hs.w_apply, ht.w_apply,
    move_sum, move_sum, map_add h', hs'.w_apply, ht'.w_apply, hx.w_apply, hy.w_apply]

end Deck
end OAI.NumberTheory.BSD.C13
