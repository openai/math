module

public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C06.Lex.DiagAffine
public import OAI.NumberTheory.BSD.C06.LexCut.Defs
public import OAI.NumberTheory.BSD.AG.Marks.Defs

/-!
# Rank properties for width section functors

* Convexity along square steps, with affinity at an acyclic width.
* Diagonal affinity criterion for Good (in a strict stage).
* Monotonicity under positive semidefinite increments of widths.
* At a single pencil step, lengths (even modulo compatible cuts) do not
  decrease whenever both pencil arrows respect the cuts in question.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder

class LexLength : Prop where
  vol_convex {E : Geo} {J : Scope} {C : Stage}
      (F : LexMod (widthChart E J) C) {x p : Width} :
      GoodWidthIn J x → SquareStep J p →
      2 * (F.eval (x + p)).vol ≤ (F.eval x).vol + (F.eval (x + p + p)).vol
  vol_affine_of_acyclic {E : Geo} {J : Scope} {C : Stage}
      (F : LexMod (widthChart E J) C) {x p : Width} :
      GoodWidthIn J x → F.IsAcyclic x → SquareStep J p →
      2 * (F.eval (x + p)).vol = (F.eval x).vol + (F.eval (x + p + p)).vol
  good_of_diagAffine {E : Geo} {J : Scope} {C : Stage}
      (F : LexMod (widthChart E J) C) [C.Strict] {x : Width} :
      GoodWidthIn J x → DiagAffine J x (fun w => (F.eval w).vol) → F.Good x
  mem_of_pencil_obj {E : Geo} {J : Scope} {C : Stage}
      {F : LexMod (widthChart E J) C} (X : F.Cut) {x y p : Width}
      {u : F.eval x} {s t : MarkVal} :
      GoodWidthIn J x → GoodWidthIn J y → y = x + p →
      s ∈ marks E p → t ∈ marks E p → NoBase s t →
      F.act x y s u ∈ X.obj (widthTag E J y) →
      F.act x y t u ∈ X.obj (widthTag E J y) →
      u ∈ X.obj (widthTag E J x)
  mem_of_psd_obj {E : Geo} {J : Scope} {C : Stage}
      {F : LexMod (widthChart E J) C} (X : F.Cut) {x y : Width} {u : F.eval x} :
      GoodWidthIn J x → GoodWidthIn J y → x ≤ y →
      (∀ s ∈ marks E (y - x), F.act x y s u ∈ X.obj (widthTag E J y)) →
      u ∈ X.obj (widthTag E J x)
  gap_le_of_pencil_obj {E : Geo} {J : Scope} {C : Stage}
      {F : LexMod (widthChart E J) C} (X : F.Cut) {x y p : Width}
      {U : (F.eval x).Cut} {V : (F.eval y).Cut} {s t : MarkVal} :
      GoodWidthIn J x → GoodWidthIn J y → y = x + p →
      s ∈ marks E p → t ∈ marks E p → NoBase s t →
      (F.act x y s).map U ≤ V → (F.act x y t).map U ≤ V →
      gap U (X.obj (widthTag E J x)) ≤ gap V (X.obj (widthTag E J y))
  gap_mono_obj {E : Geo} {J : Scope} {C : Stage}
      {F : LexMod (widthChart E J) C} (Y X : F.Cut) {x y : Width} :
      GoodWidthIn J x → GoodWidthIn J y → x ≤ y →
      gap (Y.obj (widthTag E J x)) (X.obj (widthTag E J x)) ≤
        gap (Y.obj (widthTag E J y)) (X.obj (widthTag E J y))

namespace LexMod

export LexLength (vol_convex vol_affine_of_acyclic good_of_diagAffine)

variable [LexLength]
variable {E : Geo} {J : Scope} {C : Stage}
variable {F : LexMod (widthChart E J) C} {x y p : Width}

theorem Good.vol_affine (hx : F.Good x) (hp : SquareStep J p) :
    2 * (F.eval (x + p)).vol = (F.eval x).vol + (F.eval (x + p + p)).vol :=
  F.vol_affine_of_acyclic hx.valid hx.isAcyclic hp

theorem Good.diagAffine (hx : F.Good x) :
    DiagAffine J x (fun w => (F.eval w).vol) := by
  intro d hd i hi
  exact (hx.add_diag hd).vol_affine (.axis hi)

variable (F)

theorem vol_mono (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    (F.eval x).vol ≤ (F.eval y).vol := by
  simpa [gap_eq] using LexLength.gap_mono_obj (⊤ : F.Cut) ⊥ hx hy h

theorem len_le_of_pencil
    {U : (F.eval x).Cut} {V : (F.eval y).Cut} {s t : MarkVal}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : y = x + p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hs' : (F.act x y s).map U ≤ V) (ht' : (F.act x y t).map U ≤ V) :
    len U ≤ len V := by
  simpa [gap_eq] using
    LexLength.gap_le_of_pencil_obj (⊥ : F.Cut) hx hy h hs ht nb hs' ht'

theorem eq_of_pencil [C.Strict]
    {U : (F.eval x).Cut} {V : (F.eval y).Cut} {s t : MarkVal}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : y = x + p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hs' : (F.act x y s).map U ≤ V) (ht' : (F.act x y t).map U ≤ V)
    (hl : len V ≤ len U) :
    (F.act x y s).comap V ⊓ (F.act x y t).comap V = U ∧
    (F.act x y s).map U ⊔ (F.act x y t).map U = V := by
  constructor
  · refine (eq_of_len
      (le_inf ((Obj.Hom.gc _ _ _).mp hs') ((Obj.Hom.gc _ _ _).mp ht')) ?_).symm
    exact (F.len_le_of_pencil hx hy h hs ht nb
      ((Obj.Hom.gc _ _ _).mpr inf_le_left) ((Obj.Hom.gc _ _ _).mpr inf_le_right)).trans hl
  · exact eq_of_len (sup_le hs' ht') (hl.trans
      (F.len_le_of_pencil hx hy h hs ht nb le_sup_left le_sup_right))

end LexMod

end OAI.NumberTheory.BSD
