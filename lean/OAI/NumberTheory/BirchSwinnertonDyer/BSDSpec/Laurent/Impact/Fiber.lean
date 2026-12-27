module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Plaza
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Fiber convention

Complexes in the comparison have ℤ degrees in an abelian category.
For compact support we use the usual fiber, with differential
`(x,y) ↦ (dx, loc x − dy)`. We index the y-components by places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Impact

abbrev Cpx (C : Type 1) [LargeCategory C] [Abelian C] := CochainComplex C ℤ

open HomologicalComplex
variable {C D : Type 1} [LargeCategory C] [LargeCategory D] [Abelian C] [Abelian D]
  {ι : Type}

structure Fiber {X : Cpx C} {Y : ι → Cpx C} (loc : ∀ w, X ⟶ Y w) where
  obj : Cpx C
  fst : obj ⟶ X
  snd (w : ι) (i j : ℤ) (h : j + 1 = i) : obj.X i ⟶ (Y w).X j
  diff (w : ι) (i j : ℤ) (h : j + 1 = i) :
    obj.d i (i+1) ≫ snd w (i+1) i rfl =
      fst.f i ≫ (loc w).f i - snd w i j h ≫ (Y w).d j i
  split (i j : ℤ) (h : j + 1 = i)
      {T : C} (x : T ⟶ X.X i) (y : ∀ w, T ⟶ (Y w).X j) :
    ∃! f, f ≫ fst.f i = x ∧ ∀ w, f ≫ snd w i j h = y w

abbrev complexes (F : C ⥤ D) [F.Additive] : Cpx C ⥤ Cpx D :=
  F.mapHomologicalComplex _

variable (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- Comparison map on cohomology induced by evaluation,
viewed on W of cohomology using exactness of W. -/
def alpha {X : Cpx C} {Z : Cpx D} (e : (complexes W).obj X ⟶ Z) (i : ℤ) :
    W.obj (X.homology i) ⟶ Z.homology i :=
  ((X.sc i).mapHomologyIso W).inv ≫ homologyMap e i

/-- Evaluation on fibers: termwise evaluation on both summands. -/
structure FiberMap {X : Cpx C} {Y : ι → Cpx C} {loc : ∀ w, X ⟶ Y w}
    {X' : Cpx D} {Y' : ι → Cpx D} {loc' : ∀ w, X' ⟶ Y' w}
    (F : Fiber loc) (F' : Fiber loc')
    (g : (complexes W).obj X ⟶ X') (l : ∀ w, (complexes W).obj (Y w) ⟶ Y' w) where
  map : (complexes W).obj F.obj ⟶ F'.obj
  fst : map ≫ F'.fst = (complexes W).map F.fst ≫ g
  snd (w : ι) (i j : ℤ) (h : j + 1 = i) :
    map.f i ≫ F'.snd w i j h = W.map (F.snd w i j h) ≫ (l w).f j

end BSDSpec.Laurent.Impact

end OAI.NumberTheory.BirchSwinnertonDyer
