module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
# Relabeling star axes (systems)

`R : Renaming p q` sends admissible stars on `ι` to admissible
stars on `κ` by relabeling along an embedding. It induces an order
embedding. A star system pulls back along this functor; subdivision
pulls back too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits
universe v u

variable {ι κ G : Type} {p : Aster ι G → Prop} {q : Aster κ G → Prop}

/-- An embedding of axes that preserves admissibility of stars. -/
structure Renaming (p : Aster ι G → Prop) (q : Aster κ G → Prop) where
  e : ι ↪ κ
  valid : ∀ ⦃A⦄, p A → q (A.rename e)

namespace Renaming

variable (R : Renaming p q)

/-- Relabel a star. -/
@[instance_reducible]
def star (A : Subtype p) : Subtype q := ⟨A.val.rename R.e,R.valid A.property⟩

lemma star_le_star [Group G] {A B : Subtype p} : R.star A ≤ R.star B ↔ A ≤ B :=
  Aster.rename_le_rename ..

lemma star_injective : Function.Injective R.star := by
  intro A B h
  have e : A.val.rename R.e = B.val.rename R.e := congrArg Subtype.val h
  refine Subtype.ext (Aster.ext ?_ ?_ ?_)
  · simpa using congrArg Aster.face e
  · simpa using congrArg Aster.root e
  · funext i; rw [← Aster.rename_wind A.val R.e i,e,Aster.rename_wind]

lemma monotone [Group G] : Monotone R.star :=
  fun _ _ => R.star_le_star.mpr

/-- The functor on admissible stars. -/
@[instance_reducible]
def stars [Group G] : Subtype p ⥤ Subtype q := R.monotone.functor

/-- The functor on faces. -/
@[instance_reducible]
def faces : Finset ι ⥤ Finset κ :=
  (show Monotone (Finset.map R.e) from fun _ _ => Finset.map_subset_map.mpr).functor

/-- Relabel with maximally large domain pulled back along `e`. -/
def full (q : Aster κ G → Prop) (e : ι ↪ κ) :
    Renaming (fun A => q (A.rename e)) q :=
  ⟨e,fun _ => id⟩

def validPull (b : Base κ G) (e : ι ↪ κ) :
    Renaming ((b.pull e).Valid) b.Valid :=
  ⟨e,fun A => (b.valid_rename e A).mpr⟩

def shortPull (b : Base κ G) (e : ι ↪ κ) (ℓ : ℝ) :
    Renaming ((b.pull e).Short ℓ) (b.Short ℓ) :=
  ⟨e,fun A => (b.short_rename e A ℓ).mpr⟩

/-- Reduce the domain. -/
def restrict {p' : Aster ι G → Prop} (h : p' ≤ p) : Renaming p' q :=
  ⟨R.e,fun _ h' => R.valid (h _ h')⟩

/-- Compose two relabelings. -/
def trans {σ : Type} {r : Aster σ G → Prop} (S : Renaming q r) : Renaming p r where
  e := R.e.trans S.e
  valid _ h := by rw [← Aster.rename_rename]; exact S.valid (R.valid h)

lemma trans_star {σ : Type} {r : Aster σ G → Prop} (S : Renaming q r) (A : Subtype p) :
    (R.trans S).star A = S.star (R.star A) :=
  Subtype.ext (Aster.rename_rename ..).symm

end Renaming

namespace BinaryCut
variable (c : BinaryCut ι G) (e : ι ↪ κ)

def rename : BinaryCut κ G where
  parent := c.parent.rename e
  i := e c.i
  leaf := (c.parent.rename_leaf ..).mpr c.leaf
  u := c.u
  v := c.v
  both := c.both
  hi := by rw [c.parent.rename_wind]; exact c.hi
  lo := c.lo
  sep := c.sep

lemma rename_left : (c.rename e).left = c.left.rename e :=
  (Aster.rename_setWind ..).symm

lemma rename_right : (c.rename e).right = c.right.rename e :=
  (Aster.rename_setWind ..).symm

lemma rename_meet : (c.rename e).meet = c.meet.rename e :=
  (Aster.rename_setWind ..).symm

lemma Within.rename {c : BinaryCut ι G} (h : c.Within p) (R : Renaming p q) :
    (c.rename R.e).Within q where
  parent := R.valid h.parent
  left := by rw [rename_left]; exact R.valid h.left
  right := by rw [rename_right]; exact R.valid h.right
  meet := by rw [rename_meet]; exact R.valid h.meet

end BinaryCut

variable [Group G] {C : Type u} [Category.{v} C]

private lemma transportSquare (X : Subtype q ⥤ C)
    {A B U V B' U' V' : Subtype q} {h₁ : A ≤ B} {h₂ : A ≤ U}
    {h₃ : B ≤ V} {h₄ : U ≤ V} {k₁ : A ≤ B'} {k₂ : A ≤ U'}
    {k₃ : B' ≤ V'} {k₄ : U' ≤ V'}
    (sq : IsPullback (X.map (homOfLE h₁)) (X.map (homOfLE h₂))
      (X.map (homOfLE h₃)) (X.map (homOfLE h₄)))
    (eB : B = B') (eU : U = U') (eV : V = V') :
    IsPullback (X.map (homOfLE k₁)) (X.map (homOfLE k₂))
      (X.map (homOfLE k₃)) (X.map (homOfLE k₄)) := by
  subst_vars; exact sq

lemma Subdivision.rename {X : Subtype q ⥤ C} (h : Subdivision X) (R : Renaming p q) :
    Subdivision (R.stars ⋙ X) where
  empty A e := h.empty (R.star A) (by
    change (A.val.rename R.e).mask = ∅
    ext; rw [Aster.mem_rename_mask,e]; rfl)
  pullback c hc := transportSquare X (h.pullback _ (hc.rename R))
    (Subtype.ext (c.rename_left R.e))
    (Subtype.ext (c.rename_right R.e))
    (Subtype.ext (c.rename_meet R.e))

def FaceCone.rename {X : Subtype q ⥤ C} {D : Finset κ ⥤ C}
    (c : FaceCone X D) (R : Renaming p q) :
    FaceCone (R.stars ⋙ X) (R.faces ⋙ D) where
  empty := by
    change IsZero (D.obj ((∅ : Finset ι).map R.e))
    rw [Finset.map_empty]; exact c.empty
  proj A h := c.proj (R.star A) (Finset.map_subset_map.mpr h)
  map_proj le A h := c.map_proj (Finset.map_subset_map.mpr le)
    (R.star A) (Finset.map_subset_map.mpr h)
  proj_map f h := c.proj_map (R.stars.map f) (Finset.map_subset_map.mpr h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
