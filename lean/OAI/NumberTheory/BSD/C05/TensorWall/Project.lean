module
public import OAI.NumberTheory.BSD.C05.TensorWall.Basic
public import OAI.NumberTheory.BSD.C05.TensorWall.Mark
public import OAI.NumberTheory.BSD.C04.Wall.Proj
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Tensor systems along monoidal functors

Project along a volume-preserving right-exact monoidal functor between
tensor stages. Marker payload also projects if this functor preserves
the chosen scalars.

We again use `.proj`, compatible with the underlying `WallSys` etc.
There is an evident `Link` between a tensor wall system and its projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C C' : Stage}
  {ι κ : Type} [Finite ι] [Finite κ]

namespace SymWall

variable {c : ℝ} (W : SymWall R C c) (F : AddFun C C') [F.RExact] [F.Vol]

/-- Project a symmetric wall system. -/
@[implicit_reducible] def proj : SymWall R C' c where
  sys i := (W.sys i).proj F
  reindex e _ _ h := F.mapIso (W.reindex e h)
  reindex_id A h := (congrArg F.map (W.reindex_id A h)).trans (F.map_id _)
  reindex_trans e f _ _ _ he hf h :=
    (congrArg F.map (W.reindex_trans e f he hf h)).trans (F.map_comp ..)
  reindex_nat e p _ _ _ _ h h' ha :=
    (F.map_comp ..).symm.trans ((congrArg F.map (W.reindex_nat e p h h' ha)).trans (F.map_comp ..))

theorem proj_sys : (W.proj F).sys ι = (W.sys ι).proj F := rfl

theorem proj_reindex (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    (W.proj F).reindex e h = F.mapIso (W.reindex e h) := rfl

end SymWall

namespace TensorWall

variable [C.Tensor] [C'.Tensor] (F : AddFun C C') [F.Monoidal]

namespace ProjectAux

section

variable {X Y Z : C.Obj}

theorem projPair (e : X ≅ₒ Y ⊗ₒ Z) :
    (F.root X).relIso ((F.root Y).tens (F.root Z)) e ((F.mapIso e).trans (F.tensIso Y Z)) := by
  apply (AddFun.Link.relHom_iff ..).mpr
  simp only [AddFun.Link.tens, AddFun.root_iso, Iso.trans_hom, Iso.refl_hom, AddFun.mapIso_hom,
    Hom.comp_id]
  rw [show ((Iso.refl _).tens (.refl _)).hom = (F.obj Y ⊗ₒ F.obj Z).id from id_tens_id ..,
    Hom.id_comp]

theorem projUnit (e : X ≅ₒ C.unit) :
    (F.root X).relIso F.unitLink e ((F.mapIso e).trans F.unitIso) :=
  (AddFun.Link.relHom_iff ..).mpr rfl

end

-- Transport coherence equations by supplying relations for either side.
omit [C.Tensor] [C'.Tensor] in
theorem pass {X Y : C.Obj} {x y : C'.Obj} {F : AddFun C C'}
    {a b : X ⟶ₒ Y} {a' b' : x ⟶ₒ y} (e : a = b)
    {l : F.Link X x} {m : F.Link Y y}
    (ha : l.relHom m a a') (hb : l.relHom m b b') : a' = b' :=
  ha.congr_eq hb e

end ProjectAux

open ProjectAux

section

variable (W : TensorWall R C) (F : AddFun C C') [F.Monoidal] [F.RExact] [F.Vol]

/-- Project a tensor wall system. -/
@[implicit_reducible] def proj : TensorWall R C' where
  toSymWall := W.toSymWall.proj F
  unit := (F.mapIso W.unit).trans F.unitIso
  split h := (F.mapIso (W.split h)).trans (F.tensIso ..)
  split_nat p q := fun h h' ha hb => pass (W.split_nat p q h h' ha hb)
    ((projPair F _).hom.comp (F.root_rel_map _))
    (((F.root_rel_map _).tens (F.root_rel_map _)).comp (projPair F _).hom)
  split_reindex e f := fun h h' ha hb hs => pass (W.split_reindex e f h h' ha hb hs)
    ((projPair F _).hom.comp (F.root_rel_map _))
    (((F.root_rel_map _).tens (F.root_rel_map _)).comp (projPair F _).hom)
  assoc h₁ h₂ hl ht he := pass (W.assoc h₁ h₂ hl ht he)
    (((F.root _).rel_id.tens (projPair F _).hom).comp
      ((projPair F _).hom.comp (F.root_rel_map _)))
    (((F.root _).rel_assoc (F.root _) (F.root _)).hom.comp
      (((projPair F _).hom.tens (F.root _).rel_id).comp (projPair F _).hom))
  braid h h' he := pass (W.braid h h' he)
    ((projPair F _).hom.comp (F.root_rel_map _))
    (((F.root _).rel_braid (F.root _)).hom.comp (projPair F _).hom)
  unitLeft h he := pass (W.unitLeft h he)
    (F.root_rel_map _)
    ((F.root _).rel_unitLeft.hom.comp
      (((projUnit F _).hom.tens (F.root _).rel_id).comp (projPair F _).hom))
  unitRight h he := pass (W.unitRight h he)
    (F.root_rel_map _)
    ((F.root _).rel_unitRight.hom.comp
      (((F.root _).rel_id.tens (projUnit F _).hom).comp (projPair F _).hom))

theorem proj_toSymWall : (W.proj F).toSymWall = W.toSymWall.proj F := rfl

theorem proj_unit : (W.proj F).unit = (F.mapIso W.unit).trans F.unitIso := rfl

theorem proj_split {A : Herm ι R} {B : Herm κ R} {S} (h : A.block B = S) :
    (W.proj F).split h = (F.mapIso (W.split h)).trans (F.tensIso ..) := rfl

/-- Projection is linked to the original tensor system. -/
def linkProj : W.Link F (W.proj F) where
  app _ := F.root _
  rel_wall _ _ _ := F.root_rel_map _
  rel_reindex _ _ _ _ := F.root_rel_mapIso _
  rel_unit := projUnit F _
  rel_split _ := projPair F _

theorem linkProj_app (A : Herm ι R) : (W.linkProj F).app A = F.root _ := rfl

variable {W}

theorem Triangle.proj (h : W.Triangle) : (W.proj F).Triangle :=
  WallAct.TriangleAt.proj h F

/-- Marker payload projects given preservation of scalars. -/
def Mark.proj {M : MarkAlg} {K : C.Scalars Kalg} {L : C'.Scalars Kalg}
    (m : W.Mark M K) (g : F.Linear K L) : (W.proj F).Mark M L where
  act := m.act.proj F
  linear _ := (m.linear _).proj F g
  commutes _ := (m.commutes _).proj F
  cover i := fun h => (m.cover i).proj F h
  reindex_nat e a := fun h h' ha => pass (m.reindex_nat e a h h' ha)
    ((F.root_rel_map _).comp (F.root_rel_map _))
    ((F.root_rel_map _).comp (F.root_rel_map _))
  split_nat a b := fun h h' ha hb => pass (m.split_nat a b h h' ha hb)
    ((projPair F _).hom.comp (F.root_rel_map _))
    (((F.root_rel_map _).tens (F.root_rel_map _)).comp (projPair F _).hom)

theorem Mark.proj_act {M : MarkAlg} {K : C.Scalars Kalg} {L : C'.Scalars Kalg}
    (m : W.Mark M K) (g : F.Linear K L) :
    (m.proj F g).act (ι := ι) = m.act.proj F := rfl

end

namespace Link

variable {F} {W : TensorWall R C} {V : TensorWall R C'}
variable (l : W.Link F V)

include l in
theorem triangle [F.RExact] (h : W.Triangle) : V.Triangle :=
  WallAct.TriangleAt.transport h l.app l.rel_wall

theorem rel_range [F.RExact] (p : WallPos ι R) (A : Herm ι R) :
    (l.app A).relCut ((W.D p).range A) ((V.D p).range A) :=
  WallAct.rel_range l.app l.rel_wall p A

theorem rel_join {A : Herm ι R} {B : Herm κ R} {S} (h : A.block B = S) :
    ((l.app A).tens (l.app B)).relIso (l.app S) (W.join h) (V.join h) :=
  (l.rel_split h).symm

theorem rel_splitEquiv {σ : Type} [Finite σ] (e : ι ⊕ κ ≃ σ)
    {A : Herm ι R} {B : Herm κ R} {S} (h : (A.block B).reindex e = S) :
    (l.app S).relIso ((l.app A).tens (l.app B)) (W.splitEquiv e h) (V.splitEquiv e h) :=
  (l.rel_reindex e h).symm.trans (l.rel_split rfl)

/-- Transitivity along composed functors, in path order. -/
def trans {C'' : Stage} [C''.Tensor] {G : AddFun C' C''} [G.Monoidal]
    {Y : TensorWall R C''} (l : W.Link F V) (m : V.Link G Y) :
    W.Link (G.comp F) Y where
  app A := (m.app A).comp (l.app A)
  rel_wall p A B := (l.rel_wall p A B).trans (m.rel_wall p A B)
  rel_reindex e := fun h => (l.rel_reindex e h).trans_link (m.rel_reindex e h)
  rel_unit := l.rel_unit.trans_link m.rel_unit
  rel_split h := by
    rw [← AddFun.Link.tens_comp]
    exact (l.rel_split h).trans_link (m.rel_split h)

/-- Identity link. -/
def refl (W : TensorWall R C) : W.Link (AddFun.id C) W where
  app _ := .id _
  rel_wall _ _ _ := AddFun.Link.id_map _
  rel_reindex _ _ _ _ := AddFun.Link.id_map _
  rel_unit := AddFun.Link.id_map _
  rel_split _ := by rw [AddFun.Link.tens_id]; exact AddFun.Link.id_map _

end Link

end TensorWall

end OAI.NumberTheory.BSD
