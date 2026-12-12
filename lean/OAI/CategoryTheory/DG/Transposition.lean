import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DiagonalComparison
import OAI.CategoryTheory.DG.VertexRegrading

/-!
Transposition compares representations of a glued DG category with linear kernels via vertex
evaluation and diagonal comparison.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

namespace SegalRep

universe v u

variable {V W : Type} {j : V → W} {loose : Bool}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {a : AlgebraDiagram.Map j A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
  {c : AlgebraRep.Map a K L} {x : ModuleDiagram.Map a X Y}
  {C : Type u} [Category.{v} C]
  {M : C ⥤ SegalRep K X} {N : C ⥤ SegalRep L Y}

/-- A natural passage that is an isomorphism at bare entries. -/
structure VertexIsoMap (c : AlgebraRep.Map a K L) (x : ModuleDiagram.Map a X Y)
    (M : C ⥤ SegalRep K X) (N : C ⥤ SegalRep L Y) extends NaturalMap c x M N where
  vertexIso (t : C) (p : V) : IsIso ((cell t).atVertex p)

def VertexIsoMap.showAtVertex (w : VertexIsoMap c x M N) (p : V) :
    M ⋙ atVertex K X p ≅ N ⋙ atVertex L Y (j p) ⋙ (DGModule.derivedRestrict
        (x.atVertex p)).functor :=
  NatIso.ofComponents
    (fun t =>
      have := w.vertexIso t p
      asIso ((w.cell t).atVertex p))
    (fun i => (w.atVertex p).naturality i)

section

variable {K' K'' : AlgebraRep A} {N : C ⥤ SegalRep K' X} {f : K ⟶ K'}

def VertexIsoMap.showHere (w : VertexIsoMap f X.refl M N) (p : V) :
    M ⋙ atVertex K X p ≅ N ⋙ atVertex K' X p :=
  NatIso.ofComponents
    (fun t =>
      have := w.vertexIso t p
      asIso ((w.cell t).atVertex p))
    (by
      intro t t' i
      refine ((w.atVertex p).naturality i).trans ?_
      exact congrArg ((w.cell t).atVertex p ≫ ·)
        (DGModule.derivedRestrict_id ((N ⋙ atVertex K' X p).map i)))

end

variable {D : Type 1} [Category.{1} D] {K' : AlgebraRep A}

def LiftsZigzag (r : WeakZigzag K K') (M : D ⥤ SegalRep K X) (N : D ⥤ SegalRep K' X) : Type 1 :=
  WeakZigzag.rec (motive := fun L _ => (D ⥤ SegalRep L X) → Type 1)
    (fun N => M ≅ N)
    (fun {_ _ f} _ _ T N => Σ P, T P × VertexIsoMap f X.refl P N)
    (fun {_ _ f} _ _ T N => Σ P, T P × VertexIsoMap f X.refl N P)
    r N

variable {r : WeakZigzag K K'} {M : D ⥤ SegalRep K X} {N : D ⥤ SegalRep K' X}

/-- The bare isomorphism read on a trail. -/
def LiftsZigzag.showAtVertex (t : LiftsZigzag r M N) (p : V) :
    M ⋙ atVertex K X p ≅ N ⋙ atVertex K' X p :=
  WeakZigzag.rec
    (motive := fun L s => ∀ P : D ⥤ SegalRep L X, LiftsZigzag s M P →
      (M ⋙ atVertex K X p ≅ P ⋙ atVertex L X p))
    (fun _ t => Functor.isoWhiskerRight t _)
    (fun _ _ ih _ t => ih t.1 t.2.1 ≪≫ t.2.2.showHere p)
    (fun _ _ ih _ t => ih t.1 t.2.1 ≪≫ (t.2.2.showHere p).symm)
    r N t

end SegalRep

section

namespace DGModule

variable {A B : DG.DGCat} {M M' : DGModule A} {N N' : DGModule B}
  {s t : ℤ} {a : A ⟶ B}

def derivedShiftQ (s : ℤ) : HoAction (shiftQ (A := A) s) :=
  (homotopical_shiftQ A s).hoAction

lemma derivedShiftQ_ho (s : ℤ) (f : M ⟶ M') :
    derivedShiftQ s (ho f) = ho (shiftQMap rfl f) :=
  (homotopical_shiftQ A s).map_ho f

def shiftQDerivedOver (g : s = t) (f : DerivedHom M (restrict a N)) :
    DerivedHom (M.shiftQ s) (restrict a (N.shiftQ t)) :=
  g ▸ derivedShiftQ s f

lemma shiftQDerivedOver_ho (g : s = t) (f : M ⟶ restrict a N) :
    shiftQDerivedOver g (ho f) = ho (shiftQOver g f) := by
  subst t
  exact derivedShiftQ_ho s f

lemma shiftQDerivedOver_pre (g : s = t) (i : DerivedHom M M') (f : DerivedHom M' (restrict a N)) :
    shiftQDerivedOver g (i ≫ f) = derivedShiftQ s i ≫ shiftQDerivedOver g f := by
  subst t
  exact (derivedShiftQ s).comp i f

instance shiftQDerivedOver_iso (g : s = t) (f : DerivedHom M (restrict a N)) [IsIso f] :
    IsIso (shiftQDerivedOver g f) := by
  subst t
  exact (derivedShiftQ s).functor.map_isIso f

end DGModule

/-! ## Starting functor -/

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'} {z : Z ⟶ Z'}
  {e : V → ℤ} {e' : W → ℤ}
  {C : ModuleCocone K F Z} {C' : ModuleCocone K' F' Z'}

namespace ModuleCocone

open DGModule

def shiftedRestriction (C : ModuleCocone K F Z) (e : V → ℤ) (p : V) :
    Ho (DGModule Z) ⥤ Ho (DGModule (F.atVertex p)) :=
  (derivedRestrict (C.leg p)).functor ⋙ (derivedShiftQ (e p)).functor

def twistedEvalIso (C : ModuleCocone K F Z) (e : V → ℤ) (p : V) (E : DGModule Z) :
    ((C.raw.obj E).twist e).atVertex p ≅ (restrict (C.leg p) E).shiftQ (e p) :=
  (shiftQFunctor _ (e p)).mapIso (C.evalIsoApp p E)

namespace LiftsToSegalRep

def twistedLift (h : C.LiftsToSegalRep) (e : V → ℤ) :
    Ho (DGModule Z) ⥤ SegalRep (K.twist e) F :=
  h.lift ⋙ SegalRep.twist K F e

def twistedLiftD (h : C.LiftsToSegalRep) (e : V → ℤ) : HoAction (fun E => (C.raw.obj E).twist e) :=
  h.homotopical.hoAction.trans (ModuleRep.twisting_homotopical K F e).hoAction

lemma twistedLiftD_ho (h : C.LiftsToSegalRep) (e : V → ℤ) {D E : DGModule Z} (i : D ⟶ E) :
    h.twistedLiftD e (ho i) = ho ((ModuleRep.twisting K F e).map (C.raw.map i)) := by
  change (ModuleRep.twisting_homotopical K F e).map (h.homotopical.map (ho i)) = _
  rw [h.homotopical.map_ho, Homotopical.map_ho]

def twistedLiftShow (h : C.LiftsToSegalRep) (e : V → ℤ) (p : V) :
    h.twistedLift e ⋙ SegalRep.atVertex (K.twist e) F p ≅ C.shiftedRestriction e p :=
  NatIso.ofComponents
    (fun E => (localizationFunctor _).mapIso (C.twistedEvalIso e p E.obj))
    (by
      intro D E i
      refine Ho.naturality (h.twistedLift e ⋙ SegalRep.atVertex (K.twist e) F p)
        (C.shiftedRestriction e p)
        (fun M => ho (C.twistedEvalIso e p M).hom) ?_ i
      intro M N j
      change ModuleRep.derivedEval _ _ (one p) (h.twistedLiftD e (ho j)) ≫ ho _ =
        ho _ ≫ derivedShiftQ (e p) (derivedRestrict (C.leg p) (ho j))
      rw [twistedLiftD_ho, ModuleRep.derivedEval_ho, derivedRestrict_ho, derivedShiftQ_ho,
          ← ho_comp, ← ho_comp]
      exact congrArg ho (congrArg (shiftQMap (rfl (a := e p)))
        ((C.evalIso p).hom.naturality j)))

end LiftsToSegalRep

variable (d : Change c f z C C') (g : ∀ p, e p = e' (j p))

namespace Change

/-- Read a cell at a bare entry, across a change. -/
def restrictionMap {D : DGModule Z} {E : DGModule Z'} (i : DerivedHom D (restrict z E)) (p : V) :
    DerivedHom ((restrict (C.leg p) D).shiftQ (e p))
      (restrict (f.atVertex p) ((restrict (C'.leg (j p)) E).shiftQ (e' (j p)))) :=
  shiftQDerivedOver (g p) (square (d.leg p) i)

variable {D D' : DGModule Z} {E E' : DGModule Z'}

lemma restrictionMap_pre (m : DerivedHom D D') (i : DerivedHom D' (restrict z E)) (p : V) :
    d.restrictionMap g (m ≫ i) p = (C.shiftedRestriction e p).map m ≫ d.restrictionMap g i p := by
  unfold restrictionMap
  rw [square_pre, shiftQDerivedOver_pre]
  rfl

instance restrictionMap_iso (i : DerivedHom D (restrict z E)) [IsIso i] (p : V) :
    IsIso (d.restrictionMap g i p) := by
  unfold restrictionMap
  have : IsIso (derivedRestrict (C.leg p) i) := (derivedRestrict (C.leg p)).functor.map_isIso i
  have : IsIso (square (d.leg p) i) := by unfold square; infer_instance
  exact shiftQDerivedOver_iso _ _

def twistApp (E : DGModule Z') :
    ModuleRep.Map (c.twist g) f ((C.raw.obj (restrict z E)).twist e)
      ((C'.raw.obj E).twist e') :=
  (d.app E).twist g

lemma twistApp_square (E : DGModule Z') (p : V) :
    ho ((d.twistApp g E).atVertex p) ≫
      derivedRestrict (f.atVertex p) (ho (C'.twistedEvalIso e' (j p) E).hom) =
    ho (C.twistedEvalIso e p _).hom ≫ d.restrictionMap g (𝟙 (Ho.of (restrict z E))) p := by
  unfold restrictionMap square

  rw [HoAction.id, id_comp, derivedCast, shiftQDerivedOver_ho, derivedRestrict_ho, ← ho_comp,
      ← ho_comp]
  exact congrArg ho (congrArg (shiftQOver (p := f.atVertex p) (g p)) (d.atVertex p E))

lemma twistApp_natural (k : E ⟶ E') :
    ((ModuleRep.twisting K F e).map (C.raw.map ((pull z).map k))).comp
      (d.twistApp g E') =
    (d.twistApp g E).comp ((ModuleRep.twisting K' F' e').map (C'.raw.map k)) := by
  apply ModuleRep.Map.ext
  funext x
  exact congrArg (shiftQOver (g x.initial))
    (congrArg (fun s => ModuleRep.Map.app s x) (d.natural k))

variable (h : C.LiftsToSegalRep) (h' : C'.LiftsToSegalRep)

/-- Starting square. -/
def twistedLiftNaturalMap :
    SegalRep.NaturalMap (c.twist g) f
      ((derivedRestrict z).functor ⋙ h.twistedLift e) (h'.twistedLift e') where
  cell E := (d.twistApp g E.obj).toDerived
  natural i := by
    refine ModuleRep.DerivedMap.natural ((derivedRestrict z).trans (h.twistedLiftD e))
      (h'.twistedLiftD e')
      (fun M => (d.twistApp g M).toDerived) ?_ i
    intro M N k
    rw [HoAction.trans_apply, derivedRestrict_ho, h'.twistedLiftD_ho, h.twistedLiftD_ho,
      ModuleRep.Map.derivedMap_after, ModuleRep.Map.derivedMap_before]
    exact congrArg ModuleRep.Map.toDerived (d.twistApp_natural g k).symm

lemma twistedLiftNaturalMap_square (E : DGModule Z') (p : V) :
    ((d.twistedLiftNaturalMap g h h').cell (.of E)).atVertex p ≫
      derivedRestrict (f.atVertex p) ((h'.twistedLiftShow e' (j p)).hom.app (.of E)) =
    (h.twistedLiftShow e p).hom.app (.of (restrict z E)) ≫
      d.restrictionMap g (𝟙 (Ho.of (restrict z E))) p := by
  change (d.twistApp g E).toDerived.app (one p) ≫ _ = _
  rw [ModuleRep.Map.derivedMap_app]
  exact d.twistApp_square g E p

end Change
end ModuleCocone
end

open DGModule

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'} {z : Z ⟶ Z'}
  {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram W DG.DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
  {a : AlgebraDiagram.Map j A A'}
  {x : ModuleDiagram.Map a X X'} {y : ModuleDiagram.Map a Y Y'}
  {e : V → ℤ} {e' : W → ℤ}

/-- Input for linear transposition. -/
structure Transposition (K : AlgebraRep B) (F : ModuleDiagram B) (Z : DG.DGCat)
    (e : V → ℤ) (X Y : ModuleDiagram A) where
  cocone : ModuleCocone K F Z
  diagonalComparison : DiagonalComparison (K.twist e) A
  split : ModuleDiagram.Map diagonalComparison.pair F (Y.tensor X.op)

namespace Transposition

variable {S : Transposition K F Z e X Y} {S' : Transposition K' F' Z' e' X' Y'}

/-- Change of all data for linear transposition. -/
structure Change (z : Z ⟶ Z') (x : ModuleDiagram.Map a X X') (y : ModuleDiagram.Map a Y Y')
    (S : Transposition K F Z e X Y) (S' : Transposition K' F' Z' e' X' Y') where
  algebraMap : AlgebraDiagram.Map j B B'
  repMap : AlgebraRep.Map algebraMap K K'
  moduleMap : ModuleDiagram.Map algebraMap F F'
  cocone : ModuleCocone.Change repMap moduleMap z S.cocone S'.cocone
  preservesShift (p : V) : e p = e' (j p)

  matched : S.diagonalComparison.Compatible S'.diagonalComparison (repMap.twist preservesShift) a
  split : (S.split.comp (y.tensor x.op)).Agree (moduleMap.comp S'.split)

/-- Hypotheses under which the equivalence will hold. -/
structure Hypotheses (S : Transposition K F Z e X Y) : Prop where
  equivalence : S.cocone.IsDerivedEquivalence
  repSegal : K.Segal
  moduleSegal : F.Segal
  algebraSegal : A.Segal
  left : X.Segal
  right : Y.Segal
  split : S.split.Weak

/-- What one sees on restriction to F, on both sides of the transposition equivalence. -/
abbrev restrictKernel (S : Transposition K F Z e X Y) (p : V) :
    SegalKernel Y X ⥤ Ho (DGModule (F.atVertex p)) :=
  SegalKernel.bare Y X p ⋙ (derivedRestrict (S.split.atVertex p)).functor

abbrev shiftedRestriction (S : Transposition K F Z e X Y) (p : V) :
    Ho (DGModule Z) ⥤ Ho (DGModule (F.atVertex p)) :=
  S.cocone.shiftedRestriction e p

/-- Record of a route through the zigzag to the endpoint functor. -/
structure Factorization (S : Transposition K F Z e X Y)
    (theta : Ho (DGModule Z) ⥤ SegalKernel Y X) where
  valid : S.cocone.LiftsToSegalRep
  restrictedFunctor : Ho (DGModule Z) ⥤ SegalRep S.diagonalComparison.restrictedDiagonal F
  liftsZigzag : SegalRep.LiftsZigzag S.diagonalComparison.path (valid.twistedLift e) restrictedFunctor
  finish : SegalRep.VertexIsoMap S.diagonalComparison.restrictionMap S.split restrictedFunctor theta

def Factorization.evalIso {theta : Ho (DGModule Z) ⥤ SegalKernel Y X}
    (r : S.Factorization theta) (p : V) :
    theta ⋙ S.restrictKernel p ≅ S.shiftedRestriction p :=
  (r.finish.showAtVertex p).symm ≪≫
    (r.liftsZigzag.showAtVertex p).symm ≪≫ r.valid.twistedLiftShow e p

structure EquivalenceData (S : Transposition K F Z e X Y) where
  hypotheses : S.Hypotheses
  theta : Ho (DGModule Z) ⥤ SegalKernel Y X
  equivalence : theta.IsEquivalence
  evalIso (p : V) : theta ⋙ S.restrictKernel p ≅ S.shiftedRestriction p
  realizes : ∃ r : S.Factorization theta, evalIso = r.evalIso

attribute [instance] EquivalenceData.equivalence

def EquivalenceData.beta (t : S.EquivalenceData) (p : V) (E : DGModule Z) :
    Ho.of (restrict (S.split.atVertex p)
      ((SegalRep.raw (t.theta.obj (.of E))).atVertex p)) ≅
    Ho.of ((restrict (S.cocone.leg p) E).shiftQ (e p)) :=
  (t.evalIso p).app (.of E)

/-! ## Translation across a change -/

namespace Change

theorem split_square (d : Change z x y S S') (p) :
    CommSq (S.split.atVertex p) (d.moduleMap.atVertex p) ((y.tensor x.op).atVertex p)
      (S'.split.atVertex (j p)) :=
  ⟨d.split (one p)⟩

def atRestrictKernel (d : Change z x y S S') {P : SegalKernel Y X} {P' : SegalKernel Y' X'}
    (a : SegalKernel.MapOver y x P P') (p : V) :
    (S.restrictKernel p).obj P ⟶
      (derivedRestrict (d.moduleMap.atVertex p)).functor.obj ((S'.restrictKernel (j p)).obj P') :=
  square (d.split_square p) (a.atVertex p)

/-- Read on the evaluation side as well. -/
def atShiftedRestriction (d : Change z x y S S') {D : DGModule Z} {E : DGModule Z'}
    (i : DerivedHom D (restrict z E)) (p : V) :
    (S.shiftedRestriction p).obj (.of D) ⟶
      (derivedRestrict (d.moduleMap.atVertex p)).functor.obj ((S'.shiftedRestriction (j p)).obj
          (.of E)) :=
  d.cocone.restrictionMap d.preservesShift i p

end Change

structure ChangeEquiv (d : Change z x y S S') (t : S.EquivalenceData)
    (t' : S'.EquivalenceData) where
  cells {D : DGModule Z} {E : DGModule Z'} :
    DerivedHom D (restrict z E) ≃
      SegalKernel.MapOver y x (t.theta.obj (.of D)) (t'.theta.obj (.of E))
  pre {D D' : DGModule Z} {E : DGModule Z'}
      (k : DerivedHom D D') (i : DerivedHom D' (restrict z E)) :
    cells (k ≫ i) = (cells i).before (t.theta.map k).hom
  post {D : DGModule Z} {E E' : DGModule Z'}
      (i : DerivedHom D (restrict z E)) (k : DerivedHom E E') :
    cells (i ≫ derivedRestrict z k) = (cells i).after (t'.theta.map k).hom
  beta {D : DGModule Z} {E : DGModule Z'}
      (i : DerivedHom D (restrict z E)) (p : V) :
    (t.beta p D).hom ≫ d.atShiftedRestriction i p =
      d.atRestrictKernel (cells i) p ≫ derivedRestrict (d.moduleMap.atVertex p) (t'.beta (j p) E).hom

end Transposition

open Transposition

/-- Statement of the equivalence and its compatibility with change. -/
class HasTransposition : Prop where
  equivalence {V : Type} {A B : AlgebraDiagram V DG.DGCat}
      {K : AlgebraRep B} {F : ModuleDiagram B} {Z : DG.DGCat}
      {e : V → ℤ} {X Y : ModuleDiagram A}
      {S : Transposition K F Z e X Y} :
    S.Hypotheses → Nonempty S.EquivalenceData
  changeEquiv {V W : Type} {j : V → W}
      {A B : AlgebraDiagram V DG.DGCat} {A' B' : AlgebraDiagram W DG.DGCat}
      {K : AlgebraRep B} {K' : AlgebraRep B'} {F : ModuleDiagram B} {F' : ModuleDiagram B'}
      {Z Z' : DG.DGCat} {e : V → ℤ} {e' : W → ℤ}
      {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
      {a : AlgebraDiagram.Map j A A'}
      {x : ModuleDiagram.Map a X X'} {y : ModuleDiagram.Map a Y Y'} {z : Z ⟶ Z'}
      {S : Transposition K F Z e X Y} {S' : Transposition K' F' Z' e' X' Y'}
      (d : Change z x y S S') (t : S.EquivalenceData) (t' : S'.EquivalenceData) :
    Nonempty (ChangeEquiv d t t')

namespace Transposition

variable [HasTransposition]
  {S : Transposition K F Z e X Y} {S' : Transposition K' F' Z' e' X' Y'}

def Hypotheses.equivalenceData (h : S.Hypotheses) : S.EquivalenceData :=
  Classical.choice (HasTransposition.equivalence h)

def Change.changeEquiv (d : Change z x y S S') (t : S.EquivalenceData) (t' : S'.EquivalenceData) :
    ChangeEquiv d t t' :=
  Classical.choice (HasTransposition.changeEquiv d t t')

end Transposition

end

end OAI.CategoryTheory.DG
