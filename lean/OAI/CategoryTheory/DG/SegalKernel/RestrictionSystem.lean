import OAI.CategoryTheory.DG.AbelianModules
import OAI.CategoryTheory.DG.SegalKernel.DerivedComposition

/-!
Restriction of Segal kernels along diagram maps is compatible with evaluation on strings.
-/

/-! Restriction structure on linear kernels. We bundle on Segal roles. Comparison at frames. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open BicategoryData

namespace BicategoryData.Icon

variable {I J K : Type*} {C : BicategoryStruct I} {D : BicategoryStruct J}
  {f : I → J} {g : J → K} {F : LaxFunctor C D f}
  {M : BicategoryStruct K} {N : BicategoryStruct I}
  {U : LaxFunctor D M g} {V : LaxFunctor C N (fun i => i)}
  {R : LaxFunctor N M (fun i => g (f i))}
  (e : Icon (F.comp U) (without_expected_type V.comp R))
  (h : ∀ {i j} (x : C.hom i j), IsIso (e.app x))
  (su : U.Strong) (sv : V.Strong)

include e h su sv

lemma unit_strongAt {i : I} (G : R.StrongAt i) : IsIso (U.map (F.unit i)) := by
  have := h (C.unit i)
  have := su.unit (f i)
  have := sv.unit i
  have p := e.unit i
  rw [F.comp_unit, V.comp_unit] at p
  have q := congrArg IsIso p
  rw [isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_right_iff] at q
  exact q.mpr G.unit

lemma cmp_strongAt {i j k} (G : R.StrongAt j) (x : C.hom i j) (y : C.hom j k) :
    IsIso (U.map (F.cmp x y)) := by
  have := h x
  have := h y
  have := h (C.compose x y)
  have := su.cmp (F.obj x) (F.obj y)
  have := sv.cmp x y
  have p := e.cmp x y
  rw [F.comp_cmp, V.comp_cmp] at p
  have q := congrArg IsIso p
  rw [isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff] at q
  exact q.mpr (G.cmp (V.obj x) (V.obj y))

end BicategoryData.Icon

namespace SegalKernel

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y X' Y' : ModuleDiagram A loose}

namespace IdentityRestriction

section
variable {K : AlgebraRep A} {u : ModuleDiagram.Hom X X} (h : u = X.refl)

def rawUnit (M : ModuleRep K X) : M ⟶ (ModuleRep.pull K.cartesian_refl u).obj M := by
  cases h
  exact M.refl.verticalMap K.cartesian_refl

lemma rawUnit_weakEq (M : ModuleRep K X) : WeakEq (rawUnit h M) := by
  cases h
  intro x
  exact WeakEq.id (M.obj x)

lemma rawUnit_app (M : ModuleRep K X) (x) (a : (X.obj x).Obj) :
    HEq (((rawUnit h M).component x).app a) (𝟙 ((M.obj x).C a)) := by
  cases h
  exact HEq.rfl

lemma rawUnit_naturality {M N : ModuleRep K X} (f : M ⟶ N) :
    f ≫ rawUnit h N = rawUnit h M ≫ (ModuleRep.pull K.cartesian_refl u).map f := by
  cases h
  rfl

lemma naturality {M N : ModuleRep K X} (f : DerivedHom M N) :
    f ≫ ho (rawUnit h N) =
      ho (rawUnit h M) ≫ (ModuleRep.pull_homotopical K.cartesian_refl u).map f := by
  refine Ho.naturality (𝟭 _) (ModuleRep.pull_homotopical K.cartesian_refl u).lift
    (fun M => ho (rawUnit h M)) ?_ f
  intro _ _ g
  change ho g ≫ _ = _ ≫ (ModuleRep.pull_homotopical K.cartesian_refl u).map (ho g)
  rw [Homotopical.map_ho, ← ho_comp, ← ho_comp, rawUnit_naturality]

def componentIso (M : SegalRep K X) : M ≅ (SegalRep.pull K.cartesian_refl u).obj M :=
  ObjectProperty.isoMk _ (rawUnit_weakEq h M.raw).isoHo

def identityNatIso (K : AlgebraRep A) : 𝟭 _ ≅ SegalRep.pull K.cartesian_refl u :=
  NatIso.ofComponents (componentIso h)
    (fun f => ObjectProperty.hom_ext _ (naturality h f.hom))

end

lemma refl_both (X Y : ModuleDiagram A loose) :
    X.refl.both Y.refl = (ProductDiagram X Y).refl :=
  ModuleDiagram.Map.ext (funext fun x => MonoidalCategory.id_tensorHom_id (X.obj x)
    (DGCat.opp.obj (Y.obj x)))

def idIso (X Y : ModuleDiagram A loose) : 𝟭 _ ≅ restrict X.refl Y.refl :=
  identityNatIso (refl_both X Y) A.diagonal

end IdentityRestriction

lemma isIso_of_bimoduleAt {P Q : SegalKernel X Y} (f : P ⟶ Q)
    (h : ∀ v : V, IsIso (mapBimodule f (.one v))) : IsIso f := by
  apply SegalRep.isIso_of_atVertex
  intro v
  rw [← isIso_iff_of_reflects_iso _ (Kernel.derivedEquivalence (X.atVertex v)
        (Y.atVertex v)).functor]
  exact h v

lemma isIso_of_evalLax {X Y : SegalDiagram A loose}
    {P Q : (bicategory A loose).hom X Y} (f : P ⟶ Q)
    (h : ∀ v : V, IsIso ((evalLax A loose (.one v)).map f)) : IsIso f :=
  isIso_of_bimoduleAt f h

abbrev DiagramHom (X Y : SegalDiagram A loose) : Type _ := ModuleDiagram.Hom X.1 Y.1

namespace RestrictionSystem

abbrev DiagramArrows (A : AlgebraDiagram V DG.DGCat) (loose : Bool) :=
  BicategoryData.VerticalArrow (DiagramHom (A := A) (loose := loose))

variable (A) (loose : Bool)

abbrev srcObj (i : DiagramArrows A loose) := i.src.val

abbrev tgtObj (i : DiagramArrows A loose) := i.tgt.val

abbrev arrow (i : DiagramArrows A loose) :
    ModuleDiagram.Hom (srcObj A loose i) (tgtObj A loose i) :=
  i.arrow

abbrev LaxRestriction :=
  LaxFunctor ((derivedBicategory A loose).reindex (tgtObj A loose)) (derivedBicategory A loose)
      (srcObj A loose)

def derivedRestriction :
    LaxRestriction A loose :=
  (monadMapId (diagonalMonad A)).derive (arrow A loose)

abbrev targetBicategory := (bicategory A loose).reindex (fun i : DiagramArrows A loose => i.tgt)

abbrev toDerived {i j : DiagramArrows A loose} (P : (targetBicategory A loose).hom i j) :
    ((derivedBicategory A loose).reindex (tgtObj A loose)).hom i j :=
  SegalKernel.toDerived P

def restrictObj {i j : DiagramArrows A loose} (P : (targetBicategory A loose).hom i j) :
    SegalKernel (srcObj A loose i) (srcObj A loose j) :=
  ⟨(derivedRestriction A loose).obj (RestrictionSystem.toDerived A loose P),
    ((restrict i.arrow j.arrow).obj P).property⟩

abbrev toDerivedMap {i j : DiagramArrows A loose} {P Q : (targetBicategory A loose).hom i j}
    (f : P ⟶ Q) :
    RestrictionSystem.toDerived A loose P ⟶ RestrictionSystem.toDerived A loose Q :=
  SegalKernel.toDerivedMap f

def PreservesSegal (whole : LaxRestriction A loose) : Prop :=
  ∀ {i j : DiagramArrows A loose} (P : (targetBicategory A loose).hom i j),
      ModuleRep.segalObjects A.diagonal (ProductDiagram i.src.1 j.src.1)
        (whole.obj (RestrictionSystem.toDerived A loose P))

def restrictToSegal (whole : LaxRestriction A loose)
    (h : PreservesSegal A loose whole) :
    LaxFunctor (targetBicategory A loose) (bicategory A loose) (fun i :
        DiagramArrows A loose => i.src) where
  obj P := ⟨_, h P⟩
  map f := ⟨whole.map (RestrictionSystem.toDerivedMap A loose f)⟩
  map_id P := extMap (whole.map_id (RestrictionSystem.toDerived A loose P))
  map_comp f g := extMap (whole.map_comp (RestrictionSystem.toDerivedMap A loose f) (RestrictionSystem.toDerivedMap A loose g))
  unit i := ⟨whole.unit i⟩
  cmp P Q := ⟨whole.cmp (RestrictionSystem.toDerived A loose P) (RestrictionSystem.toDerived A loose Q)⟩
  naturality f g := extMap (whole.naturality (RestrictionSystem.toDerivedMap A loose f) (RestrictionSystem.toDerivedMap A loose g))
  assoc P Q R := extMap (whole.assoc (RestrictionSystem.toDerived A loose P) (RestrictionSystem.toDerived A loose Q) (RestrictionSystem.toDerived A loose R))
  left P := extMap (whole.left (RestrictionSystem.toDerived A loose P))
  right P := extMap (whole.right (RestrictionSystem.toDerived A loose P))

def segalRestriction :=
  restrictToSegal A loose (derivedRestriction A loose) (fun P => (restrictObj A loose P).property)

variable (x : VertexString V)

abbrev evalTarget :=
  MonadMap.derivedEval (diagonalMonad A) (tgtObj A loose) x

abbrev restrictFiber :=
  MonadMap.restrict (arrow A loose) x

def evalIcon :
    Icon ((derivedRestriction A loose).comp ((diagonalMonad A).derivedEval loose x))
      (without_expected_type (evalTarget A loose x).comp (restrictFiber A loose x)) :=
  (monadMapId (diagonalMonad A)).icon (arrow A loose) x

lemma evalIcon_iso {i j : DiagramArrows A loose}
    (P : ((derivedBicategory A loose).reindex (tgtObj A loose)).hom i j) :
    IsIso ((evalIcon A loose x).app P) :=
  (monadMapId (diagonalMonad A)).icon_iso (arrow A loose) x (i := i) (k := j) P

abbrev evalSegalTarget :
    LaxFunctor (targetBicategory A loose) (MonadMap.EvaluationTarget (tgtObj A loose) x)
      (fun i : DiagramArrows A loose => i) :=
  ((evalLax A loose x).reindex (fun i : DiagramArrows A loose => i.tgt)).changeTarget
    (r := fun i : DiagramArrows A loose => (tgtObj A loose i).obj x)
    (fun i => i)

lemma strong : (evalSegalTarget A loose x).Strong where
  unit i := (evalLax_strong A loose x).unit i.tgt
  cmp {i j k} := (evalLax_strong A loose x).cmp (i := i.tgt) (j := j.tgt) (k := k.tgt)

def restrictIcon (whole : LaxRestriction A loose)
    (h : PreservesSegal A loose whole)
    (e : Icon (whole.comp ((diagonalMonad A).derivedEval loose x))
      (without_expected_type (evalTarget A loose x).comp (restrictFiber A loose x))) :
    Icon ((restrictToSegal A loose whole (@h)).comp (evalLax A loose x))
      (without_expected_type (evalSegalTarget A loose x).comp (restrictFiber A loose x)) where
  app P := e.app (RestrictionSystem.toDerived A loose P)
  naturality f := e.naturality (RestrictionSystem.toDerivedMap A loose f)
  unit i := e.unit i
  cmp P Q := e.cmp (RestrictionSystem.toDerived A loose P) (RestrictionSystem.toDerived A loose Q)

def segalEvalIcon :
    Icon ((segalRestriction A loose).comp (evalLax A loose x))
      (without_expected_type (evalSegalTarget A loose x).comp (restrictFiber A loose x)) :=
  restrictIcon A loose x (derivedRestriction A loose) (fun P => (restrictObj A loose P).property)
    (evalIcon A loose x)

lemma segalEvalIcon_iso {i j : DiagramArrows A loose} (P : (targetBicategory A loose).hom i j) :
    IsIso ((segalEvalIcon A loose x).app P) :=
  evalIcon_iso A loose x (RestrictionSystem.toDerived A loose P)

abbrev verticalArrowAt (i : DiagramArrows A loose) :
    BicategoryData.VerticalArrow (fun X Y : DG.DGCat => X ⟶ Y) :=
  BicategoryData.verticalArrow (V := fun X Y : DG.DGCat => X ⟶ Y) ((arrow A loose i).app x)

lemma restrictFiber_strongAt (j : DiagramArrows A loose)
    (h : DGCat.MoritaEquivalence ((arrow A loose j).app x)) :
    (restrictFiber A loose x).StrongAt j where
  unit := (MoritaObj.strongAt h).unit
  cmp {i k} := (MoritaObj.strongAt h).cmp (i := verticalArrowAt A loose x i) (k := verticalArrowAt A loose x k)

lemma strongAt (j : DiagramArrows A loose)
    (h : ∀ v : V, DGCat.MoritaEquivalence ((arrow A loose j).app (.one v))) :
    (segalRestriction A loose).StrongAt j := by
  constructor
  · refine isIso_of_evalLax _ fun v => ?_
    exact (segalEvalIcon A loose (.one v)).unit_strongAt (segalEvalIcon_iso A loose _)
      (evalLax_strong A loose _) (strong A loose _) (restrictFiber_strongAt A loose _ j (h v))
  · intro i k P Q
    refine isIso_of_evalLax _ fun v => ?_
    exact (segalEvalIcon A loose (.one v)).cmp_strongAt (segalEvalIcon_iso A loose _)
      (evalLax_strong A loose _) (strong A loose _) (restrictFiber_strongAt A loose _ j (h v))
      P Q

end RestrictionSystem

def restrictions (A : AlgebraDiagram V DG.DGCat) (loose : Bool := true) :
    BicategoryData.RestrictionSystem (bicategory A loose) DiagramHom where
  id X := X.1.refl
  lax := RestrictionSystem.segalRestriction A loose
  strongAt X := RestrictionSystem.strongAt A loose _ (fun v => WeakEq.id (X.1.atVertex v))
  idResIso X Y := IdentityRestriction.idIso X.1 Y.1

section

variable {S T M S' T' M' : SegalDiagram A loose}

abbrev postArrow (f : DiagramHom S S') : RestrictionSystem.DiagramArrows A loose :=
  BicategoryData.verticalArrow (V := DiagramHom) f

open RestrictionSystem

variable (x : VertexString V)

abbrev evalHom (f : DiagramHom S S') : S.1.obj x ⟶ S'.1.obj x := f.app x

/-- Comparison at a frame. -/
def restrictionCmp (f : DiagramHom S S') (g : DiagramHom T T') (P : SegalKernel S'.1 T'.1) :
    (evalLax A loose x).obj (i := S) (j := T) (((restrictions A loose).res f g).obj P) ⟶
      (MoritaObj.restrictions.res (evalHom x f) (evalHom x g)).obj ((evalLax A loose x).obj
          (i := S') (j := T') P) :=
  (segalEvalIcon A loose x).app (i := postArrow f) (j := postArrow g) P

end

open RestrictionSystem

def evalTransfer (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :
    RestrictionSystem.RestrictionComparison (restrictions A loose) MoritaObj.restrictions
      (evalLax A loose x) (evalHom x) where
  app := restrictionCmp x
  iso f g P := segalEvalIcon_iso A loose x (i := postArrow f) (j := postArrow g) P
  naturality f g _ _ a :=
    (segalEvalIcon A loose x).naturality (i := postArrow f) (j := postArrow g) a
  unit f := by
    rewrite [← Category.assoc]
    exact (segalEvalIcon A loose x).unit (postArrow f)
  cmp f g h P Q := by
    rewrite [← Category.assoc]
    exact (segalEvalIcon A loose x).cmp
      (i := postArrow f) (j := postArrow g) (k := postArrow h) P Q

end SegalKernel

end

end OAI.CategoryTheory.DG
