import OAI.CategoryTheory.DG.BarTotalization
import OAI.CategoryTheory.DG.KernelPairings.BaseChange

/-!
Pointwise flat resolutions derive kernel composition and its evaluation on each string.
-/

namespace OAI.CategoryTheory.DG.SegalKernel

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open BicategoryData

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y Z : ModuleDiagram A loose}

namespace PointwiseResolution

structure Data (K : AlgebraRep A) (X : ModuleDiagram A loose) where
  R : ModuleRep K X ⥤ ModuleRep K X
  eps : R ⟶ 𝟭 _
  weakEq (M) : WeakEq (eps.app M)
  projCof (M x) : DGModule.ProjectivelyCofibrant ((R.obj M).obj x)

def ofBarResolution (K : AlgebraRep A) (X : ModuleDiagram A loose) (r : BarResolution.Resolution) :
    Data K X where
  R := ModuleRep.resolutionFun K X r
  eps := ModuleRep.resolutionFunAugmentation K X r
  weakEq M := ModuleRep.weakEq_augmentation r M
  projCof := ModuleRep.hp_resolve r

private opaque canonical (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    { p : Data K X // p = ofBarResolution K X BarResolution.resolution } :=
  ⟨_, rfl⟩

def resolution (K : AlgebraRep A) (X : ModuleDiagram A loose) : Data K X := (canonical K X).1

end PointwiseResolution

variable {K : AlgebraRep (EnvelopingDiagram A)}

def PointwiseFlat (P : KernelFamily K X Y) : Prop := ∀ x, (kernelAt P x).Flat

namespace KernelMonad

variable (C : KernelMonad A)

def resolution (loose : Bool) : Resolution (C.underived loose) where
  Admissible := PointwiseFlat
  admissible_unit X x := Kernel.flat_diagonal (X.obj x)
  admissible_compose h k x := (h x).compose (k x)
  map_weakEq h h' k k' wf wg x :=
    Kernel.resolution.map_weakEq (h x) (h' x) (k x) (k' x) (wf x) (wg x)
  R := (PointwiseResolution.resolution _ _).R
  eps := (PointwiseResolution.resolution _ _).eps
  admissible_R M x := DGModule.ProjectivelyCofibrant.flat ((PointwiseResolution.resolution _ _).projCof M x)
  eps_weakEq := (PointwiseResolution.resolution _ _).weakEq

def derived (loose : Bool) : BicategoryData (ModuleDiagram A loose) :=
  (C.resolution loose).derive

end KernelMonad

abbrev DerivedFamily (K : AlgebraRep (EnvelopingDiagram A)) (X Y : ModuleDiagram A loose) :=
  Ho (KernelFamily K X Y)

abbrev derivedKernelAt (P : DerivedFamily K X Y) (x : VertexString V) :
    Kernel (X.obj x) (Y.obj x) :=
  kernelAt P.obj x

def derivedComponent {P Q : DerivedFamily K X Y} (f : P ⟶ Q) (x : VertexString V) :
    DerivedHom (derivedKernelAt P x) (derivedKernelAt Q x) :=
  (ModuleRep.ev_homotopical K (ProductDiagram X Y) x).map f

def evalDerived (K : AlgebraRep (EnvelopingDiagram A)) (X Y : ModuleDiagram A loose)
    (x : VertexString V) :
    DerivedFamily K X Y ⥤ Ho (MoritaObj.bimodules (X.obj x) (Y.obj x)) :=
  (ModuleRep.ev_homotopical K (ProductDiagram X Y) x).lift ⋙
    (Kernel.toBimodules_homotopical (X.obj x) (Y.obj x)).lift

lemma derivedComponent_ho {P Q : KernelFamily K X Y} (f : P ⟶ Q) (x : VertexString V) :
    derivedComponent (ho f) x = ho (component f x) :=
  (ModuleRep.ev_homotopical K (ProductDiagram X Y) x).map_ho f

lemma evalDerived_ho {P Q : KernelFamily K X Y} (f : P ⟶ Q) (x : VertexString V) :
    (evalDerived K X Y x).map (ho f) = ho (Kernel.bimoduleMap (component f x)) := by
  change (Kernel.toBimodules_homotopical _ _).map (derivedComponent (ho f) x) = _
  rw [derivedComponent_ho]
  exact (Kernel.toBimodules_homotopical (X.obj x) (Y.obj x)).map_ho (component f x)

namespace KernelMonad

open Kernel (toBar)

variable (C : KernelMonad A) (loose : Bool) (x : VertexString V)

def rawEval :
    LaxFunctor (C.underived loose) MoritaObj.bicategory (fun X :
        ModuleDiagram A loose => X.obj x) where
  obj P := toBar.obj (kernelAt P x)
  map f := toBar.map (component f x)
  map_id P := toBar.map_id (kernelAt P x)
  map_comp f g := toBar.map_comp (component f x) (component g x)
  unit X := toBar.unit (X.obj x)
  cmp P Q := toBar.cmp (kernelAt P x) (kernelAt Q x)
  naturality f g := toBar.naturality (component f x) (component g x)
  assoc P Q R := toBar.assoc (kernelAt P x) (kernelAt Q x) (kernelAt R x)
  left P := toBar.left (kernelAt P x)
  right P := toBar.right (kernelAt P x)

def action : (C.rawEval loose x).DerivedAction where
  map := (evalDerived C.coeffDiagram _ _ x).map
  map_id P := (evalDerived C.coeffDiagram _ _ x).map_id (Ho.of P)
  map_comp f g := (evalDerived C.coeffDiagram _ _ x).map_comp f g
  map_ho f := evalDerived_ho f x

def derivedEval :
    LaxFunctor (C.derived loose) MoritaObj.bicategory (fun X : ModuleDiagram A loose => X.obj x) :=
  (C.resolution loose).extendWith (C.action loose x)

lemma strong : (C.derivedEval loose x).Strong := by
  refine ((C.resolution loose).extendWith_strong_iff (C.action loose x)).mpr
    ⟨fun X => Kernel.toBar_unit_iso (X.obj x), ?_⟩
  intro X Y Z P Q h _
  exact ((h x).first.augment_weakEq (kernelAt Q x)).isIso

end KernelMonad

lemma KernelMonad.through_derivedEval (C : KernelMonad A) (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z) (x : VertexString V) :
    (C.resolution loose).compositeCmp (C.derivedEval loose x) P Q =
      ho (Kernel.augment (kernelAt P x) (kernelAt Q x)) :=
  (C.resolution loose).compositeCmp_extendWith _ (C.action loose x) P Q

/-! ## Segal kernels -/

open KernelPairings

lemma segal_iff_split (P : KernelFamily K X Y) :
    P.Segal ↔ ∀ ⦃x l r⦄ (p : CutAt x l r), WeakEq (split P p) := .rfl

namespace Composition

variable {C : KernelMonad A} {P : KernelFamily C.coeffDiagram X Y}
  {Q : KernelFamily C.coeffDiagram Y Z}
  {R : KernelFamily C.coeffDiagram X Z} {s : Pairings P Q (kernelAt R)}

lemma Pairing.segal (h : Pairing C P Q R s)
    (hs : ∀ x, (s x).IsDerivedPairing) (hc : ∀ x, (C.multiplication x).IsDerivedPairing)
    (hy : Y.Segal) (hp : P.Segal) (hq : Q.Segal) :
    R.Segal := by
  rw [segal_iff_split] at hp hq ⊢
  intro x l r p
  exact (h.2 p).weakEq (hs x) (hc l) (hs r) (hp p) (hq p) (hy p)

lemma segal_compose (hc : ∀ x, (C.multiplication x).IsDerivedPairing)
    (hy : Y.Segal) (hp : P.Segal) (hq : Q.Segal) (w : PointwiseFlat P) :
    (Composition.compose C P Q).Segal :=
  Pairing.segal (pairing C P Q)
    (fun x => BalancedPairing.isDerivedPairing_universal (w x).first (kernelAt Q x)) hc hy hp hq

end Composition

lemma segal_of_weakEq {P Q : KernelFamily K X Y} (f : P ⟶ Q) (w : WeakEq f)
    (hq : Q.Segal) : P.Segal :=
  ModuleRep.Segal.of_quasi (f := f) hq w (show WeakEq (𝟙 K) from WeakEq.id K)

namespace KernelMonad

variable {C : KernelMonad A}

lemma segal_R {P : KernelFamily C.coeffDiagram X Y} (h : P.Segal) :
    ModuleRep.Segal ((C.resolution loose).R.obj P) :=
  segal_of_weakEq ((C.resolution loose).augmentation P) ((C.resolution loose).augmentation_weakEq P)
    h

variable (C)

abbrev product (P : DerivedFamily C.coeffDiagram X Y) (Q : DerivedFamily C.coeffDiagram Y Z) :
    DerivedFamily C.coeffDiagram X Z :=
  (C.derived loose).compose P Q

variable {C}

lemma segal_product (hc : ∀ x, (C.multiplication x).IsDerivedPairing)
    {P : DerivedFamily C.coeffDiagram X Y} {Q : DerivedFamily C.coeffDiagram Y Z}
    (hy : Y.Segal) (hp : P.obj.Segal) (hq : Q.obj.Segal) :
    (C.product P Q).obj.Segal :=
  Composition.segal_compose hc hy (segal_R hp) (segal_R hq)
    ((C.resolution loose).admissible_R P.obj)

end KernelMonad

/-- The product of two linear kernels. Only the middle role is required to be Segal. -/
def compose (hy : Y.Segal) (P : SegalKernel X Y) (Q : SegalKernel Y Z) : SegalKernel X Z :=
  ⟨(diagonalMonad A).product P.obj Q.obj,
    KernelMonad.segal_product (C := diagonalMonad A) (fun x => BalancedPairing.isDerivedPairing_diagonal (A.obj x)) hy P.property Q.property⟩

lemma segal_diagonal (hx : X.Segal) : X.diagonal.Segal :=
  ModuleDiagram.diagonal_segal (fun _ _ _ p => (show DGCat.MoritaEquivalence _ from hx p).1)

/-! ## Linear kernel bicategory -/

abbrev derivedBicategory (A : AlgebraDiagram V DG.DGCat) (loose : Bool) :=
  (diagonalMonad A).derived loose

abbrev toDerived (P : SegalKernel X Y) : (derivedBicategory A loose).hom X Y := P.obj

abbrev toDerivedMap {P P' : SegalKernel X Y} (f : P ⟶ P') : toDerived P ⟶ toDerived P' :=
  f.hom

lemma extMap {P P' : SegalKernel X Y} {f g : P ⟶ P'} (e : toDerivedMap f = toDerivedMap g) :
    f = g :=
  ObjectProperty.hom_ext _ e

def identity (hx : X.Segal) : SegalKernel X X :=
  diagonal (segal_diagonal hx)

section

variable {T : ModuleDiagram A loose} (hx : X.Segal) (hy : Y.Segal) (hz : Z.Segal)
  {P P' P'' : SegalKernel X Y} {Q Q' Q'' : SegalKernel Y Z} {R R' : SegalKernel Z T}

/-- Horizontal composition of cells. -/
def horizComp (f : P ⟶ P') (g : Q ⟶ Q') : compose hy P Q ⟶ compose hy P' Q' :=
  ⟨(derivedBicategory A loose).map (toDerivedMap f) (toDerivedMap g)⟩

lemma horizComp_id (P : SegalKernel X Y) (Q : SegalKernel Y Z) :
    horizComp hy (𝟙 P) (𝟙 Q) = 𝟙 (compose hy P Q) :=
  extMap ((derivedBicategory A loose).map_id (toDerived P) (toDerived Q))

@[reassoc]
lemma horizComp_comp (f : P ⟶ P') (f' : P' ⟶ P'') (g : Q ⟶ Q') (g' : Q' ⟶ Q'') :
    horizComp hy (f ≫ f') (g ≫ g') = horizComp hy f g ≫ horizComp hy f' g' :=
  extMap ((derivedBicategory A loose).map_comp (toDerivedMap f) (toDerivedMap f') (toDerivedMap g)
      (toDerivedMap g'))

def assocIso (P : SegalKernel X Y) (Q : SegalKernel Y Z) (R : SegalKernel Z T) :
    compose hz (compose hy P Q) R ≅ compose hy P (compose hz Q R) :=
  ObjectProperty.isoMk _ ((derivedBicategory A loose).assoc (toDerived P) (toDerived Q)
      (toDerived R))

def leftIso (P : SegalKernel X Y) : compose hx (identity hx) P ≅ P :=
  ObjectProperty.isoMk _ ((derivedBicategory A loose).left (toDerived P))

def rightIso (P : SegalKernel X Y) : compose hy P (identity hy) ≅ P :=
  ObjectProperty.isoMk _ ((derivedBicategory A loose).right (toDerived P))

@[reassoc]
lemma assocIso_naturality (f : P ⟶ P') (g : Q ⟶ Q') (h : R ⟶ R') :
    horizComp hz (horizComp hy f g) h ≫ (assocIso hy hz P' Q' R').hom =
      (assocIso hy hz P Q R).hom ≫ horizComp hy f (horizComp hz g h) :=
  extMap ((derivedBicategory A loose).assoc_naturality (toDerivedMap f) (toDerivedMap g)
      (toDerivedMap h))

@[reassoc]
lemma leftIso_naturality (f : P ⟶ P') :
    horizComp hx (𝟙 (identity hx)) f ≫ (leftIso hx P').hom = (leftIso hx P).hom ≫ f :=
  extMap ((derivedBicategory A loose).left_naturality (toDerivedMap f))

@[reassoc]
lemma rightIso_naturality (f : P ⟶ P') :
    horizComp hy f (𝟙 (identity hy)) ≫ (rightIso hy P').hom = (rightIso hy P).hom ≫ f :=
  extMap ((derivedBicategory A loose).right_naturality (toDerivedMap f))

lemma pentagon {U : ModuleDiagram A loose} (ht : T.Segal)
    (P : SegalKernel X Y) (Q : SegalKernel Y Z) (R : SegalKernel Z T) (S : SegalKernel T U) :
    horizComp ht (assocIso hy hz P Q R).hom (𝟙 S) ≫
      (assocIso hy ht P (compose hz Q R) S).hom ≫
        horizComp hy (𝟙 P) (assocIso hz ht Q R S).hom =
    (assocIso hz ht (compose hy P Q) R S).hom ≫
      (assocIso hy hz P Q (compose ht R S)).hom :=
  extMap ((derivedBicategory A loose).pentagon (toDerived P) (toDerived Q) (toDerived R)
      (toDerived S))

lemma triangle (P : SegalKernel X Y) (Q : SegalKernel Y Z) :
    (assocIso hy hy P (identity hy) Q).hom ≫ horizComp hy (𝟙 P) (leftIso hy Q).hom =
      horizComp hy (rightIso hy P).hom (𝟙 Q) :=
  extMap ((derivedBicategory A loose).triangle (toDerived P) (toDerived Q))

def prepend (P : SegalKernel X Y) (Z : ModuleDiagram A loose) :
    SegalKernel Y Z ⥤ SegalKernel X Z where
  obj := compose hy P
  map := horizComp hy (𝟙 P)
  map_id := horizComp_id hy P
  map_comp f g := by rw [← horizComp_comp, Category.id_comp]

def append (X : ModuleDiagram A loose) (hy : Y.Segal) (Q : SegalKernel Y Z) :
    SegalKernel X Y ⥤ SegalKernel X Z where
  obj P := compose hy P Q
  map f := horizComp hy f (𝟙 Q)
  map_id P := horizComp_id hy P Q
  map_comp f g := by rw [← horizComp_comp, Category.id_comp]

end

/-- Bundled Segal role. -/
abbrev SegalDiagram (A : AlgebraDiagram V DG.DGCat) (loose : Bool := true) :=
  {X : ModuleDiagram A loose // X.Segal}

/-- Bicategory of linear kernels. -/
abbrev bicategory (A : AlgebraDiagram V DG.DGCat) (loose : Bool := true) :
    BicategoryData (SegalDiagram A loose) where
  hom X Y := SegalKernel X.1 Y.1
  unit X := identity X.2
  compose {_ Y _} := compose Y.2
  map {_ Y _} := horizComp Y.2
  map_id {_ Y _} := horizComp_id Y.2
  map_comp {_ Y _} := horizComp_comp Y.2
  assoc {_ Y Z _} := assocIso Y.2 Z.2
  left {X _} := leftIso X.2
  right {_ Y} := rightIso Y.2
  assoc_naturality {_ Y Z _} := assocIso_naturality Y.2 Z.2
  left_naturality {X _} := leftIso_naturality X.2
  right_naturality {_ Y} := rightIso_naturality Y.2
  pentagon {_ Y Z T _} := pentagon Y.2 Z.2 T.2
  triangle {_ Y _} := triangle Y.2

abbrev bimoduleAt (P : SegalKernel X Y) (x : VertexString V) :
    MoritaObj.bimodules (X.obj x) (Y.obj x) :=
  (derivedKernelAt P.obj x).bimodule

/-- Evaluation as a functor. -/
def evalBimodule (X Y : ModuleDiagram A loose) (x : VertexString V) :
    SegalKernel X Y ⥤ Ho (MoritaObj.bimodules (X.obj x) (Y.obj x)) :=
  SegalRep.inclusion _ _ ⋙ evalDerived A.diagonal X Y x

def mapBimodule {P P' : SegalKernel X Y} (f : P ⟶ P') (x : VertexString V) :
    DerivedHom (bimoduleAt P x) (bimoduleAt P' x) :=
  (evalBimodule X Y x).map f

lemma bimoduleAt_id (P : SegalKernel X Y) (x : VertexString V) :
    mapBimodule (𝟙 P) x = 𝟙 _ :=
  (evalBimodule X Y x).map_id P

@[reassoc]
lemma bimoduleAt_comp {P P' P'' : SegalKernel X Y} (f : P ⟶ P') (g : P' ⟶ P'')
    (x : VertexString V) :
    mapBimodule (f ≫ g) x = mapBimodule f x ≫ mapBimodule g x :=
  (evalBimodule X Y x).map_comp f g

def compComparison (hy : Y.Segal) (P : SegalKernel X Y) (Q : SegalKernel Y Z) (x : VertexString V) :
    DerivedHom (bimoduleAt P x ⊚ bimoduleAt Q x) (bimoduleAt (compose hy P Q) x) :=
  ((diagonalMonad A).derivedEval loose x).cmp (toDerived P) (toDerived Q)

instance (hy : Y.Segal) (P : SegalKernel X Y) (Q : SegalKernel Y Z) (x : VertexString V) :
    IsIso (compComparison hy P Q x) :=
  ((diagonalMonad A).strong loose x).cmp (toDerived P) (toDerived Q)

/-- Unit comparison. -/
def unitComparison (hx : X.Segal) (x : VertexString V) :
    DerivedHom (BigradedDG.Morita.IndexedCategory.ofCategory (X.obj x)).diagonal
      (bimoduleAt (identity hx) x) :=
  ho (Kernel.diagonalIso (X.obj x)).hom

instance (hx : X.Segal) (x : VertexString V) : IsIso (unitComparison hx x) :=
  ((diagonalMonad A).strong loose x).unit X

open MoritaObj.Coherence

@[reassoc]
lemma compComparison_naturality (hy : Y.Segal)
    {P P' : SegalKernel X Y} {Q Q' : SegalKernel Y Z} (f : P ⟶ P') (g : Q ⟶ Q')
      (x : VertexString V) :
    MoritaObj.bicategory.map (mapBimodule f x) (mapBimodule g x) ≫ compComparison hy P' Q' x =
      compComparison hy P Q x ≫ mapBimodule (horizComp hy f g) x :=
  ((diagonalMonad A).derivedEval loose x).naturality (toDerivedMap f) (toDerivedMap g)

lemma compComparison_assoc {T : ModuleDiagram A loose} (hy : Y.Segal) (hz : Z.Segal)
    (P : SegalKernel X Y) (Q : SegalKernel Y Z) (R : SegalKernel Z T) (x : VertexString V) :
    MoritaObj.bicategory.map (compComparison hy P Q x) (𝟙 (Ho.of (bimoduleAt R x))) ≫
      compComparison hz (compose hy P Q) R x ≫
        mapBimodule (assocIso hy hz P Q R).hom x =
      (α (bimoduleAt P x) (bimoduleAt Q x) (bimoduleAt R x)).hom ≫
        MoritaObj.bicategory.map (𝟙 (Ho.of (bimoduleAt P x))) (compComparison hz Q R x) ≫
          compComparison hy P (compose hz Q R) x :=
  ((diagonalMonad A).derivedEval loose x).assoc (toDerived P) (toDerived Q) (toDerived R)

lemma compComparison_left (hx : X.Segal) (P : SegalKernel X Y) (x : VertexString V) :
    MoritaObj.bicategory.map (unitComparison hx x) (𝟙 (Ho.of (bimoduleAt P x))) ≫
      compComparison hx (identity hx) P x ≫ mapBimodule (leftIso hx P).hom x =
        (l (bimoduleAt P x)).hom :=
  ((diagonalMonad A).derivedEval loose x).left (toDerived P)

lemma compComparison_right (hy : Y.Segal) (P : SegalKernel X Y) (x : VertexString V) :
    MoritaObj.bicategory.map (𝟙 (Ho.of (bimoduleAt P x))) (unitComparison hy x) ≫
      compComparison hy P (identity hy) x ≫ mapBimodule (rightIso hy P).hom x =
        (r (bimoduleAt P x)).hom :=
  ((diagonalMonad A).derivedEval loose x).right (toDerived P)

def evalLax (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :
    LaxFunctor (bicategory A loose) MoritaObj.bicategory (fun X :
        SegalDiagram A loose => X.1.obj x) where
  obj P := Ho.of (bimoduleAt P x)
  map f := mapBimodule f x
  map_id P := bimoduleAt_id P x
  map_comp f g := bimoduleAt_comp f g x
  unit X := unitComparison X.2 x
  cmp {_ Y _} P Q := compComparison Y.2 P Q x
  naturality {_ Y _} _ _ _ _ f g := compComparison_naturality Y.2 f g x
  assoc {_ Y Z _} P Q R := compComparison_assoc Y.2 Z.2 P Q R x
  left {X _} P := compComparison_left X.2 P x
  right {_ Y} P := compComparison_right Y.2 P x

lemma evalLax_strong (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :
    (evalLax A loose x).Strong :=
  ⟨fun X => inferInstanceAs (IsIso (unitComparison X.2 x)),
   fun {_ Y _} P Q => inferInstanceAs (IsIso (compComparison Y.2 P Q x))⟩

end

end OAI.CategoryTheory.DG.SegalKernel

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open BicategoryData

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {I : Type*}

lemma KernelMonad.rawEval_map (C : KernelMonad A) {X Y : ModuleDiagram A loose}
    {P Q : KernelFamily C.coeffDiagram X Y} {x : VertexString V} {f : P ⟶ Q} {b}
    (p : HasComponent x f b) :
    (C.rawEval loose x).map f = ho (Kernel.bimoduleMap b) :=
  congrArg (fun u => ho (Kernel.bimoduleMap u)) p

namespace ChangeCoefficients

section

variable {C D : KernelMonad A} {c : C.coeffDiagram ⟶ D.coeffDiagram}
  (g : PreservesMultiplication C D c)
  (u : ∀ X : ModuleDiagram A loose, D.unit X ⟶ (C.unit X).changeCoeff c)
  (i : ∀ X x, HasComponent x (u X) (𝟙 _))

lemma preservesMultiplication : (lift g u i).Preserves :=
  fun _ _ => ModuleRep.pushCoeff_homotopical _ c

def derived :
    LaxFunctor (C.derived loose) (D.derived loose) (fun X : ModuleDiagram A loose => X) :=
  (lift g u i).derive (C.resolution loose) (D.resolution loose)
    (preservesMultiplication g u i)

lemma derived_strong : (derived g u i).Strong :=
  (lift g u i).strong_derive (C.resolution loose) (D.resolution loose)
    (preservesMultiplication g u i) (lift_strong g u i) (fun _ _ _ h => h)

variable (x : VertexString V)

lemma eval_mapHom {X Y : ModuleDiagram A loose} {P Q : KernelFamily C.coeffDiagram X Y}
    (f : P ⟶ Q) :
    (D.rawEval loose x).map ((lift g u i).map f) =
      (C.rawEval loose x).map f :=
  D.rawEval_map (componentMapHom c (.self f))

lemma eval_cmp {X Y Z : ModuleDiagram A loose} (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z) :
    (D.rawEval loose x).map ((lift g u i).cmp P Q) = 𝟙 _ :=
  (D.rawEval_map (componentCmp g P Q x)).trans (ho_id _)

def evalIcon :
    Icon (C.rawEval loose x) ((lift g u i).comp (D.rawEval loose x)) where
  app P := 𝟙 ((C.rawEval loose x).obj P)
  naturality f := by
    erw [Category.id_comp, Category.comp_id]
    exact (eval_mapHom g u i x f).symm
  unit X := by
    have h : (D.rawEval loose x).map ((lift g u i).unit X) = 𝟙 _ :=
      (D.rawEval_map (i X x)).trans (ho_id _)
    rw [LaxFunctor.comp_unit, h]
    rfl
  cmp P Q := by
    erw [LaxFunctor.comp_cmp, eval_cmp, MoritaObj.bicategory.map_id, Category.id_comp]
    rfl

def align :
    Icon (C.derivedEval loose x) ((derived g u i).comp (D.derivedEval loose x)) :=
  Icon.source (C.resolution loose) (D.resolution loose)
    (preservesMultiplication g u i) (D.action loose x) (C.action loose x)
    (evalIcon g u i x)

end

variable (a : AlgebraDiagram.Map j A B) (loose : Bool)

lemma unit_component (X : ModuleDiagram A loose) (x) : HasComponent x (unitMap a X) (𝟙 _) := rfl

def derivedChange :
    LaxFunctor ((diagonalMonad A).derived loose) ((inducedMonad a).derived loose)
      (fun X : ModuleDiagram A loose => X) :=
  derived (preservesMultiplication_short a) (unitMap a) (unit_component a loose)

lemma derivedChange_strong : (derivedChange a loose).Strong :=
  derived_strong (preservesMultiplication_short a) (unitMap a) (unit_component a loose)

def icon (x : VertexString V) :
    Icon ((diagonalMonad A).derivedEval loose x)
      ((derivedChange a loose).comp ((inducedMonad a).derivedEval loose x)) :=
  align (preservesMultiplication_short a) (unitMap a) (unit_component a loose) x

end ChangeCoefficients

variable {a : AlgebraDiagram.Map j A B} {h : AlgebraDiagram.Map j (EnvelopingDiagram A)
    (EnvelopingDiagram B)}
  {C : KernelMonad A} {D : KernelMonad B} {c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram}

namespace MonadMap

variable (g : MonadMap C D a c)
  {X : I → ModuleDiagram A loose} {Y : I → ModuleDiagram B loose}
  (f : ∀ i, ModuleDiagram.Map a (X i) (Y i))

lemma homotopical : (g.lax f).Preserves :=
  fun i k => ModuleRep.pull_homotopical g.fib (g.productMap (f i) (f k))

/-- Derived restriction. -/
def derive :
    LaxFunctor ((D.derived loose).reindex Y) (C.derived loose) X :=
  (g.lax f).derive ((D.resolution loose).reindex Y) (C.resolution loose)
    (g.homotopical f)

section

variable (D Y)

def EvaluationTarget (w : VertexString W) :=
  MoritaObj.bicategory.reindex (fun i => (Y i).obj w)

def rawEval (w : VertexString W) :
    LaxFunctor ((D.underived loose).reindex Y) (EvaluationTarget Y w) (fun i : I => i) :=
  LaxFunctor.changeTarget (r := fun i => (Y i).obj w) (fun i : I => i)
    ((D.rawEval loose w).reindex Y)

def evalAction (w : VertexString W) : (rawEval D Y w).DerivedAction where
  map := (D.action loose w).map
  map_id := (D.action loose w).map_id
  map_comp := (D.action loose w).map_comp
  map_ho := (D.action loose w).map_ho

def derivedEval (w : VertexString W) :
    LaxFunctor ((D.derived loose).reindex Y) (EvaluationTarget Y w) (fun i : I => i) :=
  ((D.resolution loose).reindex Y).extendWith (evalAction D Y w)

end

variable (x : VertexString V)

abbrev componentAt (i : I) : (X i).obj x ⟶ (Y i).obj (x.relabel j) :=
  (f i).app x

def restrict :
    LaxFunctor (EvaluationTarget Y (x.relabel j)) MoritaObj.bicategory (fun i => (X i).obj x) :=
  MoritaObj.Restriction.laxRestriction (componentAt f x)

lemma raw_map {i k : I} {P Q : KernelFamily D.coeffDiagram (Y i) (Y k)}
    (u : P ⟶ Q) :
    (C.rawEval loose x).map ((g.lax f).map u) =
      ho (Kernel.bimoduleMap (Kernel.Restriction.action (componentAt f x i) (componentAt f x k)
        (component u (x.relabel j)))) :=
  C.rawEval_map (g.componentPull (f i) (f k) x (.self u))

lemma raw_unit (i : I) :
    (C.rawEval loose x).map ((g.lax f).unit i) =
      ho (Kernel.bimoduleMap (Kernel.Restriction.unit (componentAt f x i))) :=
  C.rawEval_map (g.componentUnit (f i) x)

lemma raw_cmp {i k l : I} (P : KernelFamily D.coeffDiagram (Y i) (Y k))
    (Q : KernelFamily D.coeffDiagram (Y k) (Y l)) :
    (C.rawEval loose x).map ((g.lax f).cmp P Q) =
      ho (Kernel.bimoduleMap (Kernel.Restriction.cmp (componentAt f x i) (componentAt f x k)
            (componentAt f x l)
        (kernelAt P (x.relabel j)) (kernelAt Q (x.relabel j)))) :=
  C.rawEval_map (g.componentCmp (f i) (f k) (f l) P Q x)

def evalIcon :
    Icon ((g.lax f).comp (C.rawEval loose x))
      (without_expected_type (rawEval D Y (x.relabel j)).comp (MonadMap.restrict f x)) where
  app {i k} P :=
    (Kernel.Restriction.icon (componentAt f x)).app (i := i) (j := k) (kernelAt P (x.relabel j))
  naturality {i k} _ _ u := by
    rw [LaxFunctor.comp_map, g.raw_map]
    exact (Kernel.Restriction.icon (componentAt f x)).naturality
      (i := i) (j := k) (component u (x.relabel j))
  unit i := by
    rw [LaxFunctor.comp_unit, g.raw_unit]
    exact (Kernel.Restriction.icon (componentAt f x)).unit i
  cmp {i k l} P Q := by
    rw [LaxFunctor.comp_cmp, g.raw_cmp]
    exact (Kernel.Restriction.icon (componentAt f x)).cmp (i := i) (j := k) (k := l)
      (kernelAt P (x.relabel j)) (kernelAt Q (x.relabel j))

def icon :
    Icon ((g.derive f).comp (C.derivedEval loose x))
      (without_expected_type (derivedEval D Y (x.relabel j)).comp (MonadMap.restrict f x)) :=
  Icon.target ((D.resolution loose).reindex Y) (C.resolution loose)
    (g.homotopical f) (C.action loose x) (evalAction D Y (x.relabel j)) (g.evalIcon f x)

lemma icon_app {i k : I} (P : DerivedFamily D.coeffDiagram (Y i) (Y k)) :
    (g.icon f x).app (i := i) (j := k) P =
      ho (Kernel.Restriction.restrictIso (componentAt f x i) (componentAt f x k)
        (derivedKernelAt P (x.relabel j))).hom := rfl

lemma icon_iso {i k : I} (P : DerivedFamily D.coeffDiagram (Y i) (Y k)) :
    IsIso ((g.icon f x).app (i := i) (j := k) P) := by
  rw [g.icon_app]
  exact (WeakEq.iso (Kernel.Restriction.restrictIso (componentAt f x i) (componentAt f x k)
    (derivedKernelAt P (x.relabel j))).hom).isIso

end MonadMap

end

end OAI.CategoryTheory.DG.SegalKernel
