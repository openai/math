import OAI.CategoryTheory.DG.MoritaObj.Restriction
import OAI.CategoryTheory.DG.SegalKernel.Composition

/-!
Restrictions along families of DG functors compare ordinary kernel composition with the bar
construction.
-/

/-! Restrictions along families of dg functors are lax. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open BicategoryData KernelPairings

namespace Kernel.Restriction

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann
open DGModule.compose (associator leftUnitor rightUnitor
  send_associator send_leftUnitor send_rightUnitor)

variable {A B C D A' B' C' D' : DG.DGCat}
  (F : A ⟶ A') (G : B ⟶ B') (H : C ⟶ C') (I : D ⟶ D')

abbrev onPair := F ⊗ₘ opp.map G

def action {P P' : Kernel A' B'} (u : P ⟶ P') :
    restrict F G P ⟶ restrict F G P' :=
  (DGModule.pull (onPair F G)).map u

lemma send_action {P P' : Kernel A' B'} (u : P ⟶ P') (a b p) :
    send (action F G u) (a, b) p = send u (F.obj a, G.obj b) p := rfl

def unit : diagonal A ⟶ restrict F F (diagonal A') :=
  TotalKernel.diagHom F

lemma send_unit (a b p) :
    send (unit F) (a, b) p = via F p := rfl

local infixr:80 " ⋄ " => Kernel.compose

def cmp (P : Kernel A' B') (Q : Kernel B' C') :
    restrict F G P ⋄ restrict G H Q ⟶ restrict F H (P ⋄ Q) :=
  (KernelMapOver.compose (G := G) (resMap F G P) (resMap G H Q)).hom

lemma mapFiber_resMap (P : Kernel A' B') (a b p) :
    (resMap F G P).mapFiber a b p = p :=
  Grassmann.map_id p

lemma send_cmp (P : Kernel A' B') (Q : Kernel B' C') (a b c p q) :
    send (cmp F G H P Q) (a, c) (composePair _ _ a b c p q) =
      composePair P Q (F.obj a) (G.obj b) (H.obj c) p q := by
  unfold cmp
  rw [KernelMapOver.send_hom, KernelMapOver.mapFiber_compose, mapFiber_resMap, mapFiber_resMap]
  rfl

lemma naturality {P P' : Kernel A' B'} {Q Q' : Kernel B' C'} (u : P ⟶ P') (v : Q ⟶ Q') :
    Kernel.map (action F G u) (action G H v) ≫ cmp F G H P' Q' =
      cmp F G H P Q ≫ action F H (Kernel.map u v) :=
  DGModule.compose.ext (by point_spine_rw [send_comp, Kernel.send_map, send_cmp, send_action])

lemma assoc (P : Kernel A' B') (Q : Kernel B' C') (R : Kernel C' D') :
    Kernel.map (cmp F G H P Q) (𝟙 (restrict H I R)) ≫
      cmp F H I (P ⋄ Q) R ≫ action F I (associator P Q R).hom =
      (associator (restrict F G P) (restrict G H Q) (restrict H I R)).hom ≫
        Kernel.map (𝟙 _) (cmp G H I Q R) ≫ cmp F G I P (Q ⋄ R) :=
  DGModule.compose.ext (by
    intro a c d x r; revert x
    exact composePair_ext (by point_spine_rw) (by point_spine_rw) (by
      intro b p q
      rw [send_comp, send_comp, Kernel.send_map, send_cmp, send_id, send_cmp, send_action,
        send_associator, send_comp, send_comp, send_associator, Kernel.send_map, send_id, send_cmp, send_cmp]))

lemma left (P : Kernel A' B') :
    Kernel.map (unit F) (𝟙 (restrict F G P)) ≫ cmp F F G (diagonal A') P ≫
      action F G (leftUnitor P).hom = (leftUnitor (restrict F G P)).hom :=
  DGModule.compose.ext fun a u b x p => by
    rw [send_comp, send_comp, Kernel.send_map, send_id, send_unit, send_cmp,
      send_action, send_leftUnitor, send_leftUnitor]
    exact (left_restrict F G P a u b x p).symm

lemma right (P : Kernel A' B') :
    Kernel.map (𝟙 (restrict F G P)) (unit G) ≫ cmp F G G P (diagonal B') ≫
      action F G (rightUnitor P).hom = (rightUnitor (restrict F G P)).hom :=
  DGModule.compose.ext fun a v b p y => by
    rw [send_comp, send_comp, Kernel.send_map, send_id, send_unit, send_cmp,
      send_action, send_rightUnitor, send_rightUnitor]
    exact (right_restrict F G P a v b p y).symm

def laxRestriction {S : Type*} {X Y : S → DG.DGCat} (f : ∀ i, X i ⟶ Y i) :
    LaxFunctor (bicategory.reindex Y) bicategory X where
  obj P := restrict (f _) (f _) P
  map a := action _ _ a
  map_id _ := rfl
  map_comp _ _ := rfl
  unit i := unit (f i)
  cmp := cmp _ _ _
  naturality := naturality _ _ _
  assoc := assoc _ _ _ _
  left := Restriction.left _ _
  right := Restriction.right _ _

end Kernel.Restriction

namespace SegalKernel

open _root_.OAI.CategoryTheory.DG.SegalKernel.Composition VertexString

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {X Y Z : ModuleDiagram A loose} {X' Y' Z' : ModuleDiagram B loose}
  {a : AlgebraDiagram.Map j A B}
  {h : AlgebraDiagram.Map j (EnvelopingDiagram A) (EnvelopingDiagram B)}

/-! ## Tracking equations -/

def HasComponent {K : AlgebraRep (EnvelopingDiagram A)} {P Q : KernelFamily K X Y}
    (x : VertexString V) (f : P ⟶ Q) (b : kernelAt P x ⟶ kernelAt Q x) : Prop :=
  SegalKernel.component f x = b

namespace HasComponent

section
variable {K : AlgebraRep (EnvelopingDiagram A)} {P Q R : KernelFamily K X Y} {x : VertexString V}

lemma self (f : P ⟶ Q) : HasComponent x f (SegalKernel.component f x) := rfl

lemma id (P : KernelFamily K X Y) : HasComponent x (𝟙 P) (𝟙 _) := rfl

lemma comp {f : P ⟶ Q} {g : Q ⟶ R} {u v}
    (p : HasComponent x f u) (q : HasComponent x g v) : HasComponent x (f ≫ g) (u ≫ v) :=
  congrArg₂ (fun a b => a ≫ b) p q

lemma eq {f g : P ⟶ Q} {u v} (p : HasComponent x f u) (q : HasComponent x g v) (h : u = v) :
    SegalKernel.component f x = SegalKernel.component g x :=
  Eq.trans p (Eq.trans h (Eq.symm q))

end

variable {C : KernelMonad A} {x : VertexString V}

lemma map {P P' : KernelFamily C.coeffDiagram X Y} {Q Q' : KernelFamily C.coeffDiagram Y Z}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {u v}
    (p : HasComponent x f u) (q : HasComponent x g v) :
    HasComponent x (Composition.map C f g) (Kernel.bicategory.map u v) :=
  congrArg₂ Kernel.bicategory.map p q

variable (C)

lemma assoc {T : ModuleDiagram A loose}
    (P : KernelFamily C.coeffDiagram X Y) (Q : KernelFamily C.coeffDiagram Y Z)
      (R : KernelFamily C.coeffDiagram Z T) :
    HasComponent x (Composition.assoc C P Q R)
      (Kernel.bicategory.assoc (kernelAt P x) (kernelAt Q x) (kernelAt R x)).hom := rfl

lemma left (P : KernelFamily C.coeffDiagram X Y) :
    HasComponent x (Composition.left C P) (Kernel.bicategory.left (kernelAt P x)).hom := rfl

lemma right (P : KernelFamily C.coeffDiagram X Y) :
    HasComponent x (Composition.right C P) (Kernel.bicategory.right (kernelAt P x)).hom := rfl

end HasComponent

namespace MonadMap

variable {C : KernelMonad A} {D : KernelMonad B}
  {c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram}
  (g : MonadMap C D a c)

section

variable {P : KernelFamily C.coeffDiagram X Y} {P' : KernelFamily D.coeffDiagram X' Y'}
  {Q : KernelFamily C.coeffDiagram Y Z} {Q' : KernelFamily D.coeffDiagram Y' Z'}
  {u : ModuleDiagram.Map a X X'} {v : ModuleDiagram.Map a Y Y'} {w : ModuleDiagram.Map a Z Z'}

def componentOver (φ : ModuleRep.Map c (g.productMap u v) P P') (x : VertexString V) :
    Over (u.app x) (v.app x) (kernelAt P x) (kernelAt P' (x.relabel j)) :=
  ⟨φ.app x⟩

def join (φ : ModuleRep.Map c (g.productMap u v) P P')
    (ψ : ModuleRep.Map c (g.productMap v w) Q Q') :
    ModuleRep.Map c (g.productMap u w) (compose C P Q) (compose D P' Q') :=
  ofComponents (pairing C P Q) (present P Q) (pairing D P' Q') g.preservesMultiplication φ ψ _
    (fun x => (KernelMapOver.compose (G := v.app x) (g.componentOver φ x)
          (g.componentOver ψ x)).hom)
    (fun x => (BalancedPairing.intertwines_compose (g.componentOver φ x)
          (g.componentOver ψ x)).over)

end

section

variable (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
  (w : ModuleDiagram.Map a Z Z')

def pull : KernelFamily D.coeffDiagram X' Y' ⥤ KernelFamily C.coeffDiagram X Y :=
  ModuleRep.pull g.fib (g.productMap u v)

def unit : C.unit X ⟶ (g.pull u u).obj (D.unit X') :=
  (g.unitMapOver u).verticalMap g.fib

def cmp (P : KernelFamily D.coeffDiagram X' Y') (Q : KernelFamily D.coeffDiagram Y' Z') :
    compose C ((g.pull u v).obj P) ((g.pull v w).obj Q) ⟶
      (g.pull u w).obj (compose D P Q) :=
  (g.join (P.resMap g.fib (g.productMap u v)) (Q.resMap g.fib (g.productMap v w))).verticalMap g.fib

open Kernel.Restriction

lemma componentPull (x : VertexString V) {P P' : KernelFamily D.coeffDiagram X' Y'} {r : P ⟶ P'} {b}
    (p : HasComponent (x.relabel j) r b) :
    HasComponent x ((g.pull u v).map r) (action (u.app x) (v.app x) b) :=
  congrArg (action (u.app x) (v.app x)) p

lemma componentUnit (x : VertexString V) :
    HasComponent x (g.unit u) (Kernel.Restriction.unit (u.app x)) := rfl

lemma componentCmp (P : KernelFamily D.coeffDiagram X' Y') (Q : KernelFamily D.coeffDiagram Y' Z')
    (x : VertexString V) :
    HasComponent x (g.cmp u v w P Q) (Kernel.Restriction.cmp (u.app x) (v.app x) (w.app x)
      (kernelAt P (x.relabel j)) (kernelAt Q (x.relabel j))) := rfl

lemma naturality {P P' : KernelFamily D.coeffDiagram X' Y'}
    {Q Q' : KernelFamily D.coeffDiagram Y' Z'}
    (r : P ⟶ P') (s : Q ⟶ Q') :
    map C ((g.pull u v).map r) ((g.pull v w).map s) ≫ g.cmp u v w P' Q' =
      g.cmp u v w P Q ≫ (g.pull u w).map (map D r s) :=
  extComponent fun x =>
    (((g.componentPull u v x (.self r)).map (g.componentPull v w x (.self s))).comp
      (g.componentCmp u v w _ _ x)).eq
      ((g.componentCmp u v w _ _ x).comp (g.componentPull u w x ((HasComponent.self r).map
              (.self s))))
      (Kernel.Restriction.naturality _ _ _ _ _)

variable (P : KernelFamily D.coeffDiagram X' Y') (Q : KernelFamily D.coeffDiagram Y' Z')

lemma assoc {T : ModuleDiagram A loose} {T' : ModuleDiagram B loose}
    (t : ModuleDiagram.Map a T T') (R : KernelFamily D.coeffDiagram Z' T') :
    map C (g.cmp u v w P Q) (𝟙 ((g.pull w t).obj R)) ≫
      g.cmp u w t (compose D P Q) R ≫
      (g.pull u t).map (Composition.assoc D P Q R) =
    Composition.assoc C ((g.pull u v).obj P) _ _ ≫
      map C (𝟙 _) (g.cmp v w t Q R) ≫
      g.cmp u v t P (compose D Q R) :=
  extComponent fun x =>
    (((g.componentCmp u v w P Q x).map (.id ((g.pull w t).obj R))).comp
      ((g.componentCmp u w t (compose D P Q) R x).comp
        (g.componentPull u t x (.assoc D P Q R)))).eq
      ((HasComponent.assoc C ((g.pull u v).obj P) ((g.pull v w).obj Q)
        ((g.pull w t).obj R)).comp
        (((HasComponent.id _).map (g.componentCmp v w t Q R x)).comp
          (g.componentCmp u v t P (compose D Q R) x)))
      (Kernel.Restriction.assoc (u.app x) (v.app x) (w.app x) (t.app x)
        (kernelAt P (x.relabel j)) (kernelAt Q (x.relabel j)) (kernelAt R (x.relabel j)))

lemma left :
    map C (g.unit u) (𝟙 ((g.pull u v).obj P)) ≫
      g.cmp u u v (D.unit _) P ≫
      (g.pull u v).map (Composition.left D P) =
    Composition.left C ((g.pull u v).obj P) :=
  extComponent fun x =>
    (((g.componentUnit u x).map (.id ((g.pull u v).obj P))).comp
      ((g.componentCmp u u v _ _ x).comp (g.componentPull u v x (.left D P)))).eq
      (.left C _) (Kernel.Restriction.left (u.app x) (v.app x) (kernelAt P (x.relabel j)))

lemma right :
    map C (𝟙 ((g.pull u v).obj P)) (g.unit v) ≫
      g.cmp u v v P (D.unit _) ≫
      (g.pull u v).map (Composition.right D P) =
    Composition.right C ((g.pull u v).obj P) :=
  extComponent fun x =>
    (((HasComponent.id ((g.pull u v).obj P)).map (g.componentUnit v x)).comp
      ((g.componentCmp u v v _ _ x).comp (g.componentPull u v x (.right D P)))).eq
      (.right C _) (Kernel.Restriction.right (u.app x) (v.app x) (kernelAt P (x.relabel j)))

end

def lax {I : Type*} {X : I → ModuleDiagram A loose} {Y : I → ModuleDiagram B loose}
    (f : ∀ i, ModuleDiagram.Map a (X i) (Y i)) :
    LaxFunctor ((D.underived loose).reindex Y) (C.underived loose) X where
  obj P := (g.pull (f _) (f _)).obj P
  map r := (g.pull _ _).map r
  map_id _ := rfl
  map_comp _ _ := rfl
  unit i := g.unit (f i)
  cmp := g.cmp _ _ _
  naturality := g.naturality _ _ _
  assoc P Q R := g.assoc _ _ _ P Q _ R
  left P := g.left _ _ P
  right P := g.right _ _ P

end MonadMap

namespace ChangeCoefficients

/-- An inverse to a morphism with prescribed components. -/
def reverse {S : AlgebraDiagram V DG.DGCat} {T : ModuleDiagram S loose} {K : AlgebraRep S}
    {P Q : ModuleRep K T}
    (f : P ⟶ Q) (l : ∀ x, Q.obj x ⟶ P.obj x)
    (e : ∀ x, l x ≫ f.component x = 𝟙 _) (d : ∀ x, f.component x ≫ l x = 𝟙 _) :
    Q ⟶ P :=
  ((ModuleRep.Map.cartesian_iff f).mpr fun x =>
    ⟨l x, d x, e x⟩).test K.cartesian_refl K.refl T.refl Q.refl (fun _ => rfl) l
      (fun x => congrArg (TotalRep.fiber _ |>.map) (e x))

section

variable {C D : KernelMonad A} {c : C.coeffDiagram ⟶ D.coeffDiagram}
  (g : PreservesMultiplication C D c)
  (P : KernelFamily C.coeffDiagram X Y) (Q : KernelFamily C.coeffDiagram Y Z)

def invCmp : (compose C P Q).changeCoeff c ⟶ compose D (P.changeCoeff c) (Q.changeCoeff c) :=
  ModuleRep.changeCoeffFactor c D.coeffDiagram.refl
    (along (pairing D (P.changeCoeff c) (Q.changeCoeff c)) g
      (P.changeCoeffMap c) (Q.changeCoeffMap c) (fun _ => 𝟙 _) (fun _ => PairingFamily.intertwines_id _))

def cmp : compose D (P.changeCoeff c) (Q.changeCoeff c) ⟶ (compose C P Q).changeCoeff c :=
  ChangeCoefficients.reverse (invCmp g P Q) (fun _ => 𝟙 _) (fun _ => rfl) (fun _ => rfl)

end

section

variable {C D : KernelMonad A} {c : C.coeffDiagram ⟶ D.coeffDiagram}
  (g : PreservesMultiplication C D c)

def mapHom {K L : AlgebraRep (EnvelopingDiagram A)} (c : K ⟶ L) {P P' : KernelFamily K X Y}
    (r : P ⟶ P') : P.changeCoeff c ⟶ P'.changeCoeff c :=
  (ModuleRep.pushCoeff _ c).map r

lemma componentMapHom {K L : AlgebraRep (EnvelopingDiagram A)} (c : K ⟶ L)
    {P P' : KernelFamily K X Y} {r : P ⟶ P'} {x b}
    (p : HasComponent x r b) :
    HasComponent x (ChangeCoefficients.mapHom c r) b :=
  p

lemma componentCmp (P : KernelFamily C.coeffDiagram X Y) (Q : KernelFamily C.coeffDiagram Y Z)
    (x : VertexString V) :
    HasComponent x (cmp g P Q) (𝟙 (Kernel.bicategory.compose (kernelAt P x) (kernelAt Q x))) := rfl

private abbrev refl := LaxFunctor.identity Kernel.bicategory.toBicategoryStruct

lemma naturality {P P' : KernelFamily C.coeffDiagram X Y} {Q Q' : KernelFamily C.coeffDiagram Y Z}
    (r : P ⟶ P') (s : Q ⟶ Q') :
    map D (ChangeCoefficients.mapHom c r) (ChangeCoefficients.mapHom c s) ≫ cmp g P' Q' =
      cmp g P Q ≫ ChangeCoefficients.mapHom c (map C r s) :=
  extComponent fun x =>
    (((componentMapHom c (.self r)).map (componentMapHom c (.self s))).comp
      (componentCmp g P' Q' x)).eq
      ((componentCmp g P Q x).comp (componentMapHom c ((HasComponent.self r).map (.self s))))
      (refl.naturality (SegalKernel.component r x) (SegalKernel.component s x))

lemma assoc {T : ModuleDiagram A loose} (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z)
    (R : KernelFamily C.coeffDiagram Z T) :
    map D (cmp g P Q) (𝟙 (R.changeCoeff c)) ≫
      cmp g (compose C P Q) R ≫ ChangeCoefficients.mapHom c (Composition.assoc C P Q R) =
    Composition.assoc D (P.changeCoeff c) (Q.changeCoeff c) (R.changeCoeff c) ≫
      map D (𝟙 _) (cmp g Q R) ≫ cmp g P (compose C Q R) :=
  extComponent fun x =>
    (((componentCmp g P Q x).map (.id (R.changeCoeff c))).comp
      ((componentCmp g _ _ x).comp (componentMapHom c (.assoc C P Q R)))).eq
      ((HasComponent.assoc D (P.changeCoeff c) (Q.changeCoeff c) (R.changeCoeff c)).comp
        (((HasComponent.id _).map (componentCmp g Q R x)).comp (componentCmp g _ _ x)))
      (refl.assoc (kernelAt P x) (kernelAt Q x) (kernelAt R x))

lemma left (P : KernelFamily C.coeffDiagram X Y)
    (u : D.unit X ⟶ (C.unit X).changeCoeff c) (i : ∀ x, HasComponent x u (𝟙 _)) :
    map D u (𝟙 (P.changeCoeff c)) ≫ cmp g _ _ ≫ ChangeCoefficients.mapHom c (Composition.left C P) =
      Composition.left D (P.changeCoeff c) :=
  extComponent fun x =>
    (((i x).map (.id (P.changeCoeff c))).comp
      ((componentCmp g _ _ x).comp (componentMapHom c (.left C P)))).eq
      (.left D _) (refl.left (kernelAt P x))

lemma right (P : KernelFamily C.coeffDiagram X Y)
    (u : D.unit Y ⟶ (C.unit Y).changeCoeff c) (i : ∀ x, HasComponent x u (𝟙 _)) :
    map D (𝟙 (P.changeCoeff c)) u ≫ cmp g _ _ ≫ ChangeCoefficients.mapHom c
      (Composition.right C P) =
      Composition.right D (P.changeCoeff c) :=
  extComponent fun x =>
    (((HasComponent.id (P.changeCoeff c)).map (i x)).comp
      ((componentCmp g _ _ x).comp (componentMapHom c (.right C P)))).eq
      (.right D _) (refl.right (kernelAt P x))

variable (u : ∀ X : ModuleDiagram A loose, D.unit X ⟶ (C.unit X).changeCoeff c)
  (i : ∀ X x, HasComponent x (u X) (𝟙 _))

def lift :
    LaxFunctor (C.underived loose) (D.underived loose) (fun X : ModuleDiagram A loose => X) where
  obj P := ModuleRep.changeCoeff c P
  map r := ChangeCoefficients.mapHom c r
  map_id _ := rfl
  map_comp _ _ := rfl
  unit := u
  cmp := cmp g
  naturality := naturality g
  assoc := ChangeCoefficients.assoc g
  left P := ChangeCoefficients.left g P _ (i _)
  right P := ChangeCoefficients.right g P _ (i _)

lemma lift_strong : (lift g u i).Strong := by
  constructor
  · intro X
    refine (ModuleRep.isIso_iff (u X)).mpr fun x => ?_
    show IsIso (SegalKernel.component (u X) x)
    rw [show SegalKernel.component (u X) x = 𝟙 _ from i X x]
    infer_instance
  · intro _ _ _ P Q
    exact (ModuleRep.isIso_iff (cmp g P Q)).mpr fun _ =>
      show IsIso (𝟙 _) from inferInstance

end

variable (a)

def unitMap (X : ModuleDiagram A loose) :
    (inducedMonad a).unit X ⟶ ((diagonalMonad A).unit X).changeCoeff (PullbackMonad.diagUnit a) :=
  𝟙 _

end ChangeCoefficients
end SegalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open Grassmann

namespace MoritaObj.Restriction

variable {I J K I' J' K' : Type}
  {A : BigradedDG.Morita.IndexedCategory I} {B : BigradedDG.Morita.IndexedCategory J}
    {C : BigradedDG.Morita.IndexedCategory K}
  {A' : BigradedDG.Morita.IndexedCategory I'} {B' : BigradedDG.Morita.IndexedCategory J'}
    {C' : BigradedDG.Morita.IndexedCategory K'}
  (F : BigradedDG.Morita.DGFunctor A A') (G : BigradedDG.Morita.DGFunctor B B')
    (H : BigradedDG.Morita.DGFunctor C C')

lemma leftAct_res (P : BigradedDG.Morita.Bimodule A' B') {i i' j}
    (a : GrassmannHom A.toCategory i i') (x : BimoduleFiber (P.res F G) i j) :
    leftAct (P.res F G) a x = leftAct P (j := G.obj j) (via F a) x := by
  rw [← map_id (leftAct _ _ _)]
  exact (pair_naturality_iff_left ..).mpr (fun _ _ => rfl) a x

lemma rightAct_res (P : BigradedDG.Morita.Bimodule A' B') {i j j'}
    (x : BimoduleFiber (P.res F G) i j) (b : GrassmannHom B.toCategory j' j) :
    rightAct (P.res F G) x b = rightAct P (i := F.obj i) x (via G b) := by
  rw [← map_id (rightAct _ _ _)]
  exact (pair_naturality_iff_right ..).mpr (fun _ _ => rfl) x b

lemma mapFiber_res {P Q : BigradedDG.Morita.Bimodule A' B'} (f : P ⟶ Q) (i j x) :
    mapFiber (f.res F G).asHom i j x = mapFiber f (F.obj i) (G.obj j) x := rfl

lemma mapFiber_cmp (P : BigradedDG.Morita.Bimodule A' B') (Q : BigradedDG.Morita.Bimodule B' C')
    {i j k}
    (x : BimoduleFiber (P.res F G) i j) (y : BimoduleFiber (Q.res G H) j k) :
    mapFiber (cmp F G H P Q) i k (Grassmann.barPair x y) =
      Grassmann.barPair (P := P) (Q := Q) (i := F.obj i) (j := G.obj j) (k := H.obj k) x y := by
  rw [← bi_headPair]
  apply (bi_compare ..).mpr _ x y
  intro u v
  have h := cmp_word F G H P Q (.nil j) u v
  rw [DerivedBimodule.mapIndex, BigradedDG.Morita.Bimodule.word_nil,
      BigradedDG.Morita.Bimodule.word_nil] at h
  exact h

lemma cmp_vanishesOnPositiveBars {P : BigradedDG.Morita.Bimodule A' B'}
    {Q : BigradedDG.Morita.Bimodule B' C'} {R : BigradedDG.Morita.Bimodule A' C'} {u : P ⊚ Q ⟶ R}
    (h : VanishesOnPositiveBars u) :
    VanishesOnPositiveBars (cmp F G H P Q ≫ (u.res F H).asHom) := by
  intro _ _ _ _ _ _ _ _
  rw [BigradedDG.Morita.Bimodule.comp_app, cmp_word, res_app]
  exact h _ _ _

end MoritaObj.Restriction

namespace Kernel.Restriction

open KernelPairings _root_.OAI.CategoryTheory.DG.DGCat
open MoritaObj.Restriction (leftAct_res rightAct_res mapFiber_res mapFiber_cmp cmp_vanishesOnPositiveBars)

local notation:max "★" f:arg => MoritaObj.Restriction.funOf f

variable {A B C A' B' C' : DG.DGCat}
  (F : A ⟶ A') (G : B ⟶ B') (H : C ⟶ C')

attribute [local irreducible] BigradedDG.Morita.Bimodule.comp Grassmann.map Grassmann.leftAct
  Grassmann.rightAct Kernel.actions

def isoOfComponents (P : Kernel A B) (N : MoritaObj.bimodules A B)
    (e : ∀ a b, cell P a b ≅ N.c a b)
    (l : ∀ a u b x p, Grassmann.map (e a b).hom ((KernelPairings.left P a u b).op x p) =
      leftAct N x (Grassmann.map (e u b).hom p))
    (r : ∀ a v b p y, Grassmann.map (e a b).hom ((KernelPairings.right P a v b).op p y) =
      rightAct N (Grassmann.map (e a v).hom p) y) :
    P.bimodule ≅ N :=
  bimoduleHomIso _ _ e (fun x p => by rw [leftAct_bimodule]; exact l _ _ _ x p)
    (fun p y => by rw [rightAct_bimodule]; exact r _ _ _ p y)

def restrictIso (P : Kernel A' B') : bimodule (restrict F G P) ≅ P.bimodule.res ★F ★G :=
  isoOfComponents _ _ (fun a b => Iso.refl (P.C (F.obj a, G.obj b)))
    (fun a u b x p => by
      erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id, leftAct_res,
          leftAct_bimodule]
      exact left_restrict F G P a u b x p)
    (fun a v b p y => by
      erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id, rightAct_res,
          rightAct_bimodule]
      exact right_restrict F G P a v b p y)

def restrictFiber (P : Kernel A' B') (a b) (p : Grassmann (cell P (F.obj a) (G.obj b))) :
    BimoduleFiber (P.bimodule.res ★F ★G) a b := p

lemma mapFiber_restrictIso (P : Kernel A' B') (a b) (p : Grassmann (cell P (F.obj a) (G.obj b))) :
    mapFiber (restrictIso F G P).hom a b p = restrictFiber F G P a b p :=
  Grassmann.map_id p

lemma restrictIso_nat {P P' : Kernel A' B'} (u : P ⟶ P') :
    bimoduleMap (action F G u) ≫ (restrictIso F G P').hom =
      (restrictIso F G P).hom ≫ ((bimoduleMap u).res ★F ★G).asHom := rfl

lemma restrictIso_unit :
    (diagonalIso A).hom ≫ bimoduleMap (Restriction.unit F) ≫ (restrictIso F F (diagonal A')).hom =
      MoritaObj.Restriction.unit ★F ≫ ((diagonalIso A').hom.res ★F ★F).asHom := rfl

attribute [local irreducible] mapFiber Grassmann.barPair send composePair
local infixr:80 " ⋄ " => Kernel.compose

lemma restrictIso_cmp (P : Kernel A' B') (Q : Kernel B' C') :
    Kernel.augment (restrict F G P) (restrict G H Q) ≫
      bimoduleMap (Restriction.cmp F G H P Q) ≫ (restrictIso F H (P ⋄ Q)).hom =
    BigradedDG.Morita.Bimodule.barMap (restrictIso F G P).hom (restrictIso G H Q).hom ≫
      MoritaObj.Restriction.cmp ★F ★G ★H P.bimodule Q.bimodule ≫
        ((Kernel.augment P Q).res ★F ★H).asHom := by
  refine ((vanishesOnPositiveBars_augment ..).comp _).ext
    ((cmp_vanishesOnPositiveBars _ _ _ (vanishesOnPositiveBars_augment P Q)).pre _ _) ?_
  intro a b c p q
  rw [mapFiber_comp, mapFiber_comp, mapFiber_augment, mapFiber_bimoduleMap, send_cmp,
      mapFiber_restrictIso]
  rw [mapFiber_comp, mapFiber_barMap, mapFiber_restrictIso, mapFiber_restrictIso, mapFiber_comp,
    mapFiber_cmp, mapFiber_res, mapFiber_augment]
  rfl

attribute [local irreducible] restrictIso bimodule BigradedDG.Morita.Bimodule.res
open BicategoryData DerivedHom

variable {S : Type*} {X Y : S → DG.DGCat} (f : ∀ i, X i ⟶ Y i)

def reindexToBar (Y : S → DG.DGCat) :
    LaxFunctor (bicategory.reindex Y) (MoritaObj.bicategory.reindex Y) (fun i : S => i) :=
  LaxFunctor.changeTarget (r := Y) (fun i : S => i) (toBar.reindex Y)

def icon :
    Icon ((Restriction.laxRestriction f).comp toBar) ((reindexToBar Y).comp
        (MoritaObj.Restriction.laxRestriction f)) where
  app {i j} P := ho (restrictIso (f i) (f j) P).hom
  naturality {i j P Q} u := by
    change ho (bimoduleMap (action _ _ u)) ≫ ho (restrictIso (f i) (f j) Q).hom =
      _ ≫ restrictBimodule ★(f i) ★(f j) (ho (bimoduleMap u))
    erw [restrictBimodule_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (restrictIso_nat _ _ u)
  unit i := by
    change (ho (diagonalIso (X i)).hom ≫ ho (bimoduleMap (Restriction.unit (f i)))) ≫
      ho (restrictIso (f i) (f i) _).hom =
      ho (MoritaObj.Restriction.unit ★(f i)) ≫
        restrictBimodule ★(f i) ★(f i) (ho (diagonalIso (Y i)).hom)
    rw [restrictBimodule_ho, Category.assoc, ← ho_comp, ← ho_comp, ← ho_comp]
    exact congrArg ho (restrictIso_unit (f i))
  cmp {i j k} P Q := by
    change (ho (Kernel.augment _ _) ≫ ho (bimoduleMap (Restriction.cmp (f i) (f j) (f k) P Q))) ≫
      ho (restrictIso (f i) (f k) (P ⋄ Q)).hom =
      MoritaObj.bicategory.map (ho (restrictIso (f i) (f j) P).hom) (ho (restrictIso (f j) (f k) Q).hom) ≫
        ho (MoritaObj.Restriction.cmp _ ★(f j) _ _ _) ≫
          restrictBimodule ★(f i) ★(f k) (ho (Kernel.augment P Q))
    rw [Category.assoc, MoritaObj.map_ho, restrictBimodule_ho,
      ← ho_comp, ← ho_comp, ← ho_comp]
    erw [← ho_comp]
    exact congrArg ho (restrictIso_cmp (f i) (f j) (f k) P Q)

lemma restrictIso_naturality {P Q : Kernel A' B'} (u : DerivedHom P Q) :
    (toBimodules_homotopical A B).map ((DGModule.homotopical_pull (onPair F G)).map u) ≫
        ho (restrictIso F G Q).hom =
      ho (restrictIso F G P).hom ≫ restrictBimodule ★F ★G
        ((toBimodules_homotopical A' B').map u) := by
  refine HoAction.natural
    ((DGModule.homotopical_pull (onPair F G)).hoAction.trans (toBimodules_homotopical A B).hoAction)
    ((toBimodules_homotopical A' B').hoAction.trans (BigradedDG.Morita.Bimodule.pull_derives ★F ★G).hoAction)
    (fun R => ho (restrictIso F G R).hom) ?_ u
  intro X Y f
  change (toBimodules_homotopical A B).map ((DGModule.homotopical_pull (onPair F G)).map (ho f)) ≫
    _ =
    _ ≫ restrictBimodule ★F ★G ((toBimodules_homotopical A' B').map (ho f))
  erw [(DGModule.homotopical_pull (onPair F G)).map_ho f,
    (toBimodules_homotopical A B).map_ho, (toBimodules_homotopical A' B').map_ho f, restrictBimodule_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (restrictIso_nat F G f)

/-- On derived categories, the comparison as a natural isomorphism. -/
def derivedRestrictIso :
    (DGModule.homotopical_pull (onPair F G)).lift ⋙ (derivedEquivalence A B).functor ≅
      (derivedEquivalence A' B').functor ⋙ (BigradedDG.Morita.Bimodule.pull_derives ★F ★G).lift :=
  NatIso.ofComponents
    (fun P => (WeakEq.iso (restrictIso F G P.obj).hom).isoHo)
    (fun u => restrictIso_naturality F G u)

end Kernel.Restriction

end

end OAI.CategoryTheory.DG
