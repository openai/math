import OAI.CategoryTheory.BigradedDG.Morita.Braiding
import OAI.CategoryTheory.BigradedDG.Morita.RestrictedPairings
import OAI.CategoryTheory.BigradedDG.Morita.SplitKernels
import OAI.Geometry.ExoticSphere.Charge.DiagonalModule
import OAI.Geometry.ExoticSphere.Charge.MatchingAction

/-!
We identify the reverse diagonal with a regular module over the opposite algebra and compare
external products.
-/
open scoped OAI.CategoryTheory.BigradedDG.Morita
open scoped OAI.CategoryTheory
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

/-!
## Reverse diagonal

`reverseDiagonal` splits to regular on the opposite.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B : Morita.DGAlgebra} {X Y : PointedCategory}

lemma fold_order {p q : KernelClass (X.tensor Y) atObjectUnit} (h : p.split ≪ᶜ q.split) :
    p ≪ᶜ q := by
  induction p using KernelClass.ind with | pt x =>
  induction q using KernelClass.ind with | pt y =>
  rw [← KernelClass.split_eq, ← KernelClass.split_eq] at h
  obtain ⟨f⟩ := KernelClass.refines_iff.mp h
  exact KernelClass.refines (x.equivUnsplitSplit.toPointedMap.trans
      (f.unsplit.trans y.equivUnsplitSplit.symm.toPointedMap))

def pointedReverseDiagonal (X : PointedCategory) :
    Morita.PointedLeftModule (X.A.op ⊠ X.A) (X.basepoint, X.basepoint) :=
  (X.A.op.identity.pointedAt X.basepoint).unsplit

lemma pointedReverseDiagonal_split (X : PointedCategory) :
    KernelClass.split (X := X.op) (Y := X) (pointedReverseDiagonal X).kernelClass =
      KernelClass.unit X.op := by
  rw [pointedReverseDiagonal, ← KernelClass.split_eq]
  exact (KernelClass.eq_of (X.A.op.identity.pointedAt X.basepoint).equivSplitUnsplit).symm

def markedReverseDiagonal (A : Morita.DGAlgebra) : Morita.PointedLeftModule (A.op ▪ A) () :=
  restrictProduct (pointedReverseDiagonal (alg A))

def reverseDiagonal (A : Morita.DGAlgebra) : MarkedClass (A.op ▪ A) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  (markedReverseDiagonal A).toPointedAlgebraHom

lemma asMarkedClass_reverseDiagonal (A : Morita.DGAlgebra) :
    (reverseDiagonal A).asMarkedClass = (tensorComparison A.op A).kernel ≫ᶜ
      (pointedReverseDiagonal (alg A)).kernelClass :=
  (PointedFunctor.kernel_restrict ((A.op ⊠ A).inclusionFunctor _) ()
      (pointedReverseDiagonal (alg A))).symm

lemma pointedReverseDiagonal_frame (v : PointedFunctor X Y) :
    (((v.op.tensor v).kernel) ≫ᶜ (pointedReverseDiagonal Y).kernelClass).split =
      v.op.kernel ≫ᶜ v.op.rightAdjoint := by
  erw [PointedFunctor.kernel_tensor, KernelClass.split_mix, pointedReverseDiagonal_split,
      KernelClass.unit_compose, PointedFunctor.rightAdjoint_op]

lemma pointedReverseDiagonal_seq (v : PointedFunctor X Y) :
    (pointedReverseDiagonal X).kernelClass ≪ᶜ (v.op.tensor v).kernel ≫ᶜ
      (pointedReverseDiagonal Y).kernelClass := by
  refine fold_order (X := X.op) (Y := X) ?_
  erw [pointedReverseDiagonal_split, pointedReverseDiagonal_frame]
  exact PointedFunctor.admitsUnit _

lemma pointedReverseDiagonal_ff (v : PointedFunctor X Y) (hv : v.FullyFaithful) :
    (pointedReverseDiagonal X).kernelClass = (v.op.tensor v).kernel ≫ᶜ
      (pointedReverseDiagonal Y).kernelClass := by
  refine (KernelClass.split_bijective (X := X.op) (Y := X)).injective ?_
  erw [pointedReverseDiagonal_split, pointedReverseDiagonal_frame,
      ((PointedFunctor.fullyFaithful_op _).mpr hv).kernel_rightAdjoint]

lemma reverseDiagonal_next (f : Morita.AlgebraMorphismClass A B) :
    ((f.opposite.tensor f).pointedClass ⋈ₘ reverseDiagonal B).asMarkedClass =
      (tensorComparison A.op A).kernel ≫ᶜ (f.asPointedFunctor.op.tensor
          f.asPointedFunctor).kernel ≫ᶜ
      (pointedReverseDiagonal (alg B)).kernelClass := by
  have e :=
    congrArg PointedFunctor.kernel (f.opposite.asPointedFunctor.tensor
        f.asPointedFunctor).onBasepointEnd_basepointInclusion
  erw [PointedFunctor.onBasepointEnd_tensor, PointedFunctor.onBasepointEnd_asPointedFunctor,
      PointedFunctor.onBasepointEnd_asPointedFunctor, PointedFunctor.kernel_compose,
    PointedFunctor.kernel_compose, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_mapsTo] at e
  erw [MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_quasiFunctorClass,
      asMarkedClass_reverseDiagonal, ← KernelClass.assoc, e, KernelClass.assoc]

lemma reverseDiagonal_le (f : Morita.AlgebraMorphismClass A B) :
    reverseDiagonal A ≤ (f.opposite.tensor f).pointedClass ⋈ₘ reverseDiagonal B := by
  change (reverseDiagonal A).asMarkedClass ≪ᶜ MarkedClass.asMarkedClass _
  erw [asMarkedClass_reverseDiagonal, reverseDiagonal_next]
  exact (pointedReverseDiagonal_seq f.asPointedFunctor).prepend _

private lemma ff_as {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    f.asPointedFunctor.FullyFaithful := by
  induction f using ind with | ofAlgebraClass F =>
  rw [asPointedFunctor_ofMorphism, PointedFunctor.fullyFaithful_pointedFunctor]
  exact (ofMorphism_isIso _).mp h

lemma reverseDiagonal_iso {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    reverseDiagonal A = (f.opposite.tensor f).pointedClass ⋈ₘ reverseDiagonal B := by
  apply MarkedClass.asMarkedClass_bij.injective
  erw [asMarkedClass_reverseDiagonal, reverseDiagonal_next, ← pointedReverseDiagonal_ff _ (ff_as h)]

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG.Grassmann

abbrev scalar (A : Morita.DGAlgebra) := GrassmannHom A.toCategory () ()

abbrev supportClasses (p : Morita.PointedLeftModule A ()) := Grassmann (p.bimodule.c () ())

abbrev moduleComplex (p : Morita.PointedLeftModule A ()) := p.bimodule.c () ()

def send (f : A ⟶ B) (x : scalar A) : scalar B :=
  via (B := B.toCategory) f x

def spread (a : scalar A) (b : scalar B) : scalar (A ▪ B) :=
  tensorHom (A := A.toCategory) (B := B.toCategory) a b

def respond (p : Morita.PointedLeftModule A ()) (a : scalar A) (x : supportClasses p) :
    supportClasses p :=
  Grassmann.leftAct p.bimodule (i := ()) (i' := ()) (j := ()) a x

lemma class_eq_of_quasiIso (p : Morita.PointedLeftModule A ()) (q : Morita.PointedLeftModule B ())
    (f : A ⟶ B) (e : moduleComplex p ⟶ moduleComplex q)
    (we : CochainMap.QuasiIso e) (one : mapH e p.point = q.point)
    {U V : Type} {a : U → scalar A} {x : V → supportClasses p}
    (sa : Determining a) (sx : Determining x)
    (h : ∀ u v, Grassmann.map e (respond p (a u) (x v)) =
      respond q (Diagonal.send f (a u)) (Grassmann.map e (x v))) :
    p.toPointedAlgebraHom = (OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor f).pointedClass ⋈ₘ q.toPointedAlgebraHom := by
  let r := q.restrict f (.id _) () ()
  have m (b : scalar A) (y : supportClasses p) :
      Grassmann.map e (respond p b y) = respond r b (Grassmann.map e y) := by
    refine sa ((evenLinear_map e).comp (evenLinear_leftAct_left (P := p.bimodule) y))
      (evenLinear_leftAct_left (P := r.bimodule) (Grassmann.map e y)) (fun u => ?_) b
    refine sx ((evenLinear_map e).comp (evenLinear_leftAct_right p.bimodule (a u)))
      ((evenLinear_leftAct_right r.bimodule (a u)).comp (evenLinear_map e)) (fun v => ?_) y
    exact (h u v).trans
      (leftAct_restrict q.bimodule f (.id _) _ _).symm
  let d : p.bimodule ⟶ r.bimodule :=
    bimoduleHom p.bimodule r.bimodule (fun _ _ => e) (fun b y => m b y)
      (fun y b => rightAct_naturality _ _ _ _ _)
  erw [OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.pointedClass_ofFunctor, ← graphClass_ho, ← markedClass_resL]
  exact MarkedClass.eq_of ⟨d.toDerivedIso (fun _ _ => we), by erw [Morita.BimoduleMap.toDerivedIso_h]; exact one⟩

lemma unison_aux (s t : Cochain) (eq : s = t)
    (z : Morita.Cohomology s) (w : Morita.Cohomology t) (zw : HEq z w)
    {U V : Type} (b : V → Grassmann s) (c : V → Grassmann t) (bc : ∀ v, HEq (b v) (c v))
    (l : U → Grassmann s → Grassmann s) (r : U → Grassmann t → Grassmann t)
    (h : ∀ u v, HEq (l u (b v)) (r u (c v))) :
    ∃ e : s ⟶ t, CochainMap.QuasiIso e ∧ mapH e z = w ∧
      ∀ u v, Grassmann.map e (l u (b v)) = r u (Grassmann.map e (b v)) := by
  subst t
  refine ⟨𝟙 _, CochainMap.quasiIso_id _, ?_, ?_⟩
  · erw [mapH_id]
    exact eq_of_heq zw
  · intro u v; rw [Grassmann.map_id, Grassmann.map_id, eq_of_heq (h u v), eq_of_heq (bc v)]

lemma class_eq_of_heq (p : Morita.PointedLeftModule A ()) (q : Morita.PointedLeftModule B ())
    (f : A ⟶ B)
    (eq : moduleComplex p = moduleComplex q) (one : HEq p.point q.point)
    {U V : Type} {a : U → scalar A} {x : V → supportClasses p}
    (sa : Determining a) (sx : Determining x) (y : V → supportClasses q)
    (xy : ∀ v, HEq (x v) (y v))
    (h : ∀ u v, HEq (respond p (a u) (x v))
      (respond q (Diagonal.send f (a u)) (y v))) :
    p.toPointedAlgebraHom = (OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor f).pointedClass ⋈ₘ q.toPointedAlgebraHom := by
  obtain ⟨e, we, m, h⟩ := unison_aux _ _ eq p.point q.point one x y xy
    (fun u => respond p (a u)) (fun u => respond q (Diagonal.send f (a u))) h
  exact class_eq_of_quasiIso _ _ _ e we m sa sx h

lemma spans_id (W : Cochain) : Determining (id : Grassmann W → Grassmann W) :=
  fun _ _ h => h

lemma spans_pair (A B : Morita.DGAlgebra) :
    Determining (fun u : scalar A × scalar B => spread u.1 u.2) :=
  pair_determining

lemma spans_triple (A B C : Morita.DGAlgebra) :
    Determining (fun u : (scalar A × scalar B) × scalar C =>
      spread (spread u.1.1 u.1.2) u.2) := by
  intro _ f g hf hg h
  refine spans_pair (A ▪ B) C hf hg (fun ⟨x, y⟩ => ?_)
  exact spans_pair A B (hf.comp (evenLinear_pair_left y)) (hg.comp (evenLinear_pair_left y))
    (fun u => h (u, y)) x

lemma markedReverseDiagonal_supportClasses (a b x : scalar A) :
    respond (markedReverseDiagonal A) (spread (Grassmann.op a : scalar A.op) b) x =
      (b ⋄ₛ x ⋄ₛ a : scalar A) := by
  have h := Morita.Bimodule.leftAction_unsplit (A := A.op) (B := A)
    A.op.diagonal (i := ()) (i' := ()) (j := ()) (j' := ()) (Grassmann.op a) b x
  change _ = Grassmann.op a ⋄ₛ (Grassmann.op x ⋄ₛ Grassmann.op b) at h
  erw [← Grassmann.op_mul b x, ← Grassmann.op_mul (b ⋄ₛ x) a, Grassmann.mul_assoc] at h
  exact h

lemma marked_supportClasses (a b x : scalar A) :
    respond (marked A) (spread b (Grassmann.op a : scalar A.op)) x =
      (b ⋄ₛ x ⋄ₛ a : scalar A) :=
  lact_unreducedDiagonal b a x

lemma braid_spread (a : scalar A) (b : scalar B) :
    Diagonal.send (β_ A B).hom (spread a b) = spread b a :=
  via_braiding a b

attribute [local irreducible] respond Diagonal.send spread Grassmann.mul

lemma class_eq_of_common_complex (p : Morita.PointedLeftModule A ())
    (q : Morita.PointedLeftModule B ()) (f : A ⟶ B)
    {U V : Type} {a : U → scalar A} (sa : Determining a)
    (W : Cochain) (z : Morita.Cohomology W) (x : V → Grassmann W) (sx : Determining x)
      (b : U → V → Grassmann W)
    (wp : moduleComplex p = W) (wq : moduleComplex q = W)
    (zp : HEq p.point z) (zq : HEq q.point z)
    (y : V → supportClasses p) (t : V → supportClasses q)
    (xy : HEq y x) (xt : HEq t x)
    (bp : ∀ u v, HEq (respond p (a u) (y v)) (b u v))
    (bq : ∀ u v, HEq (respond q (Diagonal.send f (a u)) (t v)) (b u v)) :
    p.toPointedAlgebraHom = (OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor f).pointedClass ⋈ₘ q.toPointedAlgebraHom := by
  subst W
  rw [eq_of_heq xy] at bp
  refine class_eq_of_heq _ _ _ wq.symm (zp.trans zq.symm) sa sx t ?_
    (fun u v => (bp u v).trans (bq u v).symm)
  have e (s t : Cochain) (h : s = t) (a : V → Grassmann s) (c : V → Grassmann t)
      (k : HEq a c) (v) : HEq (a v) (c v) := by subst t; rw [eq_of_heq k]
  exact e _ _ wq.symm _ _ xt.symm

lemma reverseDiagonal_chord (A) :
    reverseDiagonal A = (braiding A.op A).pointedClass ⋈ₘ diagonalClass A := by
  refine class_eq_of_common_complex (markedReverseDiagonal A) (marked A) (β_ A.op A).hom
    (spans_pair A.op A)
    (A.homComplex () ()) (A.one ()) _root_.id (spans_id _) (fun u x =>
      u.2 ⋄ₛ (show scalar A from x) ⋄ₛ (show scalar A from u.1))
    rfl rfl .rfl .rfl (fun x => x) (fun x => x) .rfl .rfl ?_ ?_
  · exact fun u x => heq_of_eq (markedReverseDiagonal_supportClasses (A := A) u.1 u.2 x)
  · intro u x; erw [braid_spread]; exact heq_of_eq (marked_supportClasses (A := A) u.1 u.2 x)

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

/-! External pairs and restricted monoidality of the reverse diagonal. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}

def regularClass (A : Morita.DGAlgebra) : MarkedClass A OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  adjointClass (ho (A.scalar ()))

lemma identityLeft_eq_regularClass : A.identity.pointedBimodule.left.toPointedAlgebraHom = regularClass A := by
  unfold Morita.PointedBimodule.left
  erw [markedClass_resR]
  exact MarkedClass.unit_compose _

def externalProduct (p : MarkedClass A Morita.scalarAlgebra)
    (q : MarkedClass B Morita.scalarAlgebra) :
    MarkedClass (A ▪ B) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  p.tensor q ⋈ₘ regularClass _

lemma externalProduct_toPointedAlgebraHom (p : Morita.PointedLeftModule A ()) (q : Morita.PointedLeftModule B ()) :
    externalProduct p.toPointedAlgebraHom q.toPointedAlgebraHom =
      (Morita.tensorLeftModules p q).toPointedAlgebraHom := by
  rw [externalProduct, MarkedClass.tensor_eq]
  exact (markedClass_resR (p.tensor q) _).symm

lemma externalProduct_seq (f : Morita.AlgebraMorphismClass A C)
    (g : Morita.AlgebraMorphismClass B D) (p : MarkedClass C Morita.scalarAlgebra)
    (q : MarkedClass D Morita.scalarAlgebra) :
    (f.tensor g).pointedClass ⋈ₘ externalProduct p q = externalProduct (f.pointedClass ⋈ₘ p)
      (g.pointedClass ⋈ₘ q) := by
  rw [OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.pointedClass_tensor, externalProduct, ← MarkedClass.assoc, MarkedClass.tensor_compose,
      externalProduct]

def diagonalExtension (A B) : Morita.AlgebraMorphismClass ((A.op ▪ A) ▪ B) ((A ▪ B).op ▪ (A ▪ B)) :=
  associator A.op A B ≫ₜ (Morita.includeLeft A B).algebraClass.opposite.tensor (.id _)

open OAI.CategoryTheory.DG.Grassmann

private def reflection (A B : Morita.DGAlgebra) : Morita.DGFunctor (A ⊠ B) (A ▪ B) where
  obj _ := ()
  map _ _ := .id _
  map_comp _ _ := rfl
  map_unit _ := rfl

private def firstInclusion (A B : Morita.DGAlgebra) : A ⟶ A ▪ B :=
  (reflection A B).comp (A.leftFactor B ())

private def lastInclusion (A B : Morita.DGAlgebra) : B ⟶ A ▪ B :=
  (reflection A B).comp (A.rightFactor B ())

private lemma includeLeft_eq_of_firstInclusion (A B) :
    (Morita.includeLeft A B).algebraClass = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (firstInclusion A B) := rfl

private lemma includeRight_eq_of_lastInclusion (A B) :
    (Morita.includeRight A B).algebraClass = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (lastInclusion A B) := rfl

private def extendDiagonal (A B : Morita.DGAlgebra) : ((A.op ▪ A) ▪ B) ⟶ ((A ▪ B).op ▪ (A ▪ B)) :=
  (α_ A.op A B).hom ≫ (Morita.DGAlgebra.opp.map (firstInclusion A B) ⊗ₘ 𝟙 (A ▪ B))

private lemma diagonalExtension_eq_ofFunctor (A B) :
    diagonalExtension A B = OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofFunctor (extendDiagonal A B) := by
  rw [diagonalExtension, includeLeft_eq_of_firstInclusion, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_ofFunctor, ← ofFunctor_id]
  erw [← ofFunctor_tensor (Morita.DGAlgebra.opp.map (firstInclusion A B)) (𝟙 (A ▪ B))]
  exact (ofFunctor_comp (A := (A.op ▪ A) ▪ B) (B := A.op ▪ (A ▪ B))
    (C := (A ▪ B).op ▪ (A ▪ B))
    (α_ A.op A B).hom (Morita.DGAlgebra.opp.map (firstInclusion A B) ⊗ₘ 𝟙 (A ▪ B))).symm

def neg (x : scalar A) : scalar A.op := x

def un (x : scalar A.op) : scalar A := x

def scale (A) : scalar A := ident A.toCategory ()

private lemma firstInclusion_send (a : scalar A) :
    Diagonal.send (firstInclusion A B) a = spread a (Diagonal.scale B) :=
  via_fst B () a

private lemma lastInclusion_send (b : scalar B) :
    Diagonal.send (lastInclusion A B) b = spread (Diagonal.scale A) b :=
  via_snd A () b

lemma send_seq (f : A ⟶ B) (g : B ⟶ C) (x : scalar A) :
    Diagonal.send (f ≫ g) x = Diagonal.send g (Diagonal.send f x) :=
  via_comp (B := B.toCategory) (C := C.toCategory) f g x

lemma send_id (x : scalar A) :
    Diagonal.send (𝟙 A) x = x :=
  via_id x

lemma send_neg (f : A ⟶ B) (x : scalar A) :
    Diagonal.send (Morita.DGAlgebra.opp.map f) (neg x) = neg (Diagonal.send f x) :=
  via_opp_op (B := B.toCategory) f x

lemma send_tensor (f : A ⟶ C) (g : B ⟶ D) (a : scalar A) (b : scalar B) :
    Diagonal.send (f ⊗ₘ g) (spread a b) = spread (Diagonal.send f a) (Diagonal.send g b) :=
  via_tensorHom (C := C.toCategory) (D := D.toCategory) f g a b

lemma send_arc (a : scalar A) (b : scalar B) (c : scalar C) :
    Diagonal.send (α_ A B C).hom (spread (spread a b) c) = spread a (spread b c) :=
  via_associator a b c

attribute [local irreducible] Diagonal.send spread in
private lemma extendDiagonal_send (a c : scalar A) (b : scalar B) :
    Diagonal.send (extendDiagonal A B) (spread (spread (neg a) c) b) =
      spread (neg (spread a (Diagonal.scale B))) (spread c b) := by
  erw [extendDiagonal, send_seq, send_arc (neg a) c b, send_tensor, Diagonal.send_id, send_neg,
      firstInclusion_send]

abbrev regularModule (A : Morita.DGAlgebra) := A.identity.pointedBimodule.left

lemma regularModule_action (a x : scalar A) :
    respond (regularModule A) a x = a ⋄ₛ x := rfl

def unreducedDiagonalPair {p : Morita.PointedLeftModule A ()} {q : Morita.PointedLeftModule B ()}
    (x : supportClasses p) (y : supportClasses q) :
    supportClasses (Morita.tensorLeftModules p q) := Grassmann.pair x y

lemma response_pair (p : Morita.PointedLeftModule A ()) (q : Morita.PointedLeftModule B ())
    (a : scalar A) (b : scalar B) (x : supportClasses p) (y : supportClasses q) :
    respond (Morita.tensorLeftModules p q) (spread a b) (unreducedDiagonalPair x y) =
      unreducedDiagonalPair (respond p a x) (respond q b y) :=
  bi_tensor_pair (p.bimodule.pairLeft ..) (q.bimodule.pairLeft ..) a b x y

lemma spread_mul (a c : scalar A) (b d : scalar B) :
    spread a b ⋄ₛ spread c d = spread (a ⋄ₛ c) (b ⋄ₛ d) :=
  bi_tensor_pair (A.toCategory.comp ..) (B.toCategory.comp ..) a b c d

lemma mul_scale (a : scalar A) : a ⋄ₛ Diagonal.scale A = a := mul_ident a

attribute [local irreducible] Diagonal.send respond Grassmann.mul

lemma pairHEq {S T X Y : Cochain} (e : S = X) (f : T = Y) (s : Grassmann S) (t : Grassmann T)
    (x : Grassmann X) (y : Grassmann Y) (a : HEq s x) (b : HEq t y) :
    HEq (Grassmann.pair s t) (Grassmann.pair x y) := by
  subst X; subst Y
  rw [eq_of_heq a, eq_of_heq b]

lemma diagonal_pair_heq (x : scalar A) (y : scalar B) :
    HEq (unreducedDiagonalPair (p := markedReverseDiagonal A) (q := regularModule B) x y)
      (spread x y) :=
  pairHEq (S := moduleComplex (markedReverseDiagonal A)) (T := moduleComplex (regularModule B))
    (X := A.homComplex () ()) (Y := B.homComplex () ()) rfl rfl _ _ x y .rfl .rfl

lemma heq_of_components {X Y W : Type} (e : Y = W) (f : X → Y) (g : X → W)
    (h : ∀ x, HEq (f x) (g x)) : HEq f g := by
  subst W
  exact heq_of_eq (funext fun x => eq_of_heq (h x))

attribute [local irreducible] unreducedDiagonalPair spread

lemma reverseDiagonal_diagonalExtension (A B) :
    externalProduct (reverseDiagonal A) (regularClass B) = (diagonalExtension A B).pointedClass ⋈ₘ
      reverseDiagonal (A ▪ B) := by
  rw [← identityLeft_eq_regularClass, diagonalExtension_eq_ofFunctor, reverseDiagonal, externalProduct_toPointedAlgebraHom,
      reverseDiagonal]
  refine class_eq_of_common_complex (Morita.tensorLeftModules (markedReverseDiagonal A)
      (regularModule B)) (markedReverseDiagonal (A ▪ B)) (extendDiagonal A B)
    (spans_triple A.op A B) ((A ▪ B).homComplex () ()) ((A ▪ B).one ())
    (fun z : scalar A × scalar B => spread z.1 z.2) (spans_pair A B)
    (fun u z => spread (u.1.2 ⋄ₛ z.1 ⋄ₛ un u.1.1) (u.2 ⋄ₛ z.2))
    rfl rfl .rfl .rfl (fun z => unreducedDiagonalPair (p := markedReverseDiagonal A) (q := regularModule B) z.1 z.2)
    (fun z => spread z.1 z.2)
    ?_ .rfl ?_ ?_
  · exact heq_of_components (Y := supportClasses (Morita.tensorLeftModules (markedReverseDiagonal A)
          (regularModule B))) (W := scalar (A ▪ B))
      (X := scalar A × scalar B)
      rfl (fun z => unreducedDiagonalPair (p := markedReverseDiagonal A) (q := regularModule B) z.1 z.2)
      (fun z => spread z.1 z.2) (fun z => diagonal_pair_heq z.1 z.2)
  · rintro ⟨⟨a, c⟩, b⟩ ⟨x, y⟩
    erw [response_pair, markedReverseDiagonal_supportClasses (un a), regularModule_action]
    exact diagonal_pair_heq ..
  · rintro ⟨⟨a, c⟩, b⟩ ⟨x, y⟩
    erw [extendDiagonal_send (un a), markedReverseDiagonal_supportClasses
        (spread (un a) (Diagonal.scale B)), spread_mul,
      spread_mul, mul_scale]

lemma reverseDiagonal_positive (A) :
    regularClass A = (Morita.includeRight A.op A).algebraClass.pointedClass ⋈ₘ reverseDiagonal
      A := by
  rw [← identityLeft_eq_regularClass, includeRight_eq_of_lastInclusion, reverseDiagonal]
  refine class_eq_of_common_complex (regularModule A) (markedReverseDiagonal A)
    (lastInclusion A.op A)
    (spans_id (A.homComplex () ())) (A.homComplex () ()) (A.one ())
    _root_.id (spans_id _) (fun (a x : scalar A) => a ⋄ₛ x)
    rfl rfl .rfl .rfl (fun x => x) (fun x => x) .rfl .rfl
    (fun a x => heq_of_eq (regularModule_action a x)) ?_
  intro a x
  erw [lastInclusion_send, markedReverseDiagonal_supportClasses (Diagonal.scale A), mul_scale]
  rfl

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D X Y M N : Morita.DGAlgebra}

attribute [local irreducible] Morita.includeRight Morita.includeLeft reverseDiagonal regularClass
  externalProduct pointedClass
  Morita.DGAlgebra.tensor associator Morita.AlgebraMorphismClass.tensor comp MarkedClass.compose

lemma regularClass_iso {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    f.pointedClass ⋈ₘ regularClass B = regularClass A := by
  erw [reverseDiagonal_positive, ← MarkedClass.assoc, ← pointedClass_comp,
    ← last_tensor f.opposite f, pointedClass_comp, MarkedClass.assoc, ← reverseDiagonal_iso h, ← reverseDiagonal_positive]

def twistedDiagonal (r : Morita.AlgebraMorphismClass A B.op) : MarkedClass (A ▪ B) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  (r.tensor (.id _)).pointedClass ⋈ₘ reverseDiagonal B

def regrouping (i : Morita.AlgebraMorphismClass A X) (j : Morita.AlgebraMorphismClass (B ▪ C) Y) :
    Morita.AlgebraMorphismClass ((A ▪ B) ▪ C) (X ▪ Y) :=
  associator A B C ≫ₜ i.tensor j

private lemma regrouping_comp (r : Morita.AlgebraMorphismClass A B.op)
    (s : Morita.AlgebraMorphismClass X Y.op)
    (i : Morita.AlgebraMorphismClass A X) (j : Morita.AlgebraMorphismClass (B ▪ C) Y)
    (sq : i ≫ₜ s = r ≫ₜ ((Morita.includeLeft B C).algebraClass ≫ₜ j).opposite) :
    regrouping i j ≫ₜ s.tensor (.id _) =
      (r.tensor (.id _)).tensor (.id _) ≫ₜ diagonalExtension B C ≫ₜ j.opposite.tensor j := by
  rw [regrouping, assoc, ← tensor_comp, comp_id, sq, opposite_comp, diagonalExtension,
    assoc (associator B.op _ _), ← assoc _ (associator B.op _ _), associator_natural,
    tensor_id, assoc, ← tensor_comp, id_comp, ← tensor_comp, id_comp]

lemma regrouping_comp_diagonal (r : Morita.AlgebraMorphismClass A B.op)
    (s : Morita.AlgebraMorphismClass X Y.op)
    (i : Morita.AlgebraMorphismClass A X) (j : Morita.AlgebraMorphismClass (B ▪ C) Y)
    (sq : i ≫ₜ s = r ≫ₜ ((Morita.includeLeft B C).algebraClass ≫ₜ j).opposite)
    (plus : j.IsIso) :
    (regrouping i j).pointedClass ⋈ₘ twistedDiagonal s = externalProduct (twistedDiagonal r)
      (regularClass C) := by
  erw [twistedDiagonal, ← MarkedClass.assoc, ← pointedClass_comp, regrouping_comp r s i j sq,
      pointedClass_comp, pointedClass_comp, MarkedClass.assoc,
    MarkedClass.assoc, ← reverseDiagonal_iso plus, ← reverseDiagonal_diagonalExtension, externalProduct_seq, pointedClass_id, MarkedClass.unit_compose]
  rfl

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule ExteriorAction
  OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
open Collar Incidence
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}

private lemma regularClass_eq (B) :
    regularClass B = (Morita.AlgebraBimodule.rightScalar B).toPointedAlgebraHom := by
  obtain ⟨e, _⟩ := Morita.AlgebraBimodule.comp_rightScalar B.identity.pointedBimodule
  erw [← identityLeft_eq_regularClass, MarkedClass.eq_of e, MarkedClass.comp_eq]
  exact MarkedClass.unit_compose _

private lemma distinguishedClass_pointedKernel_comp (F : Morita.AlgebraMorphism A B)
    (P : Morita.AlgebraBimodule.Marked B C) :
    (F.pointedKernel.comp P).distinguishedClass = F.insertMark P P.distinguishedClass := rfl

def leftActionAtMark (i : Morita.AlgebraMorphismClass B C) (G : Morita.AlgebraBimodule.Marked C D)
    (b : B.cohomHom () ()) :=
  G.leftAction (i.onCohomology b) G.distinguishedClass

def rightActionAtMark (P : Morita.AlgebraBimodule.Marked A B) (b : B.cohomHom () ()) :=
  P.leftVal (P.rightAction P.distinguishedClass b)

lemma exists_firstFactor_equiv (F : Morita.AlgebraMorphism A B) :
    ∃ e : Morita.PointedEquivalence (F.pointedKernel.comp (Morita.AlgebraBimodule.rightScalar B))
      F.pointedKernel.left,
      ∀ b, e.MapsTo (F.insertMark _ ((Morita.AlgebraBimodule.rightScalar B).leftAction b
            (Morita.AlgebraBimodule.rightScalar B).distinguishedClass))
        (rightActionAtMark F.pointedKernel b) := by
  obtain ⟨e, h⟩ := Morita.AlgebraBimodule.comp_rightScalar F.pointedKernel
  refine ⟨e.symm, fun b => ?_⟩
  have t := (h (F.pointedKernel.rightAction F.pointedKernel.distinguishedClass b)).symm
  have k :
      F.pointedKernel.pairClasses (Morita.AlgebraBimodule.rightScalar B)
        (F.pointedKernel.rightAction F.pointedKernel.distinguishedClass b)
        (Morita.AlgebraBimodule.rightScalar B).distinguishedClass =
      F.insertMark _ ((Morita.AlgebraBimodule.rightScalar B).leftAction b (Morita.AlgebraBimodule.rightScalar B).distinguishedClass) :=
    Morita.barPairing_balance ..
  rwa [k] at t

lemma substitute {μ ν : Morita.AlgebraMorphism A B} (h : μ.algebraClass = ν.algebraClass)
    (G : Morita.AlgebraBimodule.Marked B C) :
    ∃ e : Morita.PointedEquivalence (μ.pointedKernel.comp G) (ν.pointedKernel.comp G),
      ∀ x, e.MapsTo (μ.insertMark G x) (ν.insertMark G x) := by
  obtain ⟨p⟩ := ofMorphism_eq.mp h
  let f : Morita.PointedEquivalence μ.pointedKernel ν.pointedKernel := p.pointedBimodule ()
  refine ⟨f.append _, fun x => ?_⟩
  rw [μ.insertMark_fn, ν.insertMark_fn]
  exact f.mapsTo_mark.append G x

private lemma leftAction_pointedKernel_comp (i : Morita.AlgebraMorphism B C) (G : Morita.PointedLeftModule C ())
    (b : B.cohomHom () ()) :
    (i.pointedKernel.comp G).leftAction b (i.pointedKernel.comp G).distinguishedClass =
      i.insertMark G (leftActionAtMark i.algebraClass G b) := by
  rw [distinguishedClass_pointedKernel_comp]
  exact (i.insertMark_sourceAction G b _).symm

attribute [local irreducible] Morita.QuasiFunctor.insertMark rightActionAtMark leftActionAtMark
  Morita.QuasiFunctor.compose Morita.PointedZigzag.MapsTo

def LiftsWithAction (i : Morita.AlgebraMorphismClass B C) (F : Morita.AlgebraMorphism A B)
    (μ : Morita.AlgebraMorphism A C) (G : Morita.PointedLeftModule C ()) :
    Prop :=
  ∃ e : Morita.PointedEquivalence (μ.pointedKernel.comp G) F.pointedKernel.left,
    ∀ b, e.MapsTo (μ.insertMark G (leftActionAtMark i G b)) (rightActionAtMark F.pointedKernel b)

lemma liftsWithAction (i : Morita.AlgebraMorphismClass B C) (F : Morita.AlgebraMorphism A B)
    (μ : Morita.AlgebraMorphism A C) (G : Morita.PointedLeftModule C ())
    (seq : μ.algebraClass = F.algebraClass ≫ₜ i) (wall : i.pointedClass ⋈ₘ G.toPointedAlgebraHom =
        regularClass B) :
    LiftsWithAction i F μ G := by
  induction i using ind with | ofAlgebraClass g =>
  obtain ⟨e, h⟩ := exists_firstFactor_equiv F
  have eq :
      (g.pointedKernel.comp G).toPointedAlgebraHom =
        (Morita.AlgebraBimodule.rightScalar B).toPointedAlgebraHom :=
    wall.trans (regularClass_eq B)
  obtain ⟨k⟩ := MarkedClass.eq_iff.mp eq
  obtain ⟨a, ha⟩ := F.insertMarkThen g G
  obtain ⟨m, hm⟩ := substitute (seq.trans (ofMorphism_comp F g).symm) G
  refine ⟨m.trans (a.symm.trans ((k.prepend F.pointedKernel).trans e)), fun b => ?_⟩
  have d := k.mapsTo_mark.leftAction b
  rw [leftAction_pointedKernel_comp] at d
  exact (hm _).trans ((ha _).symm.trans ((d.insert_point F).trans (h b)))

private lemma rightActionAtMark_span (F : Morita.AlgebraMorphism A B) :
    Function.Surjective (rightActionAtMark F.pointedKernel) := by
  unfold rightActionAtMark
  exact F.pointedKernel.leftVal.surjective.comp (F.universal () ()).surjective

lemma LiftsWithAction.span {i : Morita.AlgebraMorphismClass B C} {F : Morita.AlgebraMorphism A B}
    {μ : Morita.AlgebraMorphism A C} {G : Morita.PointedLeftModule C ()}
    (h : LiftsWithAction i F μ G) :
    Function.Surjective (leftActionAtMark i G) := by
  obtain ⟨e, h⟩ := h
  intro x
  obtain ⟨b, s⟩ := rightActionAtMark_span F (e.onCohomology (μ.insertMark G x))
  exact ⟨b, (μ.insertMark_bij _).injective
    (e.onCohomology_bijective.injective ((h b).map_eq.trans s))⟩

lemma leftActionAtMark_mul (i : Morita.AlgebraMorphismClass B C)
    (G : Morita.AlgebraBimodule.Marked C D) (a b : B.cohomHom () ()) :
    i.onCohomology a ▷ leftActionAtMark i G b = leftActionAtMark i G (a ⋄ b) := by
  have k : i.onCohomology (a ⋄ b) = i.onCohomology a ⋄ i.onCohomology b :=
    map_mul i.algebraMap (Morita.toEnd a) (Morita.toEnd b)
  unfold leftActionAtMark
  rw [k]
  exact (Morita.leftAction_assoc ..).symm

attribute [local semireducible] Morita.QuasiFunctor.insertMark rightActionAtMark

lemma write_rightActionAtMark {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F)
    (b : B.cohomHom () ()) :
    toTarget r (rightActionAtMark r.opposite.pointedKernel (Morita.opposite B b)) = b := by
  change r.evaluate (i := ()) (j := ()) (r.bimodule.transposeH (r.generator ()) ◁ Morita.opposite B
      b) = _
  erw [r.bimodule.transpose_rightAction_zero b (r.generator_gr ())]
  change r.evaluate (b ▷ r.generator ()) = b
  erw [Morita.RightAdjoint.evaluate_eq, ← Morita.barPairing_leftAction, Morita.Zigzag.leftAction,
      r.generator_contract]
  exact Morita.cohomComp_id b

def returnValue {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F)
    (μ : Morita.AlgebraMorphism A.op C) (G : Morita.PointedLeftModule C ())
    (e : Morita.PointedEquivalence (μ.pointedBimodule.comp G) r.pointedBimodule.op.left)
      (x : G.bimodule.cohomology () ()) :
    B.op.cohomHom () () :=
  Morita.opposite B (toTarget r (e.map.cohomMap (μ.mark () ⋈ x)))

lemma exists_reflected_equiv (i : Morita.AlgebraMorphismClass B.op C)
    {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F)
    (μ : Morita.AlgebraMorphism A.op C) (G : Morita.PointedLeftModule C ())
    (seq : μ.algebraClass = F.algebraClass.opposite ≫ₜ i)
    (wall : i.pointedClass ⋈ₘ G.toPointedAlgebraHom = regularClass B.op) :
    ∃ e : Morita.PointedEquivalence (μ.pointedBimodule.comp G) r.pointedBimodule.op.left, ∀ a x,
      returnValue r μ G e (i.onCohomology a ▷ x) = a ⋄ returnValue r μ G e x := by
  rw [OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.opposite_ofMorphism r] at seq
  have s := liftsWithAction i r.opposite μ G seq wall
  have span := s.span
  obtain ⟨e, h⟩ := s
  let e' : Morita.PointedEquivalence (μ.pointedBimodule.comp G) r.pointedBimodule.op.left := e
  have k (b : B.op.cohomHom () ()) : returnValue r μ G e' (leftActionAtMark i G b) = b := by
    unfold returnValue
    have w :
        e'.map.cohomMap (μ.mark () ⋈ leftActionAtMark i G b) =
          rightActionAtMark r.opposite.pointedKernel b :=
      (h b).map_eq
    rw [w]
    exact write_rightActionAtMark r b
  refine ⟨e', fun a x => ?_⟩
  obtain ⟨b, rfl⟩ := span x
  rw [leftActionAtMark_mul, k, k]

attribute [local irreducible] Morita.QuasiFunctor.rightAdjointData returnValue Morita.tensorFamily
  caps matchMap MatchingAction.capMap

lemma diagonalCompatibility {S E : Morita.DGAlgebra}
    (w : Morita.AlgebraMorphism S E) (t₀ : Morita.CohomologyEnd S ())
    {t : Morita.CohomologyEnd E ()} (p : MatchingAction t)
    (μ : Morita.AlgebraMorphism (matchingAlgebra S).op A)
    (τ : Slot → S.cohomHom () () → A.cohomHom () ())
    (G : Morita.PointedLeftModule A ())
    (raw : Morita.AlgebraMorphismClass (matchingAlgebra S) (Morita.tensorPower S Cap))
    (i : Morita.AlgebraMorphismClass (Morita.tensorPower S Cap).op A)
    (round : raw ≫ₜ (caps w).algebraClass = (matchMap w).algebraClass ≫ₜ p.pairMap.algebraClass)
    (pin : ∀ j, raw.algebraMap ((factorInclusion _ j).onEnd () t₀) =
        (Morita.includePowerFactor _ (capIndex j)).onEnd () t₀)
    (seq : μ.algebraClass = raw.opposite ≫ₜ i)
    (wall : i.pointedClass ⋈ₘ G.toPointedAlgebraHom = regularClass (Morita.tensorPower S Cap).op)
    (slot : Slot → Morita.AlgebraMorphismClass S (Morita.tensorPower S Cap))
    (wash : ∀ s, slot s ≫ₜ (caps w).algebraClass = w.algebraClass ≫ₜ (p.capMap s).algebraClass)
    (time : ∀ s a, τ s a = i.onCohomology (Morita.opposite _ ((slot s).onCohomology a))) :
    DiagonalCompatibility w t₀ p μ τ G := by
  induction raw using ind with | ofAlgebraClass f =>
  obtain ⟨e, h⟩ := exists_reflected_equiv i f.rightAdjointData μ G seq wall
  refine ⟨f, f.rightAdjointData, e, ofMorphism_eq.mp round, pin, ?_⟩
  intro s a x
  let y := Morita.opposite _ ((slot s).onCohomology a)
  let read := returnValue f.rightAdjointData μ G e
  let push := (caps w).algebraClass.opposite
  intro look
  have k (x) : push.onCohomology (read x) = look x := by
    unfold push read returnValue
    rw [opposite_onCohomology, ofMorphism_onCohomology]
  have z :
      push.onCohomology y = Morita.opposite _ ((p.capMap s).mapCohomology (w.mapCohomology a)) := by
    unfold push y
    erw [opposite_onCohomology, ← comp_onCohomology, wash, comp_onCohomology]
    rfl
  rw [← k, ← k, ← z, time]
  have hx : read (i.onCohomology y ▷ x) = y ⋄ read x := h y x
  rw [hx]
  exact map_mul push.algebraMap (Morita.toEnd y) (Morita.toEnd (read x))

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere
