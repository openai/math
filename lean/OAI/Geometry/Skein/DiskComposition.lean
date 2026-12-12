import OAI.CategoryTheory.DG.StrictSpan
import OAI.Geometry.Skein.CompositionEnhancement
import OAI.Geometry.Skein.CylinderMovie.FrameMonodromy
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation
import OAI.Geometry.Skein.CylinderReflection

/-!
Framed disk boundaries index the composition system of tangles. Reversing the tangles interchanges
source and target.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace CategoryTheory.DG.CohomologyCat

/-- Extending multiplicativity from the binary border. -/
lemma binary_mul {X Y Z : CohomologyCat} {f : (X ⊗ Y).Obj → Z.Obj}
    (m : ∀ {i j}, Morita.CohomologyMap ((X ⊗ Y).dg.homComplex i j) (Z.dg.homComplex (f i) (f j)))
    (hb : ∀ (i j k : X.Obj) (l r s : Y.Obj)
        (y : X.dg.cohomHom j k) (a : Y.dg.cohomHom l r)
        {b : Y.dg.cohomHom r s} {x : X.dg.cohomHom i j} {d e},
        Morita.Homogeneous d b → Morita.Homogeneous e x →
        m (i := (j, r)) (j := (k, s)) (both y b) ⋄ m (i := (i, l)) (j := (j, r)) (both x a) =
          koszulSign d e • m (i := (i, l)) (j := (k, s)) (both (y ⋄ x) (b ⋄ a)))

    {i j k} (z : (X ⊗ Y).dg.cohomHom j k) (w : (X ⊗ Y).dg.cohomHom i j) :
    m (z ⋄ w) = m z ⋄ m w := by
  rcases i with ⟨i, l⟩; rcases j with ⟨j, r⟩; rcases k with ⟨k, s⟩
  induction z using Morita.Kunneth.homogeneous_induction (X := X.dg.homComplex j k) (Y := Y.dg.homComplex r s) with
  | zero => simp
  | add => simp [*]
  | outer _ _ y _ _ b =>
    induction w using Morita.Kunneth.homogeneous_induction (X := X.dg.homComplex i j) (Y := Y.dg.homComplex l r) with
    | zero => simp
    | add => simp [*]
    | outer _ _ _ a x _ =>
      refine (congrArg (m (i := (i, l)) (j := (k, s))) (Morita.Kunneth.tensor_mul y b x a)).trans ?_
      rw [map_smul]
      exact (hb i j k l r s y a b x).symm

lemma tensor_lift {X Y Z : Cochain} (p : Pairing X Y Z) (x y) :
    Morita.CohomologyMap.ofMap (Tensor.lift p) (Morita.crossProduct x y) = p.H.e x y := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  exact Cochain.cl_congr _ (Tensor.lift_prod p ..)

lemma tensor_lift_comp {U V X Y Z : Cochain} (p : Pairing X Y Z)
    (f : Morita.CohomologyMap U X) (g : Morita.CohomologyMap V Y) (x y) :
    ((Morita.CohomologyMap.ofMap (Tensor.lift p)).comp (f.tensorMap g)) (Morita.crossProduct x y) =
      p.H.e (f x) (g y) := by
  rw [Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.tensorMap_crossProduct, tensor_lift]

end CategoryTheory.DG.CohomologyCat

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.FramedFamily
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CylinderReparam
  OAI.Geometry.Skein.CylinderMovie

namespace Geometry.Skein.CylinderMovie.CylinderAlgebra

open OAI.CategoryTheory.DG.CohomologyCat (both)
variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N}
variable (A : CylinderAlgebra h)

abbrev homologyCategory (b : Background h M) := (A.cat b).asBimoduleObject

def unary (F : Unary b c) : A.homologyCategory b ⟶ A.homologyCategory c where
  obj := applyUnary F
  map := A.send F
  map_one x := A.send_one F x
  map_mul y x := A.mul F y x

variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
    (F : Insertion e c)

private abbrev binaryObj :
    (A.homologyCategory (e false) ⊗ A.homologyCategory (e true)).Obj → (A.homologyCategory c).Obj :=
  fun x => applyBinary F x.1 x.2

private def binaryMap {i j} : Morita.CohomologyMap
    ((A.homologyCategory (e false) ⊗ A.homologyCategory (e true)).dg.homComplex i j)
    ((A.cat c).homComplex (binaryObj A F i) (binaryObj A F j)) :=
  (Morita.CohomologyMap.ofMap (Tensor.lift ((A.cat c).compPair (binaryObj A F i)
    (applyBinary F i.1 j.2) (binaryObj A F j)))).comp
      ((A.send (slotL F j.2) (x := i.1) (y := j.1)).tensorMap
        (A.send (slotR F i.1) (x := i.2) (y := j.2)))

abbrev pair {x x' : DecoratedTangle b} {y y' : DecoratedTangle c} (f : A.Hom x x')
    (g : A.Hom y y') :=
  CohomologyCat.both (X := A.homologyCategory b) (Y := A.homologyCategory c) f g

variable {x x' : DecoratedTangle (e false)} {y y' : DecoratedTangle (e true)}

private lemma binaryMap_both (f : A.Hom x x') (g : A.Hom y y') :
    binaryMap A F (A.pair f g) = A.send₂ F f g := by
  exact CohomologyCat.tensor_lift_comp
    ((A.cat c).compPair (applyBinary F x y) (applyBinary F x y') (applyBinary F x' y'))
    (A.send (slotL F y') (x := x) (y := x')) (A.send (slotR F x) (x := y) (y := y')) f g

def binary : A.homologyCategory (e false) ⊗ A.homologyCategory (e true) ⟶ A.homologyCategory c where
  obj := binaryObj A F
  map := binaryMap A F
  map_one i :=
    (binaryMap_both A F (A.one i.1) (A.one i.2)).trans
      ((A.send₂_one F (A.one i.1) i.2).trans (A.send_one _ i.1))
  map_mul := CohomologyCat.binary_mul (Z := A.homologyCategory c) (f := binaryObj A F)
    (binaryMap A F) (by
      intro _ _ _ _ _ _ y a b x _ _ hb hx
      rw [binaryMap_both, binaryMap_both, binaryMap_both]
      exact A.send₂_mul F y a hb hx)

lemma binary_pair (f : A.Hom x x') (g : A.Hom y y') :
    (A.binary F).map (A.pair f g) = A.send₂ F f g :=
  binaryMap_both ..

lemma binary_slotL (y : DecoratedTangle (e true)) :
    CohomologyCat.factorL _ (Y := A.homologyCategory (e true)) y ≫ A.binary F =
      A.unary (slotL F y) := by
  refine CohomologyCat.ext (fun _ => rfl) ?_
  intro _ _ f
  rw [CohomologyCat.comp_map, CohomologyCat.factorL_map]
  exact congrArg ArrowMonoid.tag
    ((A.binary_pair F f (A.one y)).trans (A.send₂_one F f y))

lemma binary_slotR (x : DecoratedTangle (e false)) :
    CohomologyCat.factorR (X := A.homologyCategory (e false)) x _ ≫ A.binary F =
      A.unary (slotR F x) := by
  refine CohomologyCat.ext (fun _ => rfl) ?_
  intro _ _ g
  rw [CohomologyCat.comp_map, CohomologyCat.factorR_map]
  exact congrArg ArrowMonoid.tag
    ((A.binary_pair F (A.one x) g).trans (A.one_send₂ F x g))

end Geometry.Skein.CylinderMovie.CylinderAlgebra

namespace CategoryTheory.DG.CohomologyCat

variable {X Y Z W : CohomologyCat}
open ArrowUnit

lemma comparison_tensor₂ {f g : X ⊗ Y ⟶ W} (e : ∀ i, Morita.CohomologyIso W.dg (f.obj i) (g.obj i))
    (h : ∀ {i i' : X.Obj} {j j' : Y.Obj} (x : X.dg.cohomHom i i') (y : Y.dg.cohomHom j j'),
      Morita.CohomologyIso.Square (e (i, j)) (e (i', j')) (f.map (CohomologyCat.both x y)) (g.map (CohomologyCat.both x y))) :
    Comparison f g (fun i => ofIso (e i)) := by
  apply (comparison_ofIso ..).mpr
  rintro ⟨i, j⟩ ⟨i', j'⟩ z
  induction z using Morita.Kunneth.induction (X := X.dg.homComplex i i') (Y := Y.dg.homComplex j j') with
  | zero => simp [Morita.CohomologyIso.Square]
  | add _ _ a b => simp [Morita.CohomologyIso.Square,a.eqn,b.eqn]
  | outer => exact h ..

lemma comparison_tensor₃ {f g : (X ⊗ Y) ⊗ Z ⟶ W} (e : ∀ i, Morita.CohomologyIso W.dg (f.obj i)
      (g.obj i))
    (h : ∀ {i i' : X.Obj} {j j' : Y.Obj} {k k' : Z.Obj}
        (x : X.dg.cohomHom i i') (y : Y.dg.cohomHom j j') (z : Z.dg.cohomHom k k'),
      Morita.CohomologyIso.Square (e ((i, j), k)) (e ((i', j'), k'))
        (f.map (CohomologyCat.both (CohomologyCat.both x y) z)) (g.map (CohomologyCat.both (CohomologyCat.both x y) z))) :
    Comparison f g (fun i => ofIso (e i)) := by
  apply comparison_tensor₂
  rintro ⟨i, j⟩ ⟨i', j'⟩ k k' x z
  unfold CohomologyCat.both

  induction x using Morita.Kunneth.induction (X := X.dg.homComplex i i') (Y := Y.dg.homComplex j j') with
  | zero => simp [Morita.CohomologyIso.Square]
  | add _ _ a b => simp [Morita.CohomologyIso.Square,a.eqn,b.eqn]
  | outer => exact h ..

lemma assoc_left {T : CohomologyCat} (u : X ⊗ Y ⟶ T) (v : T ⊗ Z ⟶ W)
    {i i' j j' k k'} (x : X.dg.cohomHom i i') (y : Y.dg.cohomHom j j') (z : Z.dg.cohomHom k k')
    {a} (ha : u.map (CohomologyCat.both x y) = a)
    {b} (hb : v.map (CohomologyCat.both a z) = b) :
    ((u ⊗ₘ 𝟙 Z) ≫ v).map (CohomologyCat.both (CohomologyCat.both x y) z) = b := by
  rw [comp_map, tensorHom_both, id_map, ha]; exact hb

lemma assoc_right {T : CohomologyCat} (u : Y ⊗ Z ⟶ T) (v : X ⊗ T ⟶ W)
    {i i' j j' k k'} (x : X.dg.cohomHom i i') (y : Y.dg.cohomHom j j') (z : Z.dg.cohomHom k k')
    {a} (ha : u.map (CohomologyCat.both y z) = a)
    {b} (hb : v.map (CohomologyCat.both x a) = b) :
    ((α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ u) ≫ v).map (CohomologyCat.both (CohomologyCat.both x y) z) = b := by
  rw [comp_map, assoc_map]
  change ((𝟙 X ⊗ₘ u) ≫ v).map (CohomologyCat.both x (CohomologyCat.both y z)) = _
  rw [comp_map, tensorHom_both, id_map, ha]; exact hb

lemma square_rewrite {I : Type} {A : Morita.IndexedCategory I} {i j k l}
    {p : Morita.CohomologyIso A i j} {q : Morita.CohomologyIso A k l}
    {a b a' b'} (x : a = a') (y : b = b') (h : p.Square q a' b') : p.Square q a b := by
  rwa [x, y]

end CategoryTheory.DG.CohomologyCat

namespace Geometry.Skein.DiskEnhancement

open OAI.CategoryTheory.DG.CohomologyCat

variable (C : CylinderAlgebra .bare)

abbrev boundaryPair (x y : FrameRow) := Boundary.bare (Y := Manifold.Collars.planeDisk) x y

abbrev fiber (x y : FrameRow) := C.homologyCategory (boundaryPair x y).signature

abbrev Tangle (x y : FrameRow) := DecoratedTangle (boundaryPair x y).signature

variable [IntervalOperations]

def compose (x y z : FrameRow) (g : OrderedPair) :
    fiber C x y ⊗ fiber C y z ⟶ fiber C x z :=
  C.binary (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl g)

variable {x y z w : FrameRow}

lemma compose_both {a a' : (fiber C x y).Obj} {b b' : (fiber C y z).Obj}
    (f : (fiber C x y).dg.cohomHom a a') (g : (fiber C y z).dg.cohomHom b b') (p : OrderedPair) :
    (compose C x y z p).map
      (CohomologyCat.both (X := fiber C x y) (Y := fiber C y z) f g) = C.span f g rfl p :=
  C.binary_pair (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl p) f g

abbrev phaseTag (a : Tangle x y) (b : Tangle y z) (p q : OrderedPair) :
    ArrowUnit (fiber C x z).dg :=
  ArrowUnit.ofIso (C.phase a b rfl p q)

abbrev assocTag (a : Tangle x y) (b : Tangle y z) (c : Tangle z w) :
    ArrowUnit (fiber C x w).dg :=
  ArrowUnit.ofIso (C.link a b c rfl rfl)

lemma compose_via (x y z : FrameRow) (p q : OrderedPair) :
    Comparison (compose C x y z p) (compose C x y z q)
      (fun i => phaseTag C i.1 i.2 p q) := by
  unfold phaseTag
  apply comparison_tensor₂
  intro i i' j j' f g
  rw [compose_both, compose_both]
  exact C.phase_natural f g rfl p q

def point : CompositionSystem FrameRow where
  cell := fiber C
  mul x y z := compose C x y z .half
  assoc a b c := assocTag C a b c
  assoc_via x y z w := by
    unfold assocTag
    apply comparison_tensor₃
    intro i i' j j' k k' f g h
    exact square_rewrite
      (assoc_left (compose C x y z .half) (compose C x z w .half) f g h
        (compose_both C f g _) (compose_both C (x := x) (y := z) _ h _))
      (assoc_right (compose C y z w .half) (compose C x y w .half) f g h
        (compose_both C g h _) (compose_both C (z := w) f _ _))
      (C.link_natural f g h rfl rfl)

abbrev idle (x : FrameRow) : Tangle x x :=
  constantDecoration (Y := Manifold.Collars.planeDisk) (unphasedBoundary x)

abbrev leftTag (a : Tangle x y) : ArrowUnit (fiber C x y).dg :=
  ArrowUnit.ofIso (C.leftUnit a)

abbrev rightTag (a : Tangle x y) : ArrowUnit (fiber C x y).dg :=
  ArrowUnit.ofIso (C.rightUnit a)

lemma left_via (x y : FrameRow) :
    Comparison (CohomologyCat.factorR (X := fiber C x x) (DiskEnhancement.idle x) _ ≫
        compose C x x y .half)
      (𝟙 _) (leftTag C) := by
  unfold leftTag; rw [comparison_ofIso]
  intro i i' f
  rw [comp_map, factorR_map, id_map]
  exact square_rewrite (compose_both C ((fiber C x x).dg.one (DiskEnhancement.idle x)) f .half) rfl
    (C.leftUnit_natural f)

lemma right_via (x y : FrameRow) :
    Comparison (CohomologyCat.factorL _ (Y := fiber C y y) (DiskEnhancement.idle y) ≫
        compose C x y y .half)
      (𝟙 _) (rightTag C) := by
  unfold rightTag; rw [comparison_ofIso]
  intro i i' f
  rw [comp_map, factorL_map, id_map]
  exact square_rewrite (compose_both C f ((fiber C y y).dg.one (DiskEnhancement.idle y)) .half) rfl
    (C.rightUnit_natural f)

def pointUnits : (point C).UnitConstraints where
  unit := DiskEnhancement.idle
  left := leftTag C
  right := rightTag C
  left_via := left_via C
  right_via := right_via C

end Geometry.Skein.DiskEnhancement

end

end OAI

namespace OAI.Geometry.Skein

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open TangleCategory Skein
set_option genInjectivity false

namespace CylinderMovie.CylinderAlgebra

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
  {c : Background h N}
variable (C : CylinderAlgebra h)

lemma unary_eq (F G : Unary b c) (slot : (F.placements ()).f = (G.placements ()).f)
    (w : ∀ x, applyUnary F x = applyUnary G x) :
    C.unary F = C.unary G := by
  apply CohomologyCat.ext w
  intro x y a
  have e := (C.agrees_send F G a slot x (w x))
  exact arrow_eq_of_agrees e
where
  arrow_eq_of_agrees {x y u v : DecoratedTangle c} {a : C.Hom x y} {b : C.Hom u v}
      (t : C.Agrees a b) : ArrowMonoid.tag a = ArrowMonoid.tag b := by
    cases t.left
    cases t.right
    rw [eq_of_heq t.heq]

end CylinderMovie.CylinderAlgebra

namespace DiskEnhancement

variable {s t u : Site}

lemma cast_bij (s : Site) :
    Function.Bijective (castAct : s.obj → DecoratedTangle (unphased s)) :=
  ⟨fun _ _ h => congrArg DecoratedTangle.tangle h, fun x => ⟨x.tangle,
        DecoratedTangle.unphased_ext rfl⟩⟩

structure CohomologyComparison (C : CylinderAlgebra .bare) (A : Morita.IndexedCategory s.obj) where
  read {x y : s.obj} : Morita.CohomologyMap (A.homComplex x y) ((C.cat (unphased s)).homComplex (castAct x) (castAct y))
  one (x) : read (A.one x) = C.one (castAct x)
  mul {x y z} (a : A.cohomHom y z) (b : A.cohomHom x y) : read (a ⋄ b) = read a ⋄ read b
  bij (x y : s.obj) : Function.Bijective (read (x := x) (y := y))

variable {A : Morita.IndexedCategory s.obj} {B : Morita.IndexedCategory t.obj}
  {D : Morita.IndexedCategory u.obj}

namespace CohomologyComparison

section
variable {C : CylinderAlgebra .bare} (L : CohomologyComparison C A)

def comparisonMap : A.asBimoduleObject ⟶ C.homologyCategory (unphased s) :=
  ⟨castAct, L.read, L.one, L.mul⟩

instance : IsIso L.comparisonMap :=
  CohomologyCat.QuasiFullyFaithful.isIso L.bij (cast_bij s)

lemma ofComparisonMap (f : A.asBimoduleObject ⟶ C.homologyCategory (unphased s))
    (label : f.obj = castAct) (ff : CohomologyCat.QuasiFullyFaithful f) :
    ∃ L : CohomologyComparison C A, L.comparisonMap = f := by
  change OAI.CategoryTheory.DG.CohomologyCat.Hom _ _ at f
  cases f
  cases label.symm
  exact ⟨⟨_, by assumption, by assumption, ff⟩, rfl⟩

end

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K} {F : FilmComposition K}
  {P : Placements K}
variable (L : CohomologyComparison (k.obj .bare) A) (c : BareComparison k F P)

def liftHom {x y : s.obj} : TangleCategory.Hom K x y →ₗ[ℂ] A.cohomHom x y :=
  (L.read.inv (L.bij x y)).toLinearMap.comp c.read.toLinearMap

lemma read_liftHom {x y : s.obj} (a : TangleCategory.Hom K x y) :
    L.read (L.liftHom c a) = c.read a :=
  L.read.apply_inv (L.bij ..) _

def image : FilmRepresentation F A where
  get := L.liftHom c
  graded w := (L.read.inv (L.bij ..)).map_degree (c.gr w)
  comp a b := (L.bij ..).injective (by
    rw [L.read_liftHom, c.comp, L.mul, L.read_liftHom, L.read_liftHom])
  id x := (L.bij ..).injective (by rw [L.read_liftHom, c.id, L.one])

lemma read_image {x y : s.obj} (a : TangleCategory.Hom K x y) :
    L.read ((L.image c).get a) = c.read a :=
  read_liftHom ..

lemma image_bijective : BijectiveRepresentation (L.image c) where
  bij x y := by
    apply (Function.Bijective.of_comp_iff' (L.bij x y) _).mp
    rw [Function.comp_def, funext (L.read_image c)]
    exact c.read.bijective

lemma log {E : Morita.IndexedCategory s.obj} (N : CohomologyComparison (k.obj .bare) E)
    (f : Morita.QuasiFunctor A E id) (sq : f.markedMap.cohomology ≫ N.comparisonMap =
        L.comparisonMap)
    {x y : s.obj} (a : TangleCategory.Hom K x y) :
    f.mapCohomology ((L.image c).get a) = (N.image c).get a := by
  apply (N.bij x y).injective
  rw [N.read_image, ← L.read_image c]
  rw [← MarkedDG.marked_map]
  apply ArrowMonoid.tag_inj
  exact congrArg (fun g => ArrowMonoid.tag (g.map ((L.image c).get a))) sq

variable (M : CohomologyComparison (k.obj .bare) B) (N : CohomologyComparison (k.obj .bare) D)

lemma sends₂ (p : BinaryPlacement s t u) (f : DuoArrow A B D p)
    (sq : f.markedMap.cohomology ≫ N.comparisonMap = (L.comparisonMap ⊗ₘ M.comparisonMap) ≫
        (k.obj .bare).binary (ordinaryBinary p)) :
    Sends₂ P (L.image c) (M.image c) (N.image c) f := by
  intro x x' y y' a b
  let a' := (L.image c).get a
  let b' := (M.image c).get b
  let d := CohomologyCat.both (X := A.asBimoduleObject) (Y := B.asBimoduleObject) a' b'
  symm
  apply (N.bij (p.obj x y) (p.obj x' y')).injective
  rw [N.read_image, c.binary, ← L.read_image c, ← M.read_image c]
  change N.read (Morita.QuasiFunctor.mapCohomology f d) = _
  rw [← MarkedDG.marked_map]
  apply ArrowMonoid.tag_inj
  refine (congrArg (fun g => ArrowMonoid.tag (g.map d)) sq).trans ?_
  refine (congrArg
    (fun z => ArrowMonoid.tag (((k.obj .bare).binary (ordinaryBinary p)).map z))
    (CohomologyCat.tensorHom_both L.comparisonMap M.comparisonMap a' b')).trans ?_
  exact congrArg ArrowMonoid.tag ((k.obj .bare).binary_pair (ordinaryBinary p) (L.read a')
      (M.read b'))

end CohomologyComparison

lemma representative {X Y : MarkedDG} (f : X ⟶ Y) (g : X.Obj → Y.Obj) (e : f.obj = g) :
    ∃ a : Morita.QuasiFunctor X.dg Y.dg g, a.markedMap = f := by
  subst g; exact ⟨f.rep, MarkedDG.rep_marked f⟩

open DGModel

variable {C : CylinderAlgebra .bare}

structure ComparisonModel (s : Site) (X : DGModel (C.homologyCategory (unphased s))) where
  dg : Morita.IndexedCategory s.obj
  cohomologyComparison : CohomologyComparison C dg
  j : dg.indexed ⟶ X.cat
  «over» : Over (canonical dg.asBimoduleObject) X j cohomologyComparison.comparisonMap

namespace ComparisonModel

variable {X : DGModel (C.homologyCategory (unphased s))}
variable {Y : DGModel (C.homologyCategory (unphased t))}
variable {Z : DGModel (C.homologyCategory (unphased u))}

lemma exists_comparisonModel (s : Site) (X : DGModel (C.homologyCategory (unphased s))) :
    Nonempty (ComparisonModel s X) := by
  let b : s.obj → X.cat.Obj := castAct
  let G := X.dg.restrict b
  let j : G.indexed ⟶ X.cat := (X.dg.inclusion b).markedMap
  obtain ⟨L, e⟩ :=
    CohomologyComparison.ofComparisonMap (s := s) (A := G) (j.cohomology ≫ X.link.hom)
    (by rw [CohomologyCat.comp_obj, X.label]; rfl)
    (((MarkedDG.cohomology_qff_iff _).mpr (ff_pick _ _)).comp (CohomologyCat.qff_of_iso _))
  refine ⟨⟨G, L, j, ?_⟩⟩
  rw [e]
  exact (id_comp _).symm

def canonical (s : Site) (X : DGModel (C.homologyCategory (unphased s))) : ComparisonModel s X :=
  Classical.choice (exists_comparisonModel s X)

variable (L : ComparisonModel s X) (M : ComparisonModel t Y) (N : ComparisonModel u Z)

instance : IsIso L.j := L.over.iso

lemma obj : L.j.obj = castAct := L.over.obj

lemma mat : L.j.cohomology ≫ X.link.hom = L.cohomologyComparison.comparisonMap :=
  L.over.trans (id_comp _)

lemma restrict {S : MarkedDG}
    (φ : S.cohomologyObj ⟶ C.homologyCategory (unphased s))
    (g : S.Obj → s.obj) (lab : ∀ i, φ.obj i = castAct (g i))
    (f : S ⟶ X.cat) (r : Over (DGModel.canonical S.cohomologyObj) X f φ) :
    ∃ a : Morita.QuasiFunctor S.dg L.dg g, a.markedMap ≫ L.j = f ∧ a.markedMap.cohomology ≫
      L.cohomologyComparison.comparisonMap = φ := by
  obtain ⟨b, e, sq⟩ := (MarkedDG.qff_of_iso L.j).lift_exists f g
    (by intro i; rw [r.obj, L.obj]; exact lab i)
  obtain ⟨a, eq⟩ := representative b g e
  refine ⟨a, by rw [eq, sq], ?_⟩
  rw [eq, ← L.mat, ← Category.assoc, ← MarkedDG.comp_cohomology, sq, r]
  exact id_comp _

lemma exists_binaryLift (p : BinaryPlacement s t u) (f : X.cat ⊗ Y.cat ⟶ Z.cat)
    (r : Over (X.box Y) Z f (C.binary (ordinaryBinary p))) :
    ∃ a : DuoArrow L.dg M.dg N.dg p,
      a.markedMap ≫ N.j = (L.j ⊗ₘ M.j) ≫ f ∧
      a.markedMap.cohomology ≫ N.cohomologyComparison.comparisonMap =
        (L.cohomologyComparison.comparisonMap ⊗ₘ M.cohomologyComparison.comparisonMap) ≫
          C.binary (ordinaryBinary p) := by
  apply N.restrict (S := L.dg.indexed ⊗ M.dg.indexed)
  · intro; rfl
  · refine Over.comp ?_ r
    change (L.j ⊗ₘ M.j).cohomology ≫ (X.link.hom ⊗ₘ Y.link.hom) =
      (𝟙 (L.dg.asBimoduleObject ⊗ M.dg.asBimoduleObject)) ≫ _
    rw [MarkedDG.tensor_cohomology, tensorHom_comp_tensorHom, id_comp, L.mat, M.mat]

lemma transfer {Y : DGModel (C.homologyCategory (unphased s))} (M : ComparisonModel s Y)
    (f : X.cat ⟶ Y.cat)
    (r : Over X Y f (𝟙 _)) :
    ∃ a : Morita.QuasiFunctor L.dg M.dg id, a.markedMap ≫ M.j = L.j ≫ f ∧
      a.markedMap.cohomology ≫ M.cohomologyComparison.comparisonMap =
        L.cohomologyComparison.comparisonMap :=
  M.restrict _ _ (fun _ => rfl) _ (by
    have h := L.over.comp r
    rw [comp_id] at h
    exact h)

end ComparisonModel

def StackingAgrees [IntervalOperations] (C : CylinderAlgebra .bare) (T : TangleOperations) : Prop :=
  ∀ x y z : FrameRow, compose C x y z .half =
    C.binary (ordinaryBinary (T.stack x y z))

section
variable [IntervalOperations]

abbrev join (x y z : FrameRow) :=
  joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half

omit [IntervalOperations] in
lemma eq_duo (p : BinaryPlacement s t u)
    (φ : C.homologyCategory (unphased s) ⊗ C.homologyCategory (unphased t) ⟶
        C.homologyCategory (unphased u))
    (obj : ∀ a b, φ.obj (castAct a, castAct b) = castAct (p.obj a b))
    (left : ∀ b : DecoratedTangle (unphased t), ∃ L : Unary (unphased s) (unphased u),
      CohomologyCat.factorL _ (Y := C.homologyCategory (unphased t)) b ≫ φ = C.unary L ∧ (L.placements ()).f = p.l.f)
    (right : ∀ a : DecoratedTangle (unphased s), ∃ R : Unary (unphased t) (unphased u),
      CohomologyCat.factorR (X := C.homologyCategory (unphased s)) a _ ≫ φ = C.unary R ∧ (R.placements ()).f = p.r.f) :
    φ = C.binary (ordinaryBinary p) := by
  have h (a : DecoratedTangle (unphased s)) (b : DecoratedTangle (unphased t)) :
      φ.obj (a, b) = applyBinary (ordinaryBinary p) a b := by
    obtain ⟨a, rfl⟩ := (cast_bij s).surjective a
    obtain ⟨b, rfl⟩ := (cast_bij t).surjective b
    exact obj a b
  apply CohomologyCat.slots_ext
  · intro b
    obtain ⟨L, e, slot⟩ := left b
    refine e.trans (Eq.trans ?_ (C.binary_slotL (ordinaryBinary p) b).symm)
    exact C.unary_eq L (slotL (ordinaryBinary p) b) slot (fun a =>
      (congrArg (fun g => g.obj a) e.symm).trans (h a b))

  · intro a
    obtain ⟨R, e, slot⟩ := right a
    refine e.trans (Eq.trans ?_ (C.binary_slotR (ordinaryBinary p) a).symm)
    exact C.unary_eq R (slotR (ordinaryBinary p) a) slot (fun b =>
      (congrArg (fun g => g.obj b) e.symm).trans (h a b))

lemma stackingAgrees (T : TangleOperations)
    (obj : ∀ x y z a b,
      concat (e := boundaryPair x y) (d := boundaryPair y z) (castAct a) (castAct b) rfl .half =
        castAct ((T.stack x y z).obj a b))
    (left : ∀ x y z, ((join x y z).placements false).f = (T.stack x y z).l.f)
    (right : ∀ x y z, ((join x y z).placements true).f = (T.stack x y z).r.f) :
    StackingAgrees C T :=
  fun x y z => eq_duo (T.stack x y z) (compose C x y z .half) (obj x y z)
    (fun b => ⟨slotL (join x y z) b, C.binary_slotL (join x y z) b, left x y z⟩)
    (fun a => ⟨slotR (join x y z) a, C.binary_slotR (join x y z) a, right x y z⟩)

end

variable [IntervalOperations] (A : (point C).Lift) (T : TangleOperations)

structure RealizesOrdinary where
  comparisonModel (x y : FrameRow) : ComparisonModel (C := C) (diskSite x y) (A.cell x y)
  stack (x y z : FrameRow) :
    DuoArrow (comparisonModel x y).dg (comparisonModel y z).dg (comparisonModel x z).dg (T.stack x y z)
  named_sq (x y z : FrameRow) :
    (stack x y z).markedMap ≫ (comparisonModel x z).j =
      ((comparisonModel x y).j ⊗ₘ (comparisonModel y z).j) ≫ A.mul x y z
  cohomologyComparison_sq (x y z : FrameRow) :
    (stack x y z).markedMap.cohomology ≫ (comparisonModel x z).cohomologyComparison.comparisonMap =
      ((comparisonModel x y).cohomologyComparison.comparisonMap ⊗ₘ (comparisonModel y z).cohomologyComparison.comparisonMap) ≫
        C.binary (ordinaryBinary (T.stack x y z))

namespace RealizesOrdinary

lemma exists_realizesOrdinary (h : StackingAgrees C T) : Nonempty (RealizesOrdinary A T) := by
  let L (x y) := ComparisonModel.canonical (C := C) (diskSite x y) (A.cell x y)
  choose stack named_sq light_sq using fun x y z =>
    (L x y).exists_binaryLift (L y z) (L x z) (T.stack x y z) (A.mul x y z)
      (by rw [← h x y z]; exact A.mul_over ..)
  exact ⟨⟨L, stack, named_sq, light_sq⟩⟩

def canonical (h : StackingAgrees C T) : RealizesOrdinary A T :=
  Classical.choice (exists_realizesOrdinary A T h)

variable [HasMovieOperations] {K : BallOperations} {k : CylinderModels K} {F : FilmComposition K}
  {P : Placements K}

def base {A : (point (k.obj .bare)).Lift} (r : RealizesOrdinary A P.toTangleOperations)
    (c : BareComparison k F P) : DiskCategories F P where
  diagramCategory x y := (r.comparisonModel x y).dg
  representation x y := (r.comparisonModel x y).cohomologyComparison.image c
  fullyFaithful x y := (r.comparisonModel x y).cohomologyComparison.image_bijective c
  stack := r.stack
  sends x y z :=
    (r.comparisonModel x y).cohomologyComparison.sends₂ c (r.comparisonModel y z).cohomologyComparison (r.comparisonModel x z).cohomologyComparison
      (P.stack x y z) (r.stack x y z) (r.cohomologyComparison_sq x y z)

end RealizesOrdinary
end DiskEnhancement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie TangleCategory

attribute [local irreducible] Cochain.coh OAI.CategoryTheory.BigradedDG.tensor

namespace CylinderMovie.Reflection

variable {h : PhaseMode} {C : CylinderAlgebra h} {M N : Manifold.Collars.CollaredPiece 2}
  {b : Background h M} {c : Background h N} (g : Reflection C)

def surface (b : Background h M) :
    C.homologyCategory b ⟶ CohomologyCat.opp.obj (C.homologyCategory b.opposite) where
  obj := DecoratedTangle.opposite
  map := g.map
  map_one := g.one
  map_mul := by
    intro i j k y x
    change g.map (y ⋄ x) = (C.homologyCategory b.opposite).dg.op.mul (g.map y) (g.map x)
    induction x using ((C.cat b).homComplex i j).coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hx =>
      induction y using ((C.cat b).homComplex j k).coh.cx.toGrading.induction with
      | A => simp [*]
      | H _ _ hy =>
        rw [g.mul hy hx, CohomologyCat.op_mul (g.map.map_degree hx) (g.map.map_degree hy),
            koszulSign_comm]

def on (f : Unary b.opposite c) :
    C.homologyCategory b ⟶ CohomologyCat.opp.obj (C.homologyCategory c) :=
  g.surface b ≫ CohomologyCat.opp.map (C.unary f)

variable {Y : Manifold.Collars.OrientedManifold 2}

def cell (e : Cylinder.Boundary h Y) :
    C.homologyCategory e.signature ⟶ CohomologyCat.opp.obj (C.homologyCategory e.rev.signature) :=
  g.on e.flip

lemma cell_map (e : Cylinder.Boundary h Y) {x y : DecoratedTangle e.signature} (a : C.Hom x y) :
    (g.cell e).map a = Morita.opposite (C.cat e.rev.signature) (C.send e.flip (g.map a)) := rfl

end CylinderMovie.Reflection

namespace DiskEnhancement
open OAI.CategoryTheory.DG.MarkedDG
open Functor.LaxMonoidal
open CylinderReparam

variable {C : CylinderAlgebra .bare} (g : Reflection C)

def reflection (x y : FrameRow) :
    fiber C x y ⟶ CohomologyCat.opp.obj (fiber C y x) :=
  g.cell (boundaryPair x y)

variable [IntervalOperations]

structure ReversalLift (A : (DiskEnhancement.point C).Lift) where
  turn (x y : FrameRow) : A.cat x y ⟶ opp.obj (A.cat y x)
  «over» (x y : FrameRow) :
    DGModel.Over (A.cell x y) (A.cell y x).op (turn x y) (reflection g x y)
  iso (x y : FrameRow) : IsIso (turn x y)
  square (x y z : FrameRow) :
    (((turn x y ⊗ₘ turn y z) ≫ μ opp _ _) ≫ opp.map ((β_ _ _).hom ≫ A.mul z y x)) =
      A.mul x y z ≫ turn x z

end DiskEnhancement

end

end OAI.Geometry.Skein
