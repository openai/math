import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.DGGrothendieck
import OAI.Geometry.ExoticSphere.MeridianTrace.DiagonalDots

/-!
The exterior dot actions on a generating pair transfer to the graded endomorphisms of its closure.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
  OAI.CategoryTheory.DG.DGModule

namespace VertexComparison
open OAI.CategoryTheory.DG.BaseChange
variable {A X Y Z : DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

abbrev comparisonMap (w : CommSq s t u v) (x y) :
    balancedTensor (pullCorepresentable t y) (pullRepresentable s x) ⟶ Z.homComplex (u.obj x)
      (v.obj y) :=
  balancedTensor.map (repIso t y).inv (𝟙 _) ≫ collapse w x y

lemma comparisonMap_on_generators (w : CommSq s t u v) (x y a g f) :
    Grassmann.map (comparisonMap w x y) (balancedPair (pullCorepresentable t y)
        (pullRepresentable s x) a g f) =
      via v g ⋄ₛ OAI.CategoryTheory.DG.BaseChange.squareHom w a ⋄ₛ via u f := by
  have e : send (repIso t y).inv a g = g := Grassmann.map_id g
  rw [comparisonMap, Grassmann.map_comp, balancedTensor.map_balancedPair, e, send_id,
      collapse_balancedPair]

abbrev IsCompatible (w : CommSq s t u v) (x y) :=
  balancedTensor.IsDerivedTensor (comparisonMap w x y)

lemma iff_bc (w : CommSq s t u v) : (∀ x y, IsCompatible w x y) ↔ BeckChevalley s t u v := by
  rw [BeckChevalley.iff_isDerivedTensor w]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    balancedTensor.isDerivedTensor_map_iff _ (WeakEq.iso _) (WeakEq.id _)

lemma change_legs {B C : DGCat} {U : B ⟶ Z} {V : C ⟶ Z}
    {F : X ⟶ B} {G : Y ⟶ C} (hf : QuasiFullyFaithful F) (hg : QuasiFullyFaithful G)
    (w : CommSq (s ≫ F) (t ≫ G) U V) (x y) :
    IsCompatible (⟨w.w⟩ : CommSq s t (F ≫ U) (G ≫ V)) x y ↔ IsCompatible w (F.obj x) (G.obj y) := by
  let l : pullCorepresentable t y ⟶ pullCorepresentable (t ≫ G) (G.obj y) :=
    (pull (opp.map t)).map (shiftY (opp.map G) y)
  let r : pullRepresentable s x ⟶ pullRepresentable (s ≫ F) (F.obj x) := (pull s).map (shiftY F x)
  have wl : WeakEq l := fun _ => hg _ _
  have wr : WeakEq r := fun _ => hf _ _
  let e : CommSq s t (F ≫ U) (G ≫ V) := ⟨w.w⟩
  have eq : comparisonMap e x y = balancedTensor.map l r ≫ comparisonMap w (F.obj x) (G.obj y) := by
    apply balancedTensor.ext
    intro a g f
    rw [comparisonMap_on_generators, via_comp, via_comp, Grassmann.map_comp,
        balancedTensor.map_balancedPair, comparisonMap_on_generators]
    rfl
  unfold IsCompatible
  erw [eq]
  exact balancedTensor.isDerivedTensor_map_iff _ wl wr

/-- Restrict a `BeckChevalley` square at the edge by Morita and legs by `QuasiFullyFaithful`. -/
lemma slice {D B C : DGCat} {j : D ⟶ A} {F : B ⟶ X} {G : C ⟶ Y}
    {S : D ⟶ B} {T : D ⟶ C} (bc : BeckChevalley s t u v)
    (jm : MoritaEquivalence j) (hf : QuasiFullyFaithful F) (hg : QuasiFullyFaithful G)
    (a : S ≫ F = j ≫ s) (b : T ≫ G = j ≫ t) :
    BeckChevalley S T (F ≫ u) (G ≫ v) := by
  have w : CommSq (S ≫ F) (T ≫ G) u v :=
    ⟨by rw [a, b, Category.assoc, Category.assoc, bc.sq.w]⟩
  have bc' : BeckChevalley (S ≫ F) (T ≫ G) u v :=
    (BeckChevalley.morita_iff w bc.sq jm (WeakEq.id X) (WeakEq.id Y) (WeakEq.id Z) a b rfl rfl).mpr bc
  apply (iff_bc (⟨w.w⟩ : CommSq S T (F ≫ u) (G ≫ v))).mp
  exact fun x y => (change_legs hf hg w x y).mpr ((iff_bc w).mpr bc' _ _)

end VertexComparison
end MeridianTrace.DotAction
end

/-! Two `BeckChevalley` squares. On the large side, the square G to B and to Z. On the small
side, the square D to B twice. In fact just need the square to ring at the marked objects. -/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable
  OAI.CategoryTheory.DG.DGModule

abbrev EndomorphismAlgebra {Z : DGCat} (x : Z.Obj) : Morita.DGAlgebra :=
  (Morita.IndexedCategory.ofCategory Z).endAlgebra x

namespace EndomorphismTest
open VertexComparison
variable {D G B Z : DGCat}

abbrev endInclusion (x : Z.Obj) : (EndomorphismAlgebra x).toCategory ⟶ Z where
  obj _ := x
  map _ _ := Grassmann.chainHom (𝟙 _)
  map_unit _ := rfl
  map_comp _ _ := rfl

variable (z : B ⟶ Z) (b : B.Obj)

local notation "T" => EndomorphismAlgebra (z.obj b)

abbrev restrictedGraph : DGModule ((T).toCategory ⊗ opp.obj B) :=
  restrict (endInclusion (z.obj b) ▷ _) (graph z)

lemma restrictedGraph_column (x) (h : GrassmannHom Z (z.obj b) (z.obj b)) (m) :
    act (a := ()) (b := ()) ((restrictedGraph z b).column x) h m = h ⋄ₛ m := by
  unfold restrictedGraph
  erw [act_column, act_restrict, via_whiskerRight, ← act_column, graph_column]
  erw [show via (a := ()) (b := ()) (endInclusion (z.obj b)) h = h from Grassmann.map_id h]

abbrev graphIso : (restrictedGraph z b).row () ≅ pullCorepresentable z (z.obj b) :=
  assembleIso _ _ (fun _ => Iso.refl _) (by
    intro a c x m
    simp only [Iso.refl_hom, Grassmann.map_id]
    rw [act_row]
    unfold restrictedGraph pullCorepresentable
    rw [act_restrict, via_whiskerRight, via_ident, ← act_row]
    have e := send_act (BaseChange.repIso z (z.obj b)).hom x m
    rw [BaseChange.send_repIso, BaseChange.send_repIso] at e
    exact e)

def pointedBimodule : PointedBimodule T b where
  K := restrictedGraph z b
  mark := shiftY (opp.map z) b ≫ (graphIso z b).inv

variable (t : G ⟶ B)

abbrev commutingRightModule : CommutingRightModule T G :=
  (CommutingRightModule.ofKernel (restrictedGraph z b)).pre t

abbrev restrictedIso : (commutingRightModule z b t).R ≅ pullCorepresentable (t ≫ z) (z.obj b) :=
  (pull (opp.map t)).mapIso (graphIso z b)

lemma send_mark (x : B.Obj) (f : GrassmannHom B x b) :
    send (pointedBimodule z b).mark x f = via z f := by
  exact (send_comp (shiftY (opp.map z) b) (graphIso z b).inv x f).trans (Grassmann.map_id _)

variable {z b t} {s : G ⟶ B}
    (w : CommSq s (t ≫ z) z (𝟙 Z))
    (l : TensorComparison.ProjectiveResolution (pullRepresentable s b))

def evaluation :
    balancedTensor (commutingRightModule z b t).R l.src ⟶ Z.homComplex (z.obj b) (z.obj b) :=
  balancedTensor.map (restrictedIso z b t).hom l.augmentation ≫ comparisonMap w b (z.obj b)

lemma evaluation_stitch (a) (g : GrassmannHom Z (z.obj (t.obj a)) (z.obj b)) (m) :
    Grassmann.map (evaluation w l) (balancedPair (commutingRightModule z b t).R l.src a g m) =
      g ⋄ₛ OAI.CategoryTheory.DG.BaseChange.squareHom w a ⋄ₛ via z (send l.augmentation a m) := by
  have e : send (restrictedIso z b t).hom a g = g := Grassmann.map_id _
  rw [evaluation, Grassmann.map_comp, balancedTensor.map_balancedPair, e,
      comparisonMap_on_generators, via_id]

lemma intertwines :
    Intertwines ((commutingRightModule z b t).onTensor l.src) (mainWire T) (evaluation w l) := by
  intro h
  refine balancedPair_ext ((evenLinear_map _).comp (evenLinear_bi_right ..))
    ((evenLinear_bi_right ..).comp (evenLinear_map _)) ?_
  intro a g m
  rw [CommutingRightModule.onTensor_stitch, evaluation_stitch, evaluation_stitch]
  change act (a := ()) (b := ()) ((restrictedGraph z b).column (t.obj a)) h g ⋄ₛ _ = _
  erw [restrictedGraph_column z b (t.obj a) h g, Grassmann.mul_assoc]
  rfl

lemma we (large : IsCompatible w b (z.obj b)) : WeakEq (evaluation w l) :=
  (balancedTensor.isDerivedTensor_iff _ (WeakEq.iso _) l.we (.inr l.hProjective)).mp large

abbrev small (i : D ⟶ G) : CommSq (i ≫ s) (i ≫ t) z z :=
  ⟨congrArg (i ≫ ·) w.w⟩

theorem admitsComparison (i : D ⟶ G)
    (large : IsCompatible w b (z.obj b)) (little : IsCompatible (small w i) b b) :
    AdmitsComparison T i s t b := by
  refine ⟨pointedBimodule z b, fun fill => ?_⟩
  have quasi := EndomorphismTest.we w fill.b large
  refine ⟨((intertwines w fill.b).freeCohomology_iff quasi).mpr (main_flicker T), quasi.left.mp ?_⟩
  let S := (pointedBimodule z b).tensorComparison i s t
  have eq : balancedTensor.over S.rightMap fill.comparisonMap ≫ evaluation w fill.b =
      balancedTensor.map (𝟙 _) fill.a.augmentation ≫ comparisonMap (small w i) b b := by
    apply balancedTensor.ext
    intro a g m
    have e : send S.rightMap a g = via z g := send_mark z b _ g
    have h :
        send fill.b.augmentation (i.obj a) (send fill.comparisonMap a m) =
          send fill.a.augmentation a m := by
      have j := fill.square
      change _ = _ ≫ 𝟙 _ at j
      rw [Category.comp_id] at j
      rw [← j, send_comp, send_pull_map]
    rw [Grassmann.map_comp, balancedTensor.over_balancedPair, Grassmann.map_comp]
    refine (evaluation_stitch w fill.b _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (Grassmann.map _) (balancedTensor.map_balancedPair
          (𝟙 _) fill.a.augmentation a g m)).symm
    rw [e, h, send_id]
    exact (comparisonMap_on_generators (small w i) b b a g (send fill.a.augmentation a m)).symm
  rw [eq]
  exact (balancedTensor.isDerivedTensor_iff_map_second _ fill.a.we fill.a.hProjective).mp little

end EndomorphismTest

abbrev FullyFaithful {A B : DGCat} (f : A ⟶ B) :=
  (derivedRestrict f).functor.Faithful ∧ (derivedRestrict f).functor.Full

open VertexComparison

/-- From a split corner (restriction along `s` derived `QuasiFullyFaithful`) and a small
`BeckChevalley` square, if all legs land in the corner by `QuasiFullyFaithful`. -/
lemma admitsComparison_postcompose {D G C B Z : DGCat} {i : D ⟶ G} {s : G ⟶ C} {k : C ⟶ B}
    {t : G ⟶ B} {z : B ⟶ Z} {r : D ⟶ C} (x : C.Obj)
    (sk : s ≫ k ≫ z = t ≫ z)
    (tk : i ≫ t = r ≫ k) (ff : QuasiFullyFaithful k)
    (th : FullyFaithful s)
    (bc : BeckChevalley (i ≫ s) r (k ≫ z) (k ≫ z)) :
    AdmitsComparison (EndomorphismAlgebra (z.obj (k.obj x))) i (s ≫ k) t (k.obj x) := by
  let w : CommSq (s ≫ k) (t ≫ z) z (𝟙 Z) := ⟨sk⟩
  apply EndomorphismTest.admitsComparison w i
  · have large : BeckChevalley s (t ≫ z) (k ≫ z) (𝟙 Z) := by
      rw [← sk]
      exact ((BeckChevalley.diag_epi_iff s).mpr th).vert (BeckChevalley.id_horiz _)
    have id : QuasiFullyFaithful (𝟙 Z) := (show MoritaEquivalence (𝟙 Z) from WeakEq.id Z).1
    exact (change_legs (t := t ≫ z) ff id w x _).mp ((iff_bc _).mpr large _ _)
  · generalize EndomorphismTest.small w i = a
    revert a
    rw [tk]
    intro a
    exact (change_legs (s := i ≫ s) ff ff a x x).mp ((iff_bc _).mpr bc x x)

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open Limits
namespace OuterDotAction

variable {V : Type} (p : V) (X : VertexString V ⥤ DGCat)

abbrev single := X.obj (VertexString.one p)

abbrev prepend := VertexString.prepend p ⋙ X

abbrev pairObject := (prepend p X).obj (VertexString.one p)

abbrev includePrepended (n) := DGGrothendieck.fiberIncl (prepend p X) n

abbrev includeFirst := DGGrothendieck.fiberIncl X (VertexString.one p)

lemma includeFirst_ff : QuasiFullyFaithful (includeFirst p X) := by
  have : Subsingleton (VertexString.one p ⟶ VertexString.one p) :=
    ⟨fun _ _ => VertexString.hom_ext (fun _ => Subsingleton.elim (α := Fin 1) _ _)⟩
  exact enter_ff X _

abbrev firstCocone : Cocone (prepend p X) := ⟨single p X, VertexString.firstCocone p X⟩

abbrev dropTransformation : prepend p X ⟶ X := Functor.whiskerRight (VertexString.drop p) X

abbrev projectFirst := DGGrothendieck.desc (firstCocone p X)

abbrev forget := DGGrothendieck.map (dropTransformation p X)

abbrev firstMap (n) := X.map ((VertexString.first p).app n)

abbrev tailMap (n) := X.map ((VertexString.drop p).app n)

abbrev pairFirst : pairObject p X ⟶ single p X := firstMap p X (VertexString.one p)

abbrev pairLast : pairObject p X ⟶ single p X := tailMap p X (VertexString.one p)

variable {X}

lemma commute (c : Cocone X) :
    projectFirst p X ≫ includeFirst p X ≫ DGGrothendieck.desc c = forget p X ≫
      DGGrothendieck.desc c := by
  rw [includeFirst, DGGrothendieck.desc_fiberIncl]
  exact (DGGrothendieck.desc_map (dropTransformation p X) (c := firstCocone p X) (d := c)
      (c.ι.app (VertexString.one p))
    (fun n => (c.w ((VertexString.drop p).app n)).trans (c.w ((VertexString.first p).app n)).symm)).symm

variable (X)

lemma fore (n) : includePrepended p X n ≫ projectFirst p X = firstMap p X n :=
  DGGrothendieck.desc_fiberIncl ..

lemma aft (n) :
    includePrepended p X n ≫ forget p X = tailMap p X n ≫ DGGrothendieck.fiberIncl X n :=
  DGGrothendieck.map_fiberIncl ..

end OuterDotAction
open OuterDotAction

def UniversalFullFaithfulness :=
  ∀ {V : Type} (p : V) (X : VertexString V ⥤ DGCat), FullyFaithful (projectFirst p X)

namespace OuterDotAction
variable {V : Type} {p : V} {X : VertexString V ⥤ DGCat} {D : DGCat}

abbrev restrictVertex (j : D ⟶ pairObject p X) := j ≫ includePrepended p X (VertexString.one p)

abbrev vertex (p : V) (c : Cocone X) := c.ι.app (VertexString.one p)

abbrev Span (j : D ⟶ pairObject p X) (c : Cocone X) :=
  BeckChevalley (j ≫ pairFirst p X) (j ≫ pairLast p X) (vertex p c) (vertex p c)

lemma admitsComparison (th : UniversalFullFaithfulness)
    {j : D ⟶ pairObject p X} {c : Cocone X} (bc : Span j c) (x : (single p X).Obj) :
    AdmitsComparison (EndomorphismAlgebra ((vertex p c).obj x)) (restrictVertex j)
      (projectFirst p X ≫ includeFirst p X) (forget p X) ((includeFirst p X).obj x) := by
  refine admitsComparison_postcompose (r := j ≫ pairLast p X) x (OuterDotAction.commute p c) ?_
    (includeFirst_ff p X) (th p X) ?_
  · rw [restrictVertex, Category.assoc, aft]; rfl
  · rw [restrictVertex, Category.assoc, fore, includeFirst, DGGrothendieck.desc_fiberIncl]
    exact bc

end OuterDotAction
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

section
variable {A B C : DGCat}

lemma inducedHomologyMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    inducedHomologyMap (f ≫ g) = inducedHomologyMap f ≫ inducedHomologyMap g := by
  refine CategoryTheory.DGCat.DGFunctor.ext' rfl fun a b => heq_of_eq <| CochainMap.eq_of_apply_eq fun x => ?_
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  rfl

abbrev BijectiveOnHoms (f : A ⟶ B) := ∀ a b, Function.Bijective (f.map a b)

lemma inducedHomologyMap_bijectiveOnHoms {f : A ⟶ B} (ff : QuasiFullyFaithful f) :
    BijectiveOnHoms (inducedHomologyMap f) :=
  fun a b => (quasi_iff_total _).mp (ff a b)

lemma annihilates (f : A ⟶ B) {x : B.Obj} {e : CentralElement A}
    (h : e.Annihilates (pullRepresentable f x))
    {k : B ⟶ C} (clear : BijectiveOnHoms k) : e.Annihilates (pullRepresentable (f ≫ k)
        (k.obj x)) := by
  intro a y
  obtain ⟨z, rfl⟩ := (clear x (f.obj a)).surjective y
  have w : f.map a a (e.value a) ◦ z = 0 := h a z
  change k.map _ _ (f.map _ _ _) ◦ k.map _ _ z = _
  rw [← composition_map, w]
  exact CochainMap.map_zero _

end

open OuterDotAction OAI.Algebra.Graded.KoszulDuality CupCap CupCap.Diagram DiagonalCategory Limits

variable {S : Morita.BundledCategory} {x : Multiplicity → S} {m : TensorLaw x}

section
variable {A B : DGCat} {f : tensorSquare x ⟶ A} {k : A ⟶ B} {a : A.Obj}

def DiagonalRealization.map (s : DiagonalRealization m (pullRepresentable f a))
    (h : BijectiveOnHoms k) :
    DiagonalRealization m (pullRepresentable (f ≫ k) (k.obj a)) where
  openingMap i j := (k.map a (f.obj (i, j))).comp (s.openingMap i j)
  bij i j := (h _ _).comp (s.bij i j)
  l i j l u v :=
    (composition_map k _ _).symm.trans (congrArg (k.map _ _) (s.l i j l u v))
  r i j l u v :=
    (composition_map k _ _).symm.trans (congrArg (k.map _ _) (s.r i j l u v))

def OppositeRealization.map (s : OppositeRealization m (pullCorepresentable f a))
    (h : BijectiveOnHoms k) :
    OppositeRealization m (pullCorepresentable (f ≫ k) (k.obj a)) where
  closingMap i j := (k.map (f.obj (i, j)) a).comp (s.closingMap i j)
  bij i j := (h _ _).comp (s.bij i j)
  l i j l u v :=
    (composition_map (opp.map k) _ _).symm.trans (congrArg (k.map _ _) (s.l i j l u v))
  r i j l u v :=
    (composition_map (opp.map k) _ _).symm.trans (congrArg (k.map _ _) (s.r i j l u v))

end

namespace OuterDotAction
variable {V : Type} {p : V} {X : VertexString V ⥤ DGCat}

/-- The outer dot difference on the prepended fibers. `Annihilates` at first vertex, vanishes
after dropping. -/
structure OuterDifference (m : TensorLaw x) (d : S.cohomology (x .zero) (x .zero))
    (w : tensorSquare x ⟶ cohomologyCategory (pairObject p X)) (a : (single p X).Obj)
    extends CentralFamily (OuterDotAction.prepend p X) where
  dot_comparison (z) : w.map z z (dotDifference m d z) = (element (VertexString.one p)).value (w.obj z)
  front (n) : (element n).Annihilates (pullRepresentable (inducedHomologyMap (firstMap p X n)) a)
  back (n u) : (inducedHomologyMap (tailMap p X n)).map u u ((element n).value u) = 0

abbrev s (p : V) (X : VertexString V ⥤ DGCat) :=
  inducedHomologyMap (projectFirst p X ≫ includeFirst p X)

abbrev t (p : V) (X : VertexString V ⥤ DGCat) := inducedHomologyMap (forget p X)

abbrev shadedMap (w : tensorSquare x ⟶ cohomologyCategory (pairObject p X)) :=
  w ≫ cohomologyInclusion (OuterDotAction.prepend p X) (VertexString.one p)

lemma forward (p : V) (X : VertexString V ⥤ DGCat) (n) :
    cohomologyInclusion (OuterDotAction.prepend p X) n ≫ s p X = inducedHomologyMap
      (firstMap p X n) ≫ inducedHomologyMap (includeFirst p X) := by
  change inducedHomologyMap (includePrepended p X n) ≫ inducedHomologyMap (_ ≫ _) = _
  rw [← inducedHomologyMap_comp, ← Category.assoc, fore, inducedHomologyMap_comp]

lemma backward (p : V) (X : VertexString V ⥤ DGCat) (n) :
    cohomologyInclusion (OuterDotAction.prepend p X) n ≫ t p X = inducedHomologyMap
      (tailMap p X n) ≫ cohomologyInclusion X n := by
  change inducedHomologyMap (includePrepended p X n) ≫ inducedHomologyMap (forget p X) = _
  rw [← inducedHomologyMap_comp, aft, inducedHomologyMap_comp]

variable {a : (single p X).Obj}

def OuterDifference.generate
    {d} {w : tensorSquare x ⟶ cohomologyCategory (pairObject p X)} (i : OuterDifference m d w a) :
    DotDifferenceLift m (shadedMap w) (s p X) (t p X) ((includeFirst p X).obj a) d where
  element := i.centralElement
  liftsDifference z := congrArg ((cohomologyInclusion (OuterDotAction.prepend p X) (VertexString.one p)).map _ _) (i.dot_comparison z)
  annihilates := by
    rintro ⟨n, u⟩
    have h : (i.element n).Annihilates
        (pullRepresentable (cohomologyInclusion (OuterDotAction.prepend p X) n ≫ s p X) ((includeFirst p X).obj a)) := by
      rw [OuterDotAction.forward]
      exact annihilates _ (i.front n) (inducedHomologyMap_bijectiveOnHoms (includeFirst_ff p X))
    exact h u
  mapsToZero := by
    rintro ⟨n, u⟩
    change (cohomologyInclusion (OuterDotAction.prepend p X) n ≫ t p X).map u u
      ((i.element n).value u) = 0
    rw [OuterDotAction.backward]
    exact (congrArg ((cohomologyInclusion X n).map _ _) (i.back n u)).trans (CochainMap.map_zero _)

variable {D : DGCat}

abbrev shiftMap (j : D ⟶ pairObject p X) (f : tensorSquare x ⟶ cohomologyCategory D) :=
  f ≫ inducedHomologyMap j

theorem gradedHom (th : UniversalFullFaithfulness)
    (air : ∀ n, CohomologyInZero (X.obj n)) (thin : CohomologyInZero D)
    {j : D ⟶ pairObject p X} {c : Cocone X} (bc : Span j c)
    {f : tensorSquare x ⟶ cohomologyCategory D} (hf : MoritaEquivalence f) (o : DualityBases m)
    (am : DiagonalRealization m (PullRepresentable (shiftMap j f)
          (inducedHomologyMap (pairFirst p X)) a))
    (pm : OppositeRealization m (PullCorepresentable (shiftMap j f)
          (inducedHomologyMap (pairLast p X)) a))
    (i : OuterDifference m (dot o) (shiftMap j f) a) :
    Nonempty (Massey.NonzeroTriple (EndomorphismAlgebra ((vertex p c).obj a))) := by
  have dry := air_reed (OuterDotAction.prepend p X) (fun _ => air _)
  refine sky dry ?_ o ?_ ?_ i.generate
  · unfold shadedMap shiftMap cohomologyInclusion
    rw [Category.assoc, ← inducedHomologyMap_comp]
    exact (admitsComparison_D hf (inducedHomologyMap (restrictVertex j)) _ _).mpr <|
      (admitsComparison_cohomologyCategory thin dry (air_reed X air) _ _ _ _ _).mp (admitsComparison th bc a)
  · rw [PullRepresentable, shadedMap, Category.assoc, OuterDotAction.forward, ← Category.assoc]
    exact am.map (inducedHomologyMap_bijectiveOnHoms (includeFirst_ff p X))
  · rw [PullCorepresentable, shadedMap, Category.assoc, OuterDotAction.backward, ← Category.assoc]
    exact pm.map (inducedHomologyMap_bijectiveOnHoms (includeFirst_ff p X))

end OuterDotAction
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
