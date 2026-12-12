import OAI.CategoryTheory.DG.SeamSubstitution
import OAI.Geometry.ExoticSphere.MeridianTrace.OuterDotAction

/-!
The Künneth comparison tracks marked classes through tensor products, composition and Hochschild
chains.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open Function (Bijective)

section
variable {X Y : Cochain} {f : Hom X Y}

def isoInverse (h : Bijective f) : Hom Y X :=
  @inv _ _ _ _ f ((Chains.iso_iff _).mpr h)

lemma after_isoInverse (h : Bijective f) (y) : f (isoInverse h y) = y := by
  have e : (show Y ⟶ X from isoInverse h) ≫ f = 𝟙 Y :=
    @IsIso.inv_hom_id _ _ _ _ f ((Chains.iso_iff _).mpr h)
  exact congrArg (fun i : Hom Y Y => i y) e

lemma isoInverse_after (h : Bijective f) (x) : isoInverse h (f x) = x :=
  h.injective (after_isoInverse h (f x))

lemma isoInverse_bij (h : Bijective f) : Bijective (isoInverse h) :=
  ⟨Function.LeftInverse.injective (after_isoInverse h),
   Function.RightInverse.surjective (isoInverse_after h)⟩

end

variable {A B C : DGCat}
variable {a a' a'' : A.Obj} {b b' b'' : B.Obj} {c c' : C.Obj}

/-- Induced map between chosen endpoints. -/
def mapHom (f : A ⟶ B) (u : f.obj a = b) (v : f.obj a' = b') :
    Hom (A.homComplex a a') (B.homComplex b b') := u ▸ v ▸ f.map a a'

structure MapsTo (f : A ⟶ B) (x : A.homComplex a a') (y : B.homComplex b b') : Prop where
  first : f.obj a = b
  last : f.obj a' = b'
  map_eq : mapHom f first last x = y

variable {f : A ⟶ B} {g : B ⟶ C}
  {x : A.homComplex a a'} {y : B.homComplex b b'} {z : C.homComplex c c'}

lemma mapHom_bijective (hf : BijectiveOnHoms f) (u : f.obj a = b) (v : f.obj a' = b') :
    Bijective (mapHom f u v) := by cases u; cases v; exact hf _ _

lemma mapHom_represents (f : A ⟶ B) (u : f.obj a = b) (v : f.obj a' = b') (x : A.homComplex a a') :
    MapsTo f x (mapHom f u v x) := ⟨u, v, rfl⟩

lemma isoInverse_mapsTo (hf : BijectiveOnHoms f) (u : f.obj a = b) (v : f.obj a' = b') (y) :
    MapsTo f (isoInverse (mapHom_bijective hf u v) y) y := ⟨u, v, after_isoInverse _ _⟩

lemma map_mapsTo (f : A ⟶ B) (x : A.homComplex a a') :
    MapsTo f x (f.map _ _ x) := mapHom_represents f rfl rfl x

namespace MapsTo

lemma image {y : B.homComplex (f.obj a) (f.obj a')} (h : MapsTo f x y) :
    f.map _ _ x = y := h.map_eq

lemma uniq {y' : B.homComplex b b'} (h : MapsTo f x y) (h' : MapsTo f x y') :
    y = y' := h.map_eq.symm.trans h'.map_eq

lemma same {x' : A.homComplex a a'} (h : MapsTo f x y) (h' : MapsTo f x' y)
    (hf : BijectiveOnHoms f) :
    x = x' := (mapHom_bijective hf _ _).injective (h.map_eq.trans h'.map_eq.symm)

lemma then_iff (h : MapsTo f x y) :
    MapsTo (f ≫ g) x z ↔ MapsTo g y z := by
  rcases h with ⟨rfl, rfl, rfl⟩
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact map_mapsTo _ _
  · rintro ⟨rfl, rfl, rfl⟩; exact map_mapsTo _ _

lemma unit (e : f.obj a = b) : MapsTo f (A.unit a) (B.unit b) := by
  cases e
  exact ⟨rfl, rfl, f.map_unit _⟩

lemma mul {u : A.homComplex a' a''} {v : B.homComplex b' b''}
    (h : MapsTo f u v) (k : MapsTo f x y) :
    MapsTo f (u ◦ x) (v ◦ y) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  rcases k with ⟨rfl, _, rfl⟩
  exact ⟨rfl, rfl, f.map_comp ..⟩

end MapsTo

/-- Specify a functor by object-level lifting against a fully faithful inclusion. -/
abbrev liftThrough (hf : BijectiveOnHoms f) (k : C ⟶ B) (t : C.Obj → A.Obj)
    (p : ∀ i, f.obj (t i) = k.obj i) : C ⟶ A where
  obj := t
  map i j := (isoInverse (mapHom_bijective hf (p i) (p j))).comp (k.map i j)
  map_comp := by
    intro i j l x y
    refine MapsTo.same (isoInverse_mapsTo hf (p i) (p l) (k.map _ _ ((C.comp _ _ _).e x y))) ?_ hf
    rw [k.map_comp]
    exact MapsTo.mul (isoInverse_mapsTo hf (p j) (p l) _) (isoInverse_mapsTo hf (p i) (p j) _)
  map_unit := by
    intro i
    refine MapsTo.same (isoInverse_mapsTo hf (p i) (p i) (k.map _ _ (C.unit i))) ?_ hf
    rw [k.map_unit]
    exact MapsTo.unit (p i)

lemma liftThrough_mapsTo (hf : BijectiveOnHoms f) {k : C ⟶ B} {t : C.Obj → A.Obj}
    (p : ∀ i, f.obj (t i) = k.obj i) (h : MapsTo k z y) :
    MapsTo f ((liftThrough hf k t p).map _ _ z) y := by
  rcases h with ⟨rfl, rfl, rfl⟩
  exact isoInverse_mapsTo hf (p c) (p c') _

lemma bijectiveOnHoms_liftThrough (hf : BijectiveOnHoms f) {k : C ⟶ B} (hk : BijectiveOnHoms k)
    (t p) :
    BijectiveOnHoms (liftThrough hf k t p) := fun i j => (isoInverse_bij _).comp (hk i j)

lemma BijectiveOnHoms.comp (hf : BijectiveOnHoms f) (hg : BijectiveOnHoms g) :
    BijectiveOnHoms (f ≫ g) :=
  fun i j => (hg ..).comp (hf i j)

lemma BijectiveOnHoms.ff (hf : BijectiveOnHoms f) : QuasiFullyFaithful f :=
  fun i j => quasi_bij _ (hf i j)

lemma BijectiveOnHoms.tensor {D : DGCat} (hf : BijectiveOnHoms f) {k : C ⟶ D}
    (hk : BijectiveOnHoms k) :
    BijectiveOnHoms (f ⊗ₘ k) := by
  rintro ⟨a, c⟩ ⟨a', c'⟩
  let u : A.homComplex a a' ⟶ _ := f.map _ _
  let v : C.homComplex c c' ⟶ _ := k.map _ _
  have : IsIso u := (Chains.iso_iff u).mpr (hf a a')
  have : IsIso v := (Chains.iso_iff v).mpr (hk c c')
  exact (Chains.iso_iff (u ⊗ₘ v)).mp inferInstance

abbrev GradedHom (A : DGCat) := (cohomologyCategory A).homComplex

abbrev identityClass {A : DGCat} := (cohomologyCategory A).unit

abbrev MapsClassTo (f : A ⟶ B) (x : GradedHom A a a') (y : GradedHom B b b') :=
  MapsTo (inducedHomologyMap f) x y

variable {X : GradedHom A a a'} {Y : GradedHom B b b'} {Z : GradedHom C c c'}

lemma inducedHomologyMap_id (A : DGCat) : inducedHomologyMap (𝟙 A) = 𝟙 (cohomologyCategory A) := by
  refine CategoryTheory.DGCat.DGFunctor.ext' rfl fun a b => heq_of_eq <| CochainMap.eq_of_apply_eq fun x => ?_
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj x
  rfl

lemma mapsClassTo_id (X : GradedHom A a a') : MapsClassTo (𝟙 A) X X := by
  unfold MapsClassTo
  rw [inducedHomologyMap_id]
  exact map_mapsTo _ _

lemma mapsClassTo_then (h : MapsClassTo f X Y) : MapsClassTo (f ≫ g) X Z ↔ MapsClassTo g Y Z := by
  rw [MapsClassTo, inducedHomologyMap_comp]
  exact h.then_iff

lemma mapsClassTo_seq (h : MapsClassTo f X Y) (k : MapsClassTo g Y Z) : MapsClassTo (f ≫ g) X Z :=
  (mapsClassTo_then h).mpr k

abbrev tensorHomology : Pairing (GradedHom A a a') (GradedHom B b b')
    (GradedHom (A ⊗ B) (a, b) (a', b')) :=
  (product (A.homComplex a a') (B.homComplex b b')).H

abbrev tensorPair := (tensorHomology (A := A) (B := B) (a := a) (a' := a') (b := b) (b' := b')).e

lemma tensorPair_mul {U : GradedHom A a' a''} {V : GradedHom B b' b''}
    {i j : Degree} (hv : V ∈ (GradedHom B b' b'').G i) (hx : X ∈ (GradedHom A a a').G j) :
    tensorPair U V ◦ tensorPair X Y = koszulSign i j • tensorPair (U ◦ X) (V ◦ Y) :=
  Morita.Kunneth.shuffle (A.comp ..) (B.comp ..) U hv hx Y

lemma tensorPair_concentratedHoms (h : ConcentratedInZero (GradedHom A a a'))
    (U : GradedHom A a' a'') (V : GradedHom B b' b'')
    (X : GradedHom A a a') (Y : GradedHom B b b') :
    tensorPair U V ◦ tensorPair X Y = tensorPair (U ◦ X) (V ◦ Y) := by
  induction X using h.ind with
  | add => simp [*]
  | gr i hi X hx =>
    induction V using (GradedHom B b' b'').cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hv => rw [tensorPair_mul hv hx]; simp [koszulSign,hi]

lemma mapsClassTo_tensorPair {D : DGCat} {k : C ⟶ D} {d d' : D.Obj} {U : GradedHom D d d'}
    (h : MapsClassTo f X Y) (j : MapsClassTo k Z U) :
    MapsClassTo (f ⊗ₘ k) (tensorPair X Z) (tensorPair Y U) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  rcases j with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, Morita.Kunneth.tensorComparison_map (f.map ..) (k.map ..) X Z⟩

private abbrev balancedTensor (a a' : A.Obj) (b b' : B.Obj) :
    Hom (GradedHom A a a' ⊗ GradedHom B b b') (GradedHom (A ⊗ B) (a, b) (a', b')) :=
  Morita.Kunneth.tensorComparison _ _

private lemma balancedTensor_tm (X : GradedHom A a a') (Y : GradedHom B b b') :
    DotAction.balancedTensor a a' b b' (((product _ _).e X) Y) = tensorPair X Y := rfl

private lemma balancedTensor_mul (x : tensor (GradedHom A a' a'') (GradedHom B b' b''))
    (y : tensor (GradedHom A a a') (GradedHom B b b')) :
    DotAction.balancedTensor a a'' b b'' ((Tensor.pair ((cohomologyCategory A).comp ..)
          ((cohomologyCategory B).comp ..)).e x y) =
      DotAction.balancedTensor _ _ _ _ x ◦ DotAction.balancedTensor _ _ _ _ y := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp u v _ _ _ hv =>
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp _ _ _ _ h _ =>
      rw [Tensor.pair_eq _ _ hv h, CochainMap.map_smul, balancedTensor_tm, balancedTensor_tm,
          balancedTensor_tm]
      exact (tensorPair_mul hv h).symm

abbrev kunneth (A B : DGCat) :
    cohomologyCategory A ⊗ cohomologyCategory B ⟶ cohomologyCategory (A ⊗ B) where
  obj := id
  map _ _ := DotAction.balancedTensor _ _ _ _
  map_comp x y := balancedTensor_mul x y
  map_unit _ := rfl

lemma kunneth_bijectiveOnHoms : BijectiveOnHoms (kunneth A B) :=
  fun _ _ => Morita.Kunneth.tensorComparison_bijective

lemma mapsClassTo_rightPt (X : GradedHom A a a') (b : B.Obj) :
    MapsClassTo (rightPt A b) X (tensorPair X (identityClass b)) := by
  rw [← Grassmann.alongA_eq]
  obtain ⟨x, _, rfl⟩ := (A.homComplex a a').surj X
  exact ⟨rfl, rfl, Cochain.cl_congr _ (W_tm b x)⟩

lemma mapsClassTo_leftPt (a : A.Obj) (Y : GradedHom B b b') :
    MapsClassTo (leftPt a B) Y (tensorPair (identityClass a) Y) := by
  rw [← Grassmann.alongB_eq]
  obtain ⟨y, _, rfl⟩ := (B.homComplex b b').surj Y
  exact ⟨rfl, rfl, Cochain.cl_congr _ (E_tm a y)⟩

lemma ConcentratedInZero.reflect {X Y : Cochain} {f : Hom X Y} (hf : Bijective f)
    (hy : ConcentratedInZero Y) :
    ConcentratedInZero X := by
  intro i hi x hx
  apply hf.injective
  rw [CochainMap.map_zero]
  exact hy hi (f.preservesDegree hx)

lemma ConcentratedInZero.cast {X Y : Cochain} {f : Hom X Y} (hx : ConcentratedInZero X)
    (hf : Bijective f) :
    ConcentratedInZero Y := hx.reflect (isoInverse_bij hf)

lemma ConcentratedInZero.above {x : A.Obj} {y : A.Obj} (hf : QuasiFullyFaithful f)
    (u : f.obj x = b) (v : f.obj y = b') (h : ConcentratedInZero (GradedHom B b b')) :
    ConcentratedInZero (GradedHom A x y) := h.reflect (mapHom_bijective
        (inducedHomologyMap_bijectiveOnHoms hf) u v)

lemma ConcentratedInZero.tensorPair (h : ConcentratedInZero (GradedHom A a a'))
    (k : ConcentratedInZero (GradedHom B b b')) :
    ConcentratedInZero (GradedHom (A ⊗ B) (a, b) (a', b')) :=
  (h.tensor k).cast (@kunneth_bijectiveOnHoms A B (a, b) (a', b'))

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

open OAI.CategoryTheory.DG.BarGluing

universe u

variable {C : Type u} [WordGrammar C] {a b : C} {x y z : TermContext C}
variable (F : SplitDiagram (TermContext C) DGCat)

abbrev peelOne (a : C) (x) := F.splitPartition (.first a x)

abbrev plug (p : NullaryOp ctx⟦a⟧) (j : (F.obj x).Obj) := (F.act (insertOp p x)).obj j

lemma plug_peel (p : NullaryOp ctx⟦a⟧) (j : (F.obj x).Obj) :
    (peelOne F a x).obj (plug F p j) = (F.nullaryValue p, j) :=
  DGCat.obj_congr (insertOp_split ..) j

lemma act_seq (m : BarGluing.ActiveMap x y) (n : BarGluing.ActiveMap y z) (i) :
    (F.act (m ≫ n)).obj i = (F.act n).obj ((F.act m).obj i) :=
  DGCat.obj_congr (F.act_comp m n) i

lemma both_plug (p : NullaryOp ctx⟦a⟧) (m : BarGluing.ActiveMap ctx⟦a⟧ ctx⟦b⟧)
    (n : BarGluing.ActiveMap x y) (j) :
    (F.act (consMap m n)).obj (plug F p j) = plug F (p ≫ m) ((F.act n).obj j) := by
  unfold plug
  rw [← act_seq, insertOp_consMap, act_seq]

section
open OAI.CategoryTheory.DG.ContextPartition OAI.CategoryTheory.DG.WordTerm

def insertLabels (a : C) (q : NullaryOp x) : BarGluing.ActiveMap ctx⟦a⟧ (x.cons a) :=
  splitMap (rightEmpty _) (𝟙 _) q

lemma cohomologyMap_refill (a : C) (q : NullaryOp x) (v : WordTerm y a) :
    BarGluing.subst (insertLabels a q) vt⟦v⟧ = cons v (BarGluing.subst q WordTerm.nil) := by
  have n : mapTerms (rightEmpty _).snd vt⟦v⟧ = WordTerm.nil := funext fun i => Fin.elim0 i
  rw [insertLabels, subst_splitMap, n, BarGluing.subst_id,
      show (rightEmpty _).fst = 𝟙 (ctx⟦a⟧) from rfl, mapTerms_id, head_cons]

lemma comp_insertLabels_eq_comp_insertOp (p : NullaryOp ctx⟦a⟧) (q : NullaryOp x) :
    p ≫ insertLabels a q = q ≫ insertOp p x := by
  refine subst_ext (tuple_nil ?_)
  have e (w : Tuple ctx⟦⟧ ctx⟦a⟧) : w = vt⟦head w⟧ :=
    funext (Fin.cases rfl (fun i => Fin.elim0 i))
  rw [BarGluing.subst_comp, BarGluing.subst_comp, e (BarGluing.subst p WordTerm.nil),
      cohomologyMap_refill, subst_insertOp]

lemma refill_plug (p : NullaryOp ctx⟦a⟧) (q : NullaryOp x) :
    (F.act (insertLabels a q)).obj (F.nullaryValue p) = plug F p (F.nullaryValue q) := by
  rw [← F.nullaryValue_comp, comp_insertLabels_eq_comp_insertOp, F.nullaryValue_comp]

open Category BraidedCategory

lemma refill_peel (a : C) (q : NullaryOp x) :
    F.act (insertLabels a q) ≫ peelOne F a x = rightPt _ (F.nullaryValue q) := by
  let e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  have h : (F.unit e).inv ≫ F.act q = point (F.nullaryValue q) :=
    DGCat.unit_ext rfl
  have flip :
      F.splitPartition (rightEmpty ctx⟦a⟧) = F.splitPartition (leftEmpty ctx⟦a⟧) ≫ (β_ _ _).hom :=
    F.flip (leftEmpty ctx⟦a⟧).cuts
  have k : F.splitPartition (rightEmpty ctx⟦a⟧) ≫ (𝟙 _ ⊗ₘ (F.unit e).hom) = (ρ_ _).inv := by
    rw [flip, assoc, id_tensorHom, ← braiding_naturality_left, ← assoc]
    unfold SplitDiagram.splitPartition
    rw [F.cons _ rfl, leftUnitor_inv_braiding]
  simp only [insertLabels, peelOne, splitMap_split, SplitDiagram.act_id]
  rw [rightPt, ← h, ← k, assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc, id_comp]

end

lemma bijectiveOnHoms_peel (s : F.Segal) :
    BijectiveOnHoms (inducedHomologyMap (peelOne F a x)) :=
  inducedHomologyMap_bijectiveOnHoms (s _).1

abbrev HomAt {x : TermContext C} := GradedHom (F.obj x)

variable {i i' i'' : (F.obj ctx⟦a⟧).Obj} {j j' j'' : (F.obj x).Obj} {k k' k'' : (F.obj y).Obj}

def MapsTensorTo (m : BarGluing.ActiveMap (x.cons a) y) (p p' : NullaryOp ctx⟦a⟧)
    (u : HomAt F i i') (v : HomAt F j j') (w : HomAt F k k') :=
  ∃ z : HomAt F (plug F p j) (plug F p' j'),
    MapsClassTo (peelOne F a x) z (tensorPair u v) ∧ MapsClassTo (F.act m) z w

structure MatchesEndpoints (m : BarGluing.ActiveMap (x.cons a) y) (p : NullaryOp ctx⟦a⟧)
    (i : (F.obj ctx⟦a⟧).Obj) (j : (F.obj x).Obj) (k : (F.obj y).Obj) : Prop where
  starts : F.nullaryValue p = i
  mapsToLabel : (F.act m).obj (plug F p j) = k

variable {F} {m : BarGluing.ActiveMap (x.cons a) y} {p p' p'' : NullaryOp ctx⟦a⟧}

lemma MatchesEndpoints.restrictOne_insert (h : MatchesEndpoints F m p i j k) :
    (peelOne F a x).obj (plug F p j) = (i, j) := by
  rw [plug_peel, h.starts]

def labelTransport (s : F.Segal)
    (h : MatchesEndpoints F m p i j k) (h' : MatchesEndpoints F m p' i' j' k') :
    Pairing (HomAt F i i') (HomAt F j j') (HomAt F k k') :=
  tensorHomology.post ((mapHom (inducedHomologyMap (F.act m)) h.mapsToLabel h'.mapsToLabel).comp <|
    isoInverse (mapHom_bijective (bijectiveOnHoms_peel F s) h.restrictOne_insert h'.restrictOne_insert))

lemma track_mapsTensorTo (s : F.Segal)
    (h : MatchesEndpoints F m p i j k) (h' : MatchesEndpoints F m p' i' j' k') (u v) :
    MapsTensorTo F m p p' u v ((labelTransport s h h').e u v) :=
  ⟨_, isoInverse_mapsTo (bijectiveOnHoms_peel F s) h.restrictOne_insert h'.restrictOne_insert _,
    mapHom_represents (inducedHomologyMap (F.act m)) h.mapsToLabel h'.mapsToLabel _⟩

namespace MapsTensorTo
variable {u : HomAt F i i'} {v : HomAt F j j'} {w : HomAt F k k'}

lemma uniq (s : F.Segal) {w' : HomAt F k k'}
    (h : MapsTensorTo F m p p' u v w) (h' : MapsTensorTo F m p p' u v w') : w = w' := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := h'
  obtain rfl := a.same c (bijectiveOnHoms_peel F s)
  exact b.uniq d

lemma unit (h : MatchesEndpoints F m p i j k) :
    MapsTensorTo F m p p (identityClass i) (identityClass j) (identityClass k) :=
  ⟨_, MapsTo.unit h.restrictOne_insert, MapsTo.unit h.mapsToLabel⟩

lemma mul (dry : ConcentratedInZero (HomAt F i i'))
    {u' : HomAt F i' i''} {v' : HomAt F j' j''} {w' : HomAt F k' k''}
    (h : MapsTensorTo F m p' p'' u' v' w') (g : MapsTensorTo F m p p' u v w) :
    MapsTensorTo F m p p'' (u' ◦ u) (v' ◦ v) (w' ◦ w) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := g
  exact ⟨_, tensorPair_concentratedHoms dry u' v' u v ▸ a.mul c, b.mul d⟩

lemma via (s : F.Segal)
    {t : HomAt F (plug F p j) (plug F p' j')}
    (a : MapsClassTo (peelOne F _ _) t (tensorPair u v)) :
    MapsTensorTo F m p p' u v w ↔ MapsClassTo (F.act m) t w := by
  constructor
  · rintro ⟨_, b, c⟩
    obtain rfl := a.same b (bijectiveOnHoms_peel F s)
    exact c
  · exact fun c => ⟨_, a, c⟩

lemma post (s : F.Segal) {n : BarGluing.ActiveMap y z}
    {l l' : (F.obj z).Obj} {w' : HomAt F l l'}
    (h : MapsTensorTo F m p p' u v w) :
    MapsTensorTo F (m ≫ n) p p' u v w' ↔ MapsClassTo (F.act n) w w' := by
  obtain ⟨_, a, b⟩ := h
  rw [MapsTensorTo.via s a, F.act_comp]
  exact mapsClassTo_then b

lemma postcompose (h : MapsTensorTo F m p p' u v w)
    {n : BarGluing.ActiveMap y z} {l l' : (F.obj z).Obj} {w' : HomAt F l l'}
    (g : MapsClassTo (F.act n) w w') :
    MapsTensorTo F (m ≫ n) p p' u v w' := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a, by rw [F.act_comp]; exact mapsClassTo_seq b g⟩

lemma unit_iff (s : F.Segal) (e : F.nullaryValue p = i) :
    MapsTensorTo F m p p (identityClass i) v w ↔ MapsClassTo (F.act (atGenerator m p)) v w := by
  subst i
  let t : HomAt F (plug F p j) (plug F p j') :=
    (inducedHomologyMap (F.act (insertOp p x))).map _ _ v
  have h : MapsClassTo (F.act (insertOp p x)) v t := map_mapsTo _ _
  have k : MapsClassTo (peelOne F a x) t (tensorPair (identityClass (F.nullaryValue p)) v) := by
    apply (mapsClassTo_then h).mp
    rw [peelOne, insertOp_split]
    exact mapsClassTo_leftPt _ v
  rw [MapsTensorTo.via s k, atGenerator, F.act_comp]
  exact (mapsClassTo_then h).symm

lemma hochschildChains (s : F.Segal) (e : F.nullaryValue p = i) (e' : F.nullaryValue p' = i')
    {q : NullaryOp x} (f : F.nullaryValue q = j) :
    MapsTensorTo F m p p' u (identityClass j) w ↔ MapsClassTo (F.act (insertLabels a q ≫ m)) u
      w := by
  subst i i' j
  let h :=
    mapHom_represents (inducedHomologyMap (F.act (insertLabels a q))) (refill_plug F p q)
      (refill_plug F p' q) u
  rw [F.act_comp]
  refine (MapsTensorTo.via s ?_).trans (mapsClassTo_then h).symm
  apply (mapsClassTo_then h).mp
  rw [refill_peel]
  exact mapsClassTo_rightPt _ _

lemma pre (s : F.Segal) (e : F.nullaryValue p = i) (e' : F.nullaryValue p' = i')
    {m : BarGluing.ActiveMap (z.cons b) y} {r : BarGluing.ActiveMap ctx⟦a⟧ ctx⟦b⟧}
      {t : BarGluing.ActiveMap x z}
    {ii ii' : (F.obj ctx⟦b⟧).Obj} {jj jj' : (F.obj z).Obj}
    {uu : HomAt F ii ii'} {vv : HomAt F jj jj'}
    (h : MapsClassTo (F.act r) u uu) (g : MapsClassTo (F.act t) v vv) :
    MapsTensorTo F m (p ≫ r) (p' ≫ r) uu vv w ↔ MapsTensorTo F (consMap r t ≫ m) p p' u v w := by
  subst i i'
  have f := g.first
  have l := g.last
  subst jj jj'
  obtain ⟨c, h0⟩ : ∃ m : HomAt F (plug F p j) (plug F p' j'),
      MapsClassTo (peelOne F a x) m (tensorPair u v) :=
    ⟨_, isoInverse_mapsTo (bijectiveOnHoms_peel F s) (plug_peel F p j) (plug_peel F p' j') _⟩
  obtain ⟨d, h1⟩ : ∃ n : HomAt F (plug F (p ≫ r) ((F.act t).obj j))
      (plug F (p' ≫ r) ((F.act t).obj j')), MapsClassTo (F.act (consMap r t)) c n :=
    ⟨_, mapHom_represents (inducedHomologyMap (F.act (consMap r t))) (both_plug F p r t j) (both_plug F p' r t j') _⟩
  have h2 : MapsClassTo (peelOne F b z) d (tensorPair uu vv) := by
    apply (mapsClassTo_then h1).mp
    rw [peelOne, consMap_split]
    exact mapsClassTo_seq h0 (mapsClassTo_tensorPair h g)
  rw [MapsTensorTo.via s h2, MapsTensorTo.via s h0, F.act_comp]
  exact (mapsClassTo_then h1).symm

end MapsTensorTo

end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
