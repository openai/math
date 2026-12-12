import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.DerivedSplitExtension
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.Pointing
import OAI.CategoryTheory.DG.ProjectiveCofibrations
import OAI.CategoryTheory.DG.SplitColimits

/-!
Taking the endomorphism algebra of each chosen point gives an algebra diagram compatible with
restriction and derived comparison maps.
-/

/-! ## Forgetful functor -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

variable {J : Type*} [Category* J] [HasProjections J]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

variable (J C)

open Under

private def forgetPointsObj (X : SplitDiagram J (Under (𝟙_ C))) : SplitDiagram J C where
  obj x := (X.obj x).right
  map h := (X.map h).right
  split c := (X.split c).right
  unit e := (Under.forget _).mapIso (X.unit e)
  map_id x := congrArg (fun f => f.right) (X.map_id x)
  map_comp h k := congrArg (fun f => f.right) (X.map_comp h k)
  unit_natural h e e' := congrArg (fun f => f.right) (X.unit_natural h e e')
  natural cx cy hf hl hr el er :=
    congrArg (fun f => f.right) (X.natural cx cy hf hl hr el er)
  flip c := congrArg (fun f => f.right) (X.flip c)
  cons c eq he := congrArg (fun f => f.right) (X.cons c eq he)
  coassoc d e f g a b c := congrArg (fun f => f.right) (X.coassoc d e f g a b c)

def SplitDiagram.forgetPoints : SplitDiagram J (Under (𝟙_ C)) ⥤ SplitDiagram J C where
  obj X := forgetPointsObj _ _ X
  map f := {
    app := fun x => (f.app x).right
    natural := fun h => congrArg (fun g => g.right) (f.natural h)
    unit := fun e => congrArg (fun g => g.right) (f.unit e)
    split := fun c => congrArg (fun g => g.right) (f.split c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {J C}
namespace SplitDiagram

def underlyingPoints (X : SplitDiagram J (Under (𝟙_ C))) :
    Pointing ((forgetPoints J C).obj X) where
  point x := (X.obj x).hom
  natural h := Under.w (X.map h)
  unit e := Under.w (X.unit e).hom
  split c := Under.w (X.split c)

variable (J C)

theorem homotopical_forgetPoints [Relative C] :
    Homotopical (forgetPoints J C) := fun _ _ _ h => h

variable [HasInitialNullary J]

theorem homotopical_pointed [Relative C] :
    Homotopical (pointed J C) := fun _ _ _ h => h

omit [HasInitialNullary J] in
instance : (forgetPoints J C).Faithful where
  map_injective e :=
    SplitDiagram.Hom.ext (funext fun x => UnderMorphism.ext
      (congrArg (fun f => f.app x) e))

instance : (forgetPoints J C).Full where
  map_surjective {X Y} f := ⟨X.underlyingPoints.map Y.underlyingPoints f, rfl⟩

end SplitDiagram

variable [HasInitialNullary J] [Relative C]
open SplitDiagram

namespace Pointing

variable {X Y Z : SplitDiagram J C}
variable (r : Pointing X) (s : Pointing Y) (t : Pointing Z)

def lift (f : DerivedHom X Y) :
    DerivedHom r.pointed s.pointed :=
  (Subsingleton.elim X.pointing r) ▸
  (Subsingleton.elim Y.pointing s) ▸ (homotopical_pointed J C).map f

lemma lift_ho (f : X ⟶ Y) :
    r.lift s (ho f) = ho (r.map s f) := by
  rw [Subsingleton.elim r X.pointing, Subsingleton.elim s Y.pointing]
  exact (homotopical_pointed J C).map_ho f

lemma lift_id :
    r.lift r (𝟙 _) = 𝟙 _ := by
  rw [Subsingleton.elim r X.pointing]
  exact (homotopical_pointed J C).map_id X

lemma lift_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    r.lift t (f ≫ g) = r.lift s f ≫ s.lift t g := by
  rw [Subsingleton.elim r X.pointing, Subsingleton.elim s Y.pointing,
    Subsingleton.elim t Z.pointing]
  exact (homotopical_pointed J C).map_comp f g

instance (f : DerivedHom X Y) [IsIso f] : IsIso (r.lift s f) :=
  ⟨s.lift r (inv f),
   by rw [← lift_comp, IsIso.hom_inv_id, lift_id],
   by rw [← lift_comp, IsIso.inv_hom_id, lift_id]⟩

lemma forgetPoints_lift (f : DerivedHom X Y) :
    (homotopical_forgetPoints J C).map (r.lift s f) = f := by
  rw [Subsingleton.elim r X.pointing, Subsingleton.elim s Y.pointing]
  exact HoAction.same ((homotopical_pointed J C).hoAction.trans
      (homotopical_forgetPoints J C).hoAction)
    .refl (fun g => by simp; rfl) f

end Pointing

lemma SplitDiagram.lift_forgetPoints {X Y : SplitDiagram J (Under (𝟙_ C))} (f : DerivedHom X Y) :
    X.underlyingPoints.lift Y.underlyingPoints ((homotopical_forgetPoints J C).map f) = f :=
  let P : HoAction (fun x : SplitDiagram J (Under (𝟙_ C)) => x) := {
    map := fun {x y} f => x.underlyingPoints.lift y.underlyingPoints
      ((homotopical_forgetPoints J C).map f)
    id := fun _ => by rw [Homotopical.map_id]; exact Pointing.lift_id _
    comp := fun _ _ => by rw [Homotopical.map_comp]; exact Pointing.lift_comp .. }
  P.same .refl (fun g => by
    simp only [P, Homotopical.map_ho, Pointing.lift_ho, HoAction.refl_apply]
    rfl) f

lemma SplitDiagram.forgetPoints_ext {X Y : SplitDiagram J (Under (𝟙_ C))} {f g : DerivedHom X Y}
    (h : (homotopical_forgetPoints J C).map f = (homotopical_forgetPoints J C).map g) :
    f = g := by
  rw [← lift_forgetPoints f, h, lift_forgetPoints]

omit [HasInitialNullary J] in
lemma SplitDiagram.Segal.pointed {X : SplitDiagram J C} (h : X.Segal) (r : Pointing X) :
    r.pointed.Segal := h

omit [SymmetricCategory C] in
instance UnderUnit.relativeTensor [RelativeTensor C] :
    RelativeTensor (Under (𝟙_ C)) where
  tensor := by
    intro x y z w f g u v
    exact WeakEq.tensor (f := f.right) (g := g.right) u v

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

variable {J : Type*} [Category* J] [HasProjections J]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

variable {K : Type*} [Category* K] [HasProjections K]
  {F : J ⥤ K} {X Y : SplitDiagram K C}

open SplitDiagram

namespace Pointing

variable (r : Pointing X) (s : Pointing Y) (h : PreservesCuts F)

def pull : Pointing (h.pullObj X) where
  point x := r.point (F.obj x)
  natural _ := r.natural _
  unit _ := r.unit _
  split _ := r.split _

variable [Relative C]

lemma forgetPoints_pull {P Q : SplitDiagram K (Under (𝟙_ C))} (f : DerivedHom P Q) :
    (homotopical_forgetPoints J C).map ((h.homotopical_pull _).map f) =
    (h.homotopical_pull C).map ((homotopical_forgetPoints K C).map f) :=
  HoAction.same
    ((h.homotopical_pull _).hoAction.trans (homotopical_forgetPoints J C).hoAction)
    ((homotopical_forgetPoints K C).hoAction.trans (h.homotopical_pull C).hoAction)
    (fun _ => by simp; rfl) f

lemma lift_pull [HasInitialNullary J] [HasInitialNullary K] (f : DerivedHom X Y) :
    (r.pull h).lift (s.pull h) ((h.homotopical_pull C).map f) =
    (h.homotopical_pull _).map (r.lift s f) := by
  apply SplitDiagram.forgetPoints_ext
  rw [forgetPoints_lift, forgetPoints_pull, forgetPoints_lift]

end Pointing

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]

namespace Pointing
open UnderUnit Functor LaxMonoidal OplaxMonoidal
variable (r : Pointing X) (s : Pointing Y) (G : C ⥤ D) [G.Braided]

def post : Pointing ((SplitDiagram.post K G).obj X) where
  point x := ε G ≫ G.map (r.point x)
  natural a := by rw [post_obj_map, assoc, ← G.map_comp, r.natural]
  unit e := by
    rw [post_obj_unit, assoc, ← G.map_comp_assoc, r.unit, G.map_id, id_comp, Monoidal.ε_η]
  split c := by
    rw [post_obj_split, assoc, ← G.map_comp_assoc, r.split, ← assoc, ← pair_map,
      assoc, Monoidal.μ_δ, comp_id]

end Pointing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

open BigradedDG.Morita.DGAlgebra

variable {J : Type*} [Category* J] [HasProjections J]

namespace Pointing

lemma homotopical_endAlg : Homotopical endAlg :=
  fun _ _ _ w => endAlg_we w.1

variable {X Y Z : SplitDiagram J DG.DGCat}
variable (r : Pointing X) (s : Pointing Y) (t : Pointing Z)

def endAlgebra : SplitDiagram J BigradedDG.Morita.DGAlgebra :=
  (SplitDiagram.post J endAlg).obj r.pointed

lemma segal_endAlgebra (h : X.Segal) : r.endAlgebra.Segal :=
  (h.pointed r).post homotopical_endAlg

variable [HasInitialNullary J]

def endAlgebraMap (f : X ⟶ Y) : r.endAlgebra ⟶ s.endAlgebra :=
  (SplitDiagram.post J endAlg).map (r.map s f)

def endAlgebraLift (f : DerivedHom X Y) : DerivedHom r.endAlgebra s.endAlgebra :=
  (homotopical_endAlg.splitDiagramPost J).map (r.lift s f)

instance (f : DerivedHom X Y) [IsIso f] : IsIso (r.endAlgebraLift s f) :=
  (homotopical_endAlg.splitDiagramPost J).hoAction.isIso (r.lift s f)

end Pointing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

open SplitDiagram
variable {J K : Type} [SmallCategory J] [SmallCategory K] [HasProjections J] [HasProjections K]

namespace Homotopical

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] [Relative D]
  {F : C ⥤ D} [F.Braided] (d : Homotopical F)
  {X Y : SplitDiagram J C}

def hoPostSplit : HoAction (postObj (J := J) F) :=
  (d.splitDiagramPost J).hoAction

theorem hoPostSplit_ho (f : X ⟶ Y) :
    d.hoPostSplit (ho f) = ho ((SplitDiagram.post J F).map f) :=
  (d.splitDiagramPost J).map_ho _

theorem view_hoPostSplit (x : J) (f : DerivedHom X Y) :
    derivedEval x (d.hoPostSplit f) = d.map (derivedEval x f) :=
  HoAction.same (d.hoPostSplit.trans (derivedEval x)) ((derivedEval x).trans d.hoAction) (by
    intros; rw [HoAction.trans_apply, HoAction.trans_apply, hoPostSplit_ho, derivedEval_ho, derivedEval_ho,
      hoAction_apply, map_ho]; rfl) f

theorem drag_hoPostSplit {u : K ⥤ J} (p : PreservesCuts u) (f : DerivedHom X Y) :
    p.derivedPull (d.hoPostSplit f) = d.hoPostSplit (p.derivedPull f) :=
  HoAction.same (d.hoPostSplit.trans p.derivedPull) (p.derivedPull.trans d.hoPostSplit) (by
    intros; simp [hoPostSplit_ho, PreservesCuts.derivedPull_ho]; rfl) f

end Homotopical

variable [HasInitialNullary J] [HasInitialNullary K]

theorem Pointing.lift_derivedPull
    {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]
    {X Y : SplitDiagram J C} (r : Pointing X) (s : Pointing Y)
    {u : K ⥤ J} (p : PreservesCuts u) (f : DerivedHom X Y) :
    (r.pull p).lift (s.pull p) (p.derivedPull f) = p.derivedPull (r.lift s f) :=
  lift_pull ..

namespace Pointing
variable {X Y Z : SplitDiagram J DG.DGCat}
variable (r : Pointing X) (s : Pointing Y) (t : Pointing Z)

lemma endAlg_preservesDK : Homotopical BigradedDG.Morita.DGAlgebra.endAlg :=
  fun _ _ _ w => BigradedDG.Morita.DGAlgebra.endAlg_we w.1

def derivedEnd (f : DerivedHom X Y) : DerivedHom r.endAlgebra s.endAlgebra :=
  endAlg_preservesDK.hoPostSplit (r.lift s f)

lemma derivedEnd_id : r.derivedEnd r (𝟙 _) = 𝟙 _ := by
  rw [derivedEnd, lift_id, HoAction.id]; rfl

lemma derivedEnd_ho (f : X ⟶ Y) :
    r.derivedEnd s (ho f) = ho (r.endAlgebraMap s f) := by
  rw [derivedEnd, lift_ho, Homotopical.hoPostSplit_ho]; rfl

lemma derivedEnd_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    r.derivedEnd t (f ≫ g) = r.derivedEnd s f ≫ s.derivedEnd t g := by
  rw [derivedEnd, r.lift_comp s, HoAction.comp]; rfl

instance (f : DerivedHom X Y) [IsIso f] : IsIso (r.derivedEnd s f) :=
  endAlg_preservesDK.hoPostSplit.isIso (r.lift s f)

lemma derivedEval_derivedEnd (x : J) (f : DerivedHom X Y) :
    derivedEval x (r.derivedEnd s f) = endAlg_preservesDK.map (derivedEval x (r.lift s f)) :=
  Homotopical.view_hoPostSplit ..

lemma derivedEval_derivedEnd_pull {u : K ⥤ J} (p : PreservesCuts u) (x : K) (f : DerivedHom X Y) :
    derivedEval x ((r.pull p).derivedEnd (s.pull p) (p.derivedPull f)) =
      derivedEval (u.obj x) (r.derivedEnd s f) := by
  rw [derivedEval_derivedEnd, derivedEval_derivedEnd, lift_derivedPull]
  exact congrArg endAlg_preservesDK.map (p.derivedEval_derivedPull x _)

end Pointing

end

end OAI.CategoryTheory.DG

namespace OAI

noncomputable section

open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.Geometry.ExoticSphere.SlotAction

attribute [local instance] asGrammar

variable {C : Type} [LinearGrammar C]

theorem Geometry.ExoticSphere.SlotAction.LinearGrammar.hasInitialNullary :
    HasInitialNullary (TermContext C) :=
  HasInitialNullary.of_unique_hom empty_zero vacuumMap (fun _ => eq_vacuumMap)

attribute [local instance] LinearGrammar.hasInitialNullary

def CategoryTheory.DG.SplitDiagram.contextPoints (F : SplitDiagram (TermContext C) DGCat) :
    Pointing F where
  point x := DGCat.point (F.distinguishedObj x)
  natural h := DGCat.unit_ext (F.map_distinguishedObj h)
  unit _ := DGCat.unit_ext rfl
  split c := DGCat.unit_ext (F.split_distinguishedObj c)

theorem CategoryTheory.DG.Pointing.distinguishedObj_eq {F : SplitDiagram (TermContext C) DGCat}
    (r : Pointing F) (x : TermContext C) :
    F.distinguishedObj x = (r.point x).obj () := by
  rw [Subsingleton.elim r F.contextPoints]
  rfl

end

end OAI

/-! `SplitDiagram` maps induced by monoidal natural transformations. -/

namespace OAI.CategoryTheory.DG.SplitDiagram

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory Functor OplaxMonoidal

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁] [SymmetricCategory C₁]
  {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂] [SymmetricCategory C₂]
  {F G : C ⥤ D}
  {F₁ : C ⥤ C₁} {G₁ : C ⥤ C₂}
  {F₂ : C₁ ⥤ D} {G₂ : C₂ ⥤ D}
  [F.Braided] [G.Braided] [F₁.Braided] [G₁.Braided] [F₂.Braided] [G₂.Braided]

open LaxMonoidal

private lemma toUnit (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
    {x : C} (a : x ⟶ 𝟙_ C) :
    τ.app x ≫ G.map a ≫ η G = F.map a ≫ η F := by
  rw [← τ.naturality_assoc]
  congr 1
  rw [← cancel_epi (ε F), ← assoc, NatTrans.IsMonoidal.unit, Monoidal.ε_η, Monoidal.ε_η]

private lemma toSplit (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
    {x y z : C} (a : x ⟶ y ⊗ z) :
    τ.app x ≫ G.map a ≫ δ G y z =
      (F.map a ≫ δ F y z) ≫ (τ.app y ⊗ₘ τ.app z) := by
  rw [← τ.naturality_assoc, assoc]
  congr 1
  rw [← cancel_epi (μ F y z), Monoidal.μ_δ_assoc,
      NatTrans.IsMonoidal.tensor_assoc, Monoidal.μ_δ, comp_id]

def postNat (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (X : SplitDiagram J C) :
    postObj F X ⟶ postObj G X where
  app x := τ.app (X.obj x)
  natural h := τ.naturality (X.map h)
  unit e := toUnit τ (X.unit e).hom
  split c := toSplit τ (X.split c)

private lemma unit₂ (X : SplitDiagram J C) {b : J} (e : IsEmpty (Slot b)) :
    ((postObj F₂ (postObj F₁ X)).unit e).hom =
      (F₁ ⋙ F₂).map (X.unit e).hom ≫ η (F₁ ⋙ F₂) :=
  F₂.map_comp_assoc ..

private lemma split₂ (X : SplitDiagram J C) {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (postObj F₂ (postObj F₁ X)).split c =
      (F₁ ⋙ F₂).map (X.split c) ≫ δ (F₁ ⋙ F₂) (X.obj a) (X.obj b) :=
  F₂.map_comp_assoc ..

def postNatComp (τ : F ⟶ G₁ ⋙ G₂) [NatTrans.IsMonoidal τ] (X : SplitDiagram J C) :
    postObj F X ⟶ postObj G₂ (postObj G₁ X) where
  app x := τ.app (X.obj x)
  natural h := τ.naturality (X.map h)
  unit e := by rw [unit₂]; exact toUnit τ (X.unit e).hom
  split c := by rw [split₂]; exact toSplit τ (X.split c)

def postCompMap (τ : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂) [NatTrans.IsMonoidal τ] (X : SplitDiagram J C) :
    postObj F₂ (postObj F₁ X) ⟶ postObj G₂ (postObj G₁ X) where
  app x := τ.app (X.obj x)
  natural h := τ.naturality (X.map h)
  unit e := by rw [unit₂,unit₂]; exact toUnit τ (X.unit e).hom
  split c := by rw [split₂,split₂]; exact toSplit τ (X.split c)

variable [Relative C] [Relative D] [Relative C₁] [Relative C₂]
  {X Y : SplitDiagram J C}

@[reassoc]
lemma postNat_derivedPost (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
    (d : Homotopical F) (e : Homotopical G) (f : DerivedHom X Y) :
    d.hoPostSplit f ≫ ho (postNat τ Y) = ho (postNat τ X) ≫ e.hoPostSplit f :=
  d.hoPostSplit.natural e.hoPostSplit (fun Z => ho (postNat τ Z)) (by
    intro _ _ g
    rw [Homotopical.hoPostSplit_ho, Homotopical.hoPostSplit_ho, ← ho_comp, ← ho_comp]
    exact congrArg ho (Hom.ext (funext fun x => τ.naturality (g.app x)))) f

@[reassoc]
lemma postNatComp_derivedPost (τ : F ⟶ G₁ ⋙ G₂) [NatTrans.IsMonoidal τ]
    (d : Homotopical F) (e : Homotopical G₁) (e' : Homotopical G₂) (f : DerivedHom X Y) :
    d.hoPostSplit f ≫ ho (postNatComp τ Y) = ho (postNatComp τ X) ≫ e'.hoPostSplit
      (e.hoPostSplit f) :=
  d.hoPostSplit.natural (e.hoPostSplit.trans e'.hoPostSplit) (fun Z => ho (postNatComp τ Z)) (by
    intro _ _ g
    simp only [HoAction.trans_apply, Homotopical.hoPostSplit_ho, ← ho_comp]
    exact congrArg ho (Hom.ext (funext fun x => τ.naturality (g.app x)))) f

end

end OAI.CategoryTheory.DG.SplitDiagram
