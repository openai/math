import OAI.CategoryTheory.DG.ContextSums
import OAI.CategoryTheory.Monoidal.RightTensorEpi
import OAI.CategoryTheory.UnmarkedTensorProduct
import OAI.Geometry.ExoticSphere.SlotActions.VertexActions

/-!
A covering realization of a typed context transports operations to the band and vertex categories.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory BraidedCategory
attribute [local instance] Geometry.ExoticSphere.SlotAction.asGrammar

variable {C : Type} [Geometry.ExoticSphere.SlotAction.LinearGrammar C]
variable {W : Type*} [Category* W] [MonoidalCategory W] [SymmetricCategory W]
variable {F G : SplitDiagram (TermContext C) W}
  {x y z w : Geometry.ExoticSphere.SlotAction.ContextPresentation C} {X Y Z T : W}

structure Geometry.ExoticSphere.SlotAction.CoveredObject (F : SplitDiagram (TermContext C) W)
    (x : Geometry.ExoticSphere.SlotAction.ContextPresentation C) (X : W) where
  p : F.obj x.ctx ⟶ X
  thorough : CategoryTheory.Monoidal.RightTensorEpi p
  cleaves : ∀ a b, CategoryTheory.Monoidal.RightTensorEpi (F.splitSum a b)

def Geometry.ExoticSphere.SlotAction.CoveredObject.pair
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X)
    (B : Geometry.ExoticSphere.SlotAction.CoveredObject F y Y) :
    Geometry.ExoticSphere.SlotAction.CoveredObject F (x.sum y) (X ⊗ Y) where
  p := F.splitSum x y ≫ (A.p ⊗ₘ B.p)
  thorough := (A.cleaves _ _).comp (A.thorough.tensor B.thorough)
  cleaves := A.cleaves

def Geometry.ExoticSphere.SlotAction.CoveredObject.point
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X) :
    𝟙_ W ⟶ X :=
  F.unitValue x ≫ A.p

structure Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X)
    (B : Geometry.ExoticSphere.SlotAction.CoveredObject F y Y) (f : x.toInputs ⟶ y.toInputs)
    (g : X ⟶ Y) : Prop where
  total : Geometry.ExoticSphere.SlotAction.Inputs.Total f
  square : A.p ≫ g = F.totalMap x y total ≫ B.p

variable {A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X}
  {B : Geometry.ExoticSphere.SlotAction.CoveredObject F y Y}
  {D : Geometry.ExoticSphere.SlotAction.CoveredObject F z Z}
variable {f : x.toInputs ⟶ y.toInputs} {g : X ⟶ Y}

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap.eq (d : A.InducesMap B f g) {f' g'}
    (d' : A.InducesMap B f' g') (e : f = f') :
    g = g' := by
  subst f'
  exact A.thorough.cancel (d.square.trans d'.square.symm)

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_id
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X) :
    A.InducesMap A (𝟙 _) (𝟙 _) :=
  ⟨.id _, by rw [F.totalMap_id, comp_id, id_comp]⟩

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap.comp (d : A.InducesMap B f g)
    {f' g'} (d' : B.InducesMap D f' g') :
    A.InducesMap D (f ≫ f') (g ≫ g') :=
  ⟨d.total.comp d'.total, by rw [← assoc, d.square, assoc, d'.square, F.totalMap_comp_assoc]⟩

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap.pair
    {E : Geometry.ExoticSphere.SlotAction.CoveredObject F w T} (d : A.InducesMap B f g) {f' g'}
    (d' : D.InducesMap E f' g') :
    (A.pair D).InducesMap (B.pair E) (Geometry.ExoticSphere.SlotAction.Inputs.sumMap f f')
      (g ⊗ₘ g') := by
  refine ⟨d.total.sumMap d'.total, ?_⟩
  dsimp only [Geometry.ExoticSphere.SlotAction.CoveredObject.pair]
  rw [assoc, F.dual_splitSum_assoc _ _ _ _ d.total d'.total, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, d.square, d'.square]

variable (A B D)

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_swap :
    (A.pair B).InducesMap (B.pair A) (Geometry.ExoticSphere.SlotAction.Inputs.swap _ _)
      (β_ _ _).hom := by
  refine ⟨Geometry.ExoticSphere.SlotAction.Inputs.total_swap _ _, ?_⟩
  dsimp only [pair]
  rw [assoc, F.swap_splitSum_assoc, braiding_naturality]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_assoc :
    ((A.pair B).pair D).InducesMap (A.pair (B.pair D))
      (Geometry.ExoticSphere.SlotAction.Inputs.assoc _ _ _) (α_ _ _ _).hom := by
  refine ⟨Geometry.ExoticSphere.SlotAction.Inputs.total_assoc _ _ _, ?_⟩
  dsimp only [pair]
  have l : ((F.splitSum x y ≫ (A.p ⊗ₘ B.p)) ⊗ₘ D.p) =
      F.splitSum x y ▷ _ ≫ ((A.p ⊗ₘ B.p) ⊗ₘ D.p) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, id_comp]
  have r : (A.p ⊗ₘ (F.splitSum y z ≫ (B.p ⊗ₘ D.p))) =
      _ ◁ F.splitSum y z ≫ (A.p ⊗ₘ (B.p ⊗ₘ D.p)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, id_comp]
  rw [l, r, assoc, assoc, associator_naturality, F.assoc_splitSum_assoc]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_unassoc :
    (A.pair (B.pair D)).InducesMap ((A.pair B).pair D)
      (Geometry.ExoticSphere.SlotAction.Inputs.unassoc _ _ _) (α_ _ _ _).inv := by
  refine ⟨Geometry.ExoticSphere.SlotAction.Inputs.total_unassoc _ _ _, ?_⟩
  rw [← cancel_mono (α_ X Y Z).hom, assoc, Iso.inv_hom_id, comp_id,
    assoc, (A.inducesMap_assoc B D).square, F.totalMap_comp_assoc]
  simp only [Geometry.ExoticSphere.SlotAction.Inputs.unassoc_assoc, F.totalMap_id, id_comp]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_left :
    A.InducesMap (A.pair B) (Geometry.ExoticSphere.SlotAction.Inputs.left ..) ((ρ_ _).inv ≫
        (𝟙 X ⊗ₘ B.point)) := by
  refine ⟨Geometry.ExoticSphere.SlotAction.Inputs.total_left _ _, ?_⟩
  dsimp only [pair]
  rw [F.left_splitSum_assoc, rightUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom, point,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, id_comp, comp_id]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.inducesMap_right :
    B.InducesMap (A.pair B) (Geometry.ExoticSphere.SlotAction.Inputs.right ..)
      ((λ_ _).inv ≫ (A.point ⊗ₘ 𝟙 Y)) := by
  refine ⟨Geometry.ExoticSphere.SlotAction.Inputs.total_right _ _, ?_⟩
  dsimp only [pair]
  rw [F.right_splitSum_assoc, leftUnitor_inv_naturality_assoc,
    ← id_tensorHom, ← tensorHom_id, point,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, id_comp, comp_id]

variable {X' Y' : W} {A B D}

lemma CategoryTheory.DG.SplitDiagram.Hom.natural_unitValue (α : F ⟶ G)
    (x : Geometry.ExoticSphere.SlotAction.ContextPresentation C) :
    F.unitValue x ≫ α.app x.ctx = G.unitValue x := by
  rw [SplitDiagram.unitValue, SplitDiagram.unitValue, assoc, α.natural_totalMap]
  rw [← cancel_epi (F.unit SplitDiagram.blank_nil).hom, Iso.hom_inv_id_assoc,
      ← α.unit, assoc, Iso.hom_inv_id_assoc]

/-- The map is compatible with both covers. -/
def Geometry.ExoticSphere.SlotAction.CoveredObject.Along
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X)
    (A' : Geometry.ExoticSphere.SlotAction.CoveredObject G x X') (α : F ⟶ G) (i : X ⟶ X') :
    Prop :=
  A.p ≫ i = α.app x.ctx ≫ A'.p

variable {A' : Geometry.ExoticSphere.SlotAction.CoveredObject G x X'}
  {B' : Geometry.ExoticSphere.SlotAction.CoveredObject G y Y'} {α : F ⟶ G}
variable {i : X ⟶ X'} {j : Y ⟶ Y'}

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.Along.point (h : A.Along A' α i) :
    A.point ≫ i = A'.point := by
  rw [Geometry.ExoticSphere.SlotAction.CoveredObject.point,
      Geometry.ExoticSphere.SlotAction.CoveredObject.point, assoc, h, ← assoc, α.natural_unitValue]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.Along.pair (h : A.Along A' α i)
    (k : B.Along B' α j) :
    (A.pair B).Along (A'.pair B') α (i ⊗ₘ j) := by
  dsimp only [Along, Geometry.ExoticSphere.SlotAction.CoveredObject.pair]
  rw [assoc, α.splitSum_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, k]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap.cross (d : A.InducesMap B f g) {g'}
    (d' : A'.InducesMap B' f g')
    (hi : A.Along A' α i) (hj : B.Along B' α j) :
    g ≫ j = i ≫ g' := by
  apply A.thorough.cancel
  rw [← assoc, d.square, assoc, hj, α.natural_totalMap_assoc, ← assoc A.p i, hi, assoc, d'.square]

def Geometry.ExoticSphere.SlotAction.CoveredObject.postcompose
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X) (i : X ⟶ X')
    (hi : CategoryTheory.Monoidal.RightTensorEpi i) :
    Geometry.ExoticSphere.SlotAction.CoveredObject F x X' where
  p := A.p ≫ i
  thorough := A.thorough.comp hi
  cleaves := A.cleaves

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.along_postcompose
    (A : Geometry.ExoticSphere.SlotAction.CoveredObject F x X) (i : X ⟶ X')
    (hi : CategoryTheory.Monoidal.RightTensorEpi i) :
    A.Along (A.postcompose i hi) (𝟙 F) i := (id_comp _).symm

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.InducesMap.postcompose (d : A.InducesMap B f g)
    {A' : Geometry.ExoticSphere.SlotAction.CoveredObject F x X'}
    {B' : Geometry.ExoticSphere.SlotAction.CoveredObject F y Y'}
    (hi : A.Along A' (𝟙 F) i)
    (hj : B.Along B' (𝟙 F) j)
    {g' : X' ⟶ Y'} (e : g ≫ j = i ≫ g') : A'.InducesMap B' f g' := by
  refine ⟨d.total, ?_⟩
  rw [← hi.trans (id_comp _), ← hj.trans (id_comp _), assoc, ← e, ← assoc, d.square, assoc]

lemma Geometry.ExoticSphere.SlotAction.CoveredObject.Along.raise {X'' Y'' : W}
    {A'' : Geometry.ExoticSphere.SlotAction.CoveredObject F x X''}
    {B'' : Geometry.ExoticSphere.SlotAction.CoveredObject G x Y''}
    (h : A.Along A' α i)
    {k : X ⟶ X''} {l : X' ⟶ Y''}
    (hk : A.Along A'' (𝟙 F) k) (hl : A'.Along B'' (𝟙 G) l)
    {m : X'' ⟶ Y''} (e : i ≫ l = k ≫ m) :
    A''.Along B'' α m := by
  rw [Along, ← hk.trans (id_comp _), ← hl.trans (id_comp _),
      assoc, ← e, ← assoc, h, assoc]

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction.CoveredObject
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
attribute [local instance] asGrammar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

variable {C : Type} [LinearGrammar C]
variable {F : SplitDiagram (TermContext C) UnmarkedDG}
variable {x y z w : ContextPresentation C}
variable {S T U V : CategoryTheory.BigradedDG.Morita.BundledCategory}

variable (A : CoveredObject F x S.unmarked) (B : CoveredObject F y T.unmarked)
variable (D : CoveredObject F z U.unmarked) (E : CoveredObject F w V.unmarked)

abbrev tensorCompatible : CoveredObject F (x.sum y) (S.tensorProduct T).unmarked := A.pair B

open scoped OAI.CategoryTheory.BigradedDG.Morita

def Realizes (f : x.toInputs ⟶ y.toInputs) (G : S ⥤ₕ T) : Prop :=
  A.InducesMap B f G.unmarked

def Pointed (s : S) : Prop := A.point = S.objectClass s

lemma realizes_same : A.Realizes A (𝟙 _) S.identity := by
  rw [Realizes, identity_unmarked]
  exact A.inducesMap_id

lemma realizes_braid :
    (A.tensorCompatible B).Realizes (B.tensorCompatible A) (Inputs.swap ..) (braidOp ..) := by
  rw [Realizes, braidOp_unmarked]
  exact A.inducesMap_swap B

lemma realizes_bend :
    ((A.tensorCompatible B).tensorCompatible D).Realizes (A.tensorCompatible (B.tensorCompatible D))
      (Inputs.assoc ..) (associator ..) := by
  rw [Realizes, associator_unmarked]
  exact A.inducesMap_assoc B D

lemma realizes_unbend :
    (A.tensorCompatible (B.tensorCompatible D)).Realizes ((A.tensorCompatible B).tensorCompatible D)
      (Inputs.unassoc ..) (assocInv ..) := by
  rw [Realizes, assocInv_unmarked]
  exact A.inducesMap_unassoc B D

variable {A B D E}
variable {f : x.toInputs ⟶ y.toInputs} {G : S ⥤ₕ T}

lemma Realizes.inducesMap (d : A.Realizes B f G) : A.InducesMap B f G.unmarked := d

lemma Realizes.seq (d : A.Realizes B f G) {f' G'} (d' : B.Realizes D f' G') :
    A.Realizes D (f ≫ f') (G'.after G) := by
  rw [Realizes, QuasiFunctor.after_unmarked]
  exact d.inducesMap.comp d'.inducesMap

lemma Realizes.tensorCompatible (d : A.Realizes B f G) {f' G'} (d' : D.Realizes E f' G') :
    (A.tensorCompatible D).Realizes (B.tensorCompatible E) (Inputs.sumMap f f') (G.tensor G') := by
  rw [Realizes, QuasiFunctor.tensor_unmarked]
  exact d.inducesMap.pair d'.inducesMap

lemma Realizes.left {f G} (d : (A.tensorCompatible B).Realizes D f G) {b} (h : B.Pointed b) :
    A.Realizes D (Inputs.left _ _ ≫ f) (G.left b) := by
  rw [Realizes, QuasiFunctor.left_unmarked, ← h]
  exact (A.inducesMap_left B).comp d.inducesMap

lemma Realizes.right {f G} (d : (A.tensorCompatible B).Realizes D f G) {a} (h : A.Pointed a) :
    B.Realizes D (Inputs.right _ _ ≫ f) (G.right a) := by
  rw [Realizes, QuasiFunctor.right_unmarked, ← h]
  exact (A.inducesMap_right B).comp d.inducesMap

def Realizes.comparable (d : A.Realizes B f G) {f' G'} (d' : A.Realizes B f' G') (e : f = f') :
    CohomologyNatIso G G' :=
  .ofUnmarked G G' (d.inducesMap.eq d'.inducesMap e)

lemma Realizes.postcompose (d : A.Realizes B f G)
    {A' : CoveredObject F x U.unmarked} {B' : CoveredObject F y V.unmarked}
    {i : S ⥤ₕ U} {j : T ⥤ₕ V} {H : U ⥤ₕ V}
    (hi : A.Along A' (𝟙 F) i.unmarked) (hj : B.Along B' (𝟙 F) j.unmarked)
    (e : (j.after G).unmarked = (H.after i).unmarked) :
    A'.Realizes B' f H :=
  d.inducesMap.postcompose hi hj e

variable {F' : SplitDiagram (TermContext C) UnmarkedDG} {α : F ⟶ F'}
variable {A' : CoveredObject F' x U.unmarked} {B' : CoveredObject F' y V.unmarked}
variable {i : S ⥤ₕ U} {j : T ⥤ₕ V}

lemma Along.tensorCompatible
    (hi : A.Along A' α i.unmarked) (hj : B.Along B' α j.unmarked) :
    (A.tensorCompatible B).Along (A'.tensorCompatible B') α (i.tensor j).unmarked := by
  rw [QuasiFunctor.tensor_unmarked]; exact hi.pair hj

lemma Along.like_iff (hi : A.Along A' α i.unmarked) {a} (ha : A.Pointed a) (a' : U) :
    U.Isomorphic (i.obj a) a' ↔ A'.Pointed a' := by
  rw [Pointed, ← objectClass_iff, ← i.objectClass, ← ha, hi.point]

lemma Realizes.cross (d : A.Realizes B f G) {H} (d' : A'.Realizes B' f H)
    (hi : A.Along A' α i.unmarked) (hj : B.Along B' α j.unmarked) :
    (j.after G).unmarked = (H.after i).unmarked :=
  d.inducesMap.cross d'.inducesMap hi hj

end SlotAction.CoveredObject

end

end OAI.Geometry.ExoticSphere

/-! ## Enhanced actions, on any covered level -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 20000

namespace SlotAction

open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.CategoryTheory.DG _root_.CategoryTheory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory SlotActions VertexActions
open OAI.Algebra.BigradedComplex _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing Decomposition Charge.Collar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.toQuasiFunctor
  CategoryTheory.BigradedDG.Morita.IndexedCategory.identity
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.markedMap

abbrev UnderlyingDiagram := SplitDiagram (TermContext SignedColor) UnmarkedDG

structure CoveredGenerators (F : UnderlyingDiagram) (g : SlotCategories) where
  S : CoveredObject F (.atom .band) g.slots.unmarked
  V (i : Incidence.Seam) : CoveredObject F (.atom (vertex i)) (g.vertices i).unmarked

variable {F : UnderlyingDiagram} {g : SlotCategories}

structure CoveredGenerators.Compatible (s : CoveredGenerators F g) (e : SlotOperations g) :
    Prop where
  vac : s.S.Pointed g.slotUnit
  vacV (i) : (s.V i).Pointed (g.vertexVacuum i)
  stack : (s.S.tensorCompatible s.S).Realizes s.S VertexActions.stack e.tensor
  placement {i} (d : IncidentSlots i) :
    ((s.V i).tensorCompatible s.S).Realizes (s.V i) (merge _ d) (e.leg d)
  turn (t) : s.S.Realizes s.S (VertexActions.step t) (e.turn t)

namespace CoveredObject.Realizes

variable {S V : CategoryTheory.BigradedDG.Morita.BundledCategory}
variable {c : SignedColor} {X : CoveredObject F (.atom c) V.unmarked}
variable {Y : CoveredObject F (.atom .band) S.unmarked}

variable {d : c.slots} {m : Bifunctor V S V} {p : Bifunctor S S S}

def unitR (a : (X.tensorCompatible Y).Realizes X (merge c d) m)
    {v} (h : Y.Pointed v) : CohomologyNatIso (m.left v) V.identity :=
  (a.left h).comparable X.realizes_same (left_merge c d)

def unitL (a : (Y.tensorCompatible Y).Realizes Y stack p)
    {v} (h : Y.Pointed v) : CohomologyNatIso (p.right v) S.identity :=
  (a.right h).comparable Y.realizes_same right_stack

def assocComparable (a : (X.tensorCompatible Y).Realizes X (merge c d) m)
    (b : (Y.tensorCompatible Y).Realizes Y stack p) :
    CohomologyNatIso (m.after (m.tensor S.identity))
      (m.after ((V.identity.tensor p).after (associator V S S))) :=
  ((a.tensorCompatible Y.realizes_same).seq a).comparable
    (((X.realizes_bend Y Y).seq (X.realizes_same.tensorCompatible b)).seq a) (assoc_merge c d)

def assoc (a : (X.tensorCompatible Y).Realizes X (merge c d) m)
    (b : (Y.tensorCompatible Y).Realizes Y stack p) :
    CategoryTheory.GradedTensor.Associator m p where
  app x y z := (a.assocComparable b).app ((x, y), z)
  naturality r s t := by
    have h := (a.assocComparable b).naturality (tensorHom (tensorHom r s) t)
    erw [QuasiFunctor.after_h, QuasiFunctor.tensor_tensorHom, identity_h, QuasiFunctor.after_h,
        QuasiFunctor.after_h, associator_tensorHom, QuasiFunctor.tensor_tensorHom, identity_h] at h
    exact h

private abbrev exchangeOp (V S : CategoryTheory.BigradedDG.Morita.BundledCategory) :
    ((V.tensorProduct S).tensorProduct S) ⥤ₕ ((V.tensorProduct S).tensorProduct S) :=
  ((assocInv V S S).after (V.identity.tensor (braidOp S S))).after (associator V S S)

private lemma exchange_realizes :
    ((X.tensorCompatible Y).tensorCompatible Y).Realizes ((X.tensorCompatible Y).tensorCompatible Y)
      (exchange c) (exchangeOp V S) :=
  (X.realizes_bend Y Y).seq ((X.realizes_same.tensorCompatible (Y.realizes_braid Y)).seq
      (X.realizes_unbend Y Y))

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG in
private lemma exchange_twin {x x' : V} {y y' z z' : S}
    (r : V.cohomology x x') (s : S.cohomology y y') (t : S.cohomology z z')
      (g : Morita.Homogeneous 0 s ∨ Morita.Homogeneous 0 t) :
    (exchangeOp V S).mapCohomology (tensorHom (tensorHom r s) t) = tensorHom (tensorHom r t) s := by
  unfold exchangeOp
  erw [QuasiFunctor.after_h, associator_tensorHom, QuasiFunctor.after_h,
      QuasiFunctor.tensor_tensorHom, braidOp_tensorHom g, identity_h, assocInv_tensorHom]

variable {W : CategoryTheory.GradedTensor S}

private def commComparable {d' : c.slots} {n : Bifunctor V S V}
    (a : (X.tensorCompatible Y).Realizes X (merge c d) m)
    (b : (X.tensorCompatible Y).Realizes X (merge c d') n)
    (ne : d ≠ d') :
    CohomologyNatIso (n.after (m.tensor S.identity)) (m.after ((n.tensor S.identity).after
          (exchangeOp V S))) :=
  ((a.tensorCompatible Y.realizes_same).seq b).comparable
    ((exchange_realizes.seq (b.tensorCompatible Y.realizes_same)).seq a) (cross_merge c _ _ ne)

def comm {d' : c.slots} (M N : W.RightAction V)
    (a : (X.tensorCompatible Y).Realizes X (merge c d) M.act)
    (b : (X.tensorCompatible Y).Realizes X (merge c d') N.act)
    (ne : d ≠ d') : M.CommutesWith N where
  app x y z := (a.commComparable b ne).app ((x, y), z)
  naturality r s t g := by
    have h := (a.commComparable b ne).naturality (tensorHom (tensorHom r s) t)
    erw [QuasiFunctor.after_h, QuasiFunctor.tensor_tensorHom, identity_h,
         QuasiFunctor.after_h, QuasiFunctor.after_h, exchange_twin r s t g, QuasiFunctor.tensor_tensorHom, identity_h] at h
    exact h

variable {t : TorusMatrix} {G : S ⥤ₕ S}

def pos (W : CategoryTheory.GradedTensor S) (a : Y.Realizes Y (VertexActions.step t) G)
    (b : (Y.tensorCompatible Y).Realizes Y stack W.tensor)
    (h : t.det = 1) :
    W.PreservesTensor W G :=
  .ofNatIso <| (b.seq a).comparable ((a.tensorCompatible a).seq b) (stack_step_pos _ h)

def negComparable (a : Y.Realizes Y (VertexActions.step t) G)
    (b : (Y.tensorCompatible Y).Realizes Y stack p)
    (h : t.det = -1) :
    CohomologyNatIso (G.after p) (p.after ((G.tensor G).after (braidOp ..))) :=
  (b.seq a).comparable (((Y.realizes_braid Y).seq (a.tensorCompatible a)).seq b)
    (stack_step_neg _ h)

def neg (W : CategoryTheory.GradedTensor S) (a : Y.Realizes Y (VertexActions.step t) G)
    (b : (Y.tensorCompatible Y).Realizes Y stack W.tensor)
    (h : t.det = -1) :
    W.ReversesTensor W G where
  app x y := (a.negComparable b h).app (x, y)
  naturality r s g := by
    have e := (a.negComparable b h).naturality (tensorHom r s)
    erw [QuasiFunctor.after_h, QuasiFunctor.after_h, QuasiFunctor.after_h, braidOp_tensorHom g,
        QuasiFunctor.tensor_tensorHom] at e
    exact e

end CoveredObject.Realizes

namespace CoveredGenerators.Compatible
variable {s : CoveredGenerators F g} {e : SlotOperations g} (h : s.Compatible e)

def loopAction : UnitAssociators e where
  unitR := h.stack.unitR h.vac
  unitL := h.stack.unitL h.vac
  assoc := h.stack.assoc h.stack
  legUnit d := (h.placement d).unitR h.vac
  legAssoc d := (h.placement d).assoc h.stack

def seamActions : CompatibleActions e where
  toUnitAssociators := h.loopAction
  cross d d' := (h.placement d).comm (h.loopAction.action d) (h.loopAction.action d') (h.placement d')
  pos t := (h.turn t).pos h.loopAction.gradedTensor h.stack
  neg t := (h.turn t).neg h.loopAction.gradedTensor h.stack
  oneTurn := (h.turn 1).comparable s.S.realizes_same step_one
  mulTurn t u := ((h.turn u).seq (h.turn t)).comparable (h.turn _) (step_mul t u)

end CoveredGenerators.Compatible
end SlotAction

end

end OAI.Geometry.ExoticSphere

/-! Jumps on action covers. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 20000

namespace SlotAction
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory SlotActions Decomposition Charge.Collar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

variable {F G : UnderlyingDiagram} {g g' : SlotCategories}

namespace CoveredGenerators

structure Intertwines (e : SlotOperations g) (e' : SlotOperations g') (j : ActionMap g g') :
    Prop where
  vac : g'.slots.Isomorphic (j.slots.obj g.slotUnit) g'.slotUnit
  vacV (i) : (g'.vertices i).Isomorphic ((j.vertices i).obj (g.vertexVacuum i)) (g'.vertexVacuum i)
  stack :
    (j.slots.after e.tensor).unmarked =
      (e'.tensor.after (j.slots.tensor j.slots)).unmarked
  placement {i} (d : IncidentSlots i) :
    ((j.vertices i).after (e.leg d)).unmarked =
      ((e'.leg d).after ((j.vertices i).tensor j.slots)).unmarked
  turn (t) :
    (j.slots.after (e.turn t)).unmarked =
      ((e'.turn t).after j.slots).unmarked

structure Along (s : CoveredGenerators F g) (s' : CoveredGenerators G g') (α : F ⟶ G)
    (j : ActionMap g g') :
    Prop where
  S : s.S.Along s'.S α j.slots.unmarked
  V (i) : (s.V i).Along (s'.V i) α (j.vertices i).unmarked

variable {s : CoveredGenerators F g} {s' : CoveredGenerators G g'} {α : F ⟶ G}

variable {e : SlotOperations g} {e' : SlotOperations g'} {j : ActionMap g g'}

lemma Along.intertwines (a : s.Along s' α j) (h : s.Compatible e) (h' : s'.Compatible e') :
    Intertwines e e' j where
  vac := (a.S.like_iff h.vac _).mpr h'.vac
  vacV i := ((a.V i).like_iff (h.vacV i) _).mpr (h'.vacV i)
  stack := h.stack.cross h'.stack (a.S.tensorCompatible a.S) a.S
  placement d := (h.placement d).cross (h'.placement d) ((a.V _).tensorCompatible a.S) (a.V _)
  turn t := (h.turn t).cross (h'.turn t) a.S a.S

def Intertwines.intertwines (h : Intertwines e e' j) : PreservesActions e e' j where
  vacV := h.vacV
  stack := .ofUnmarked _ _ h.stack
  leg d := .ofUnmarked _ _ (h.placement d)
  turn t := .ofUnmarked _ _ (h.turn t)

structure ComponentwiseFull (j : ActionMap g g') : Prop where
  S : CategoryTheory.Monoidal.RightTensorEpi j.slots.unmarked
  V (i) : CategoryTheory.Monoidal.RightTensorEpi (j.vertices i).unmarked

def postcompose (s : CoveredGenerators F g) (j : ActionMap g g') (h : ComponentwiseFull j) :
    CoveredGenerators F g' where
  S := s.S.postcompose _ h.S
  V i := (s.V i).postcompose _ (h.V i)

lemma along_postcompose (s : CoveredGenerators F g) (j : ActionMap g g') (h : ComponentwiseFull j) :
    s.Along (s.postcompose j h) (𝟙 F) j where
  S := s.S.along_postcompose _ h.S
  V i := (s.V i).along_postcompose _ (h.V i)

lemma Compatible.postcompose (h : s.Compatible e)
    {s' : CoveredGenerators F g'} (a : s.Along s' (𝟙 F) j) (r : Intertwines e e' j) :
    s'.Compatible e' where
  vac := (a.S.like_iff h.vac _).mp r.vac
  vacV i := ((a.V i).like_iff (h.vacV i) _).mp (r.vacV i)
  stack := h.stack.postcompose (a.S.tensorCompatible a.S) a.S r.stack
  placement d := (h.placement d).postcompose ((a.V _).tensorCompatible a.S) (a.V _) (r.placement d)
  turn t := (h.turn t).postcompose a.S a.S (r.turn t)

variable {u v : SlotCategories}

structure CommutingSquare (j : ActionMap g g') (k : ActionMap g u) (l : ActionMap g' v)
    (m : ActionMap u v) :
    Prop where
  S : (l.slots.after j.slots).unmarked = (m.slots.after k.slots).unmarked
  V (i) : ((l.vertices i).after (j.vertices i)).unmarked = ((m.vertices i).after (k.vertices i)).unmarked

lemma Along.raise (a : s.Along s' α j)
    {t : CoveredGenerators F u} {t' : CoveredGenerators G v}
    {k : ActionMap g u} {l : ActionMap g' v} {m : ActionMap u v}
    (b : s.Along t (𝟙 F) k)
    (c : s'.Along t' (𝟙 G) l)
    (p : CommutingSquare j k l m) :
    t.Along t' α m where
  S := a.S.raise b.S c.S p.S
  V i := (a.V i).raise (b.V i) (c.V i) (p.V i)

end CoveredGenerators
end SlotAction

end

end OAI.Geometry.ExoticSphere
