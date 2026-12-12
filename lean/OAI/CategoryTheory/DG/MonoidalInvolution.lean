import OAI.CategoryTheory.DG.InvolutionData.EquivariantObjects
import OAI.CategoryTheory.DG.SplitDiagram.MatchingResolution

/-!
A monoidal involution and a reflection of the indexing category induce an involution on split
diagrams and an equivariant replacement.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open MorphismProperty
universe v v' u u'
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
  {M N : MorphismProperty C}

namespace InvolutionData
variable (r : InvolutionData C)

structure FactorizationData (M N : MorphismProperty C) : Prop where
  cellular : Cellular M
  seqClosed : SequentiallyClosedArrows N
  preserves : r.Preserves M
  factor : HasFunctorialFactorization M N

namespace FactorizationData
variable {r} (h : FactorizationData r M N)

local instance : HasColimitsOfSize.{0,0} (Arrow r.EquivariantObj) where
  has_colimits_of_shape _ _ := inferInstance

include h in
lemma equivariant :
    HasFunctorialFactorization (M.inverseImage r.forget) (N.inverseImage r.forget) := by
  have := h.factor
  let d := fun _ : Unit => functorialFactorizationData M N
  exact ⟨⟨(r.freeFamily.fixedTarget d).iterate.factor _ _
    (r.freeFamily.left_iterate d (r.cellular h.cellular) (r.preservesFree h.cellular h.preserves))
    (fun f => r.freeFamily.seqColimitClosed_preimage d () N h.seqClosed le_rfl f)⟩⟩

include h in
lemma split {X Y : C} {f : X ⟶ Y} {a : r.Equivariant X} {b : r.Equivariant Y}
    (e : a.Intertwines b f) :
    ∃ (Z : C) (z : r.Equivariant Z) (i : X ⟶ Z) (p : Z ⟶ Y),
      M i ∧ N p ∧ a.Intertwines z i ∧ z.Intertwines b p ∧ i ≫ p = f := by
  let g : (⟨X, a⟩ : r.EquivariantObj) ⟶ ⟨Y, b⟩ := ⟨f, e⟩
  have := h.equivariant
  let d := factorizationData (M.inverseImage r.forget) (N.inverseImage r.forget) g
  exact ⟨_, d.Z.fixed, d.i.hom, d.p.hom, d.hi, d.hp, d.i.equivariant, d.p.equivariant,
    congrArg EquivariantObj.Hom.hom d.fac⟩

end FactorizationData
end InvolutionData

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits

universe v v' v'' u u' u''
variable {C : Type u} [Category.{v} C]
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {K : Type u''} [Category.{v''} K] [HasProjections K]
variable [MonoidalCategory C] [SymmetricCategory C]
open MonoidalCategory Functor.OplaxMonoidal

structure CutInvolution (J : Type u') [Category.{v'} J] [HasProjections J] where
  swap : J ⥤ J
  preservesCuts : PreservesCuts swap
  sq : swap ⋙ swap = 𝟭 _

lemma CutInvolution.sq_obj (i : CutInvolution J) (x : J) :
    i.swap.obj (i.swap.obj x) = x :=
  congrArg (fun F => Functor.obj F x) i.sq

/-- Symmetric monoidal involution. -/
structure MonoidalInvolution (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C]
    extends InvolutionData C where
  [braided : R.Braided]
  unital : step (𝟙_ C) ≫ R.map (η R) ≫ η R = 𝟙 _
  tensor (X Y : C) : step (X ⊗ Y) ≫
    R.map (δ R X Y) ≫ δ R _ _ =
      step X ⊗ₘ step Y

attribute [instance] MonoidalInvolution.braided

section
variable (t : MonoidalInvolution C)

lemma SplitDiagram.iso_of_pointwise
    {F G : SplitDiagram J C} {f : F ⟶ G}
    (h : ∀ x, IsIso (f.app x)) :
    IsIso f := by
  let := h
  let g : G ⟶ F := {
    app x := inv (f.app x)
    natural := by
      intro x y _ h
      rw [← cancel_epi (f.app x), IsIso.hom_inv_id_assoc,
        ← f.natural_assoc, IsIso.hom_inv_id, comp_id]
    unit := by
      intro x h
      rw [← f.unit h, IsIso.inv_hom_id_assoc]
    split := by
      intro x y z _ _ c
      rw [← cancel_epi (f.app x), IsIso.hom_inv_id_assoc,
        f.split_assoc, tensorHom_comp_tensorHom,
        IsIso.hom_inv_id, IsIso.hom_inv_id, id_tensorHom_id, comp_id]
  }
  refine ⟨g, SplitDiagram.Hom.ext (funext ?_), SplitDiagram.Hom.ext (funext ?_)⟩
  · intro x; exact IsIso.hom_inv_id _
  · intro x; exact IsIso.inv_hom_id _

variable (i : CutInvolution J)

def MonoidalInvolution.flip : SplitDiagram J C ⥤ SplitDiagram J C :=
  i.preservesCuts.pull C ⋙ SplitDiagram.post J t.R

/-- Round once over the target involution. -/
private def MonoidalInvolution.postStep (F : SplitDiagram J C) :
    F ⟶ (SplitDiagram.post J t.R).obj ((SplitDiagram.post J t.R).obj F) where
  app x := t.step (F.obj x)
  natural hf := t.natural (F.map hf)
  unit h := by
    erw [SplitDiagram.post_obj_unit, SplitDiagram.post_obj_unit, t.R.map_comp_assoc,
      ← t.natural_assoc, t.unital, comp_id]
  split c := by
    erw [SplitDiagram.post_obj_split, SplitDiagram.post_obj_split, t.R.map_comp_assoc,
      ← t.natural_assoc, t.tensor]

lemma SplitDiagram.app_eqToHom {F G : SplitDiagram J C} (e : F = G) (x : J) :
    SplitDiagram.Hom.app (eqToHom e) x =
      eqToHom (show F.obj x = G.obj x by cases e;rfl) := by
  cases e;rfl

private lemma MonoidalInvolution.pullObj_eq {A B : J ⥤ K} (p : PreservesCuts A)
    (q : PreservesCuts B)
    (e : A = B) (F : SplitDiagram K C) : p.pullObj F = q.pullObj F := by
  cases e;rfl

private lemma MonoidalInvolution.postStep_comp (F : SplitDiagram J C) :
    (SplitDiagram.post J t.R).obj ((SplitDiagram.post J t.R).obj F) =
      (t.flip i).obj ((t.flip i).obj F) :=
  pullObj_eq (PreservesCuts.id _) (i.preservesCuts.comp i.preservesCuts) i.sq.symm
    ((SplitDiagram.post J t.R).obj ((SplitDiagram.post J t.R).obj F))

def MonoidalInvolution.diagramStep (F : SplitDiagram J C) :
    F ⟶ (t.flip i).obj ((t.flip i).obj F) :=
  t.postStep F ≫ eqToHom (t.postStep_comp i F)

lemma MonoidalInvolution.diagramStep_app (F : SplitDiagram J C) (x : J) :
    (t.diagramStep i F).app x =
      t.step (F.obj x) ≫ eqToHom
        (congrArg (fun y => t.R.obj (t.R.obj (F.obj y))) (i.sq_obj x).symm) := by
  unfold diagramStep
  exact congrArg (t.step (F.obj x) ≫ ·) (SplitDiagram.app_eqToHom (t.postStep_comp i F) x)

instance (F : SplitDiagram J C) : IsIso (t.diagramStep i F) := by
  refine SplitDiagram.iso_of_pointwise fun x => ?_
  erw [MonoidalInvolution.diagramStep_app]
  infer_instance

lemma MonoidalInvolution.diagramStep_natural {F G : SplitDiagram J C} (f : F ⟶ G) :
    f ≫ t.diagramStep i G =
      t.diagramStep i F ≫ (t.flip i).map ((t.flip i).map f) := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  change f.app x ≫ (t.diagramStep i G).app x =
    (t.diagramStep i F).app x ≫ t.R.map (t.R.map (f.app _))
  erw [diagramStep_app, diagramStep_app, t.natural_assoc, assoc]
  exact congrArg (_ ≫ ·)
    (eqToHom_naturality
      (f := fun y => t.R.obj (t.R.obj (F.obj y)))
      (g := fun y => t.R.obj (t.R.obj (G.obj y)))
      (fun y => t.R.map (t.R.map (f.app y))) (i.sq_obj x).symm)

lemma MonoidalInvolution.diagramStep_mapped (F : SplitDiagram J C) :
    (t.flip i).map (t.diagramStep i F) =
      t.diagramStep i ((t.flip i).obj F) := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  change t.R.map ((t.diagramStep i F).app _) = _
  erw [diagramStep_app, diagramStep_app, t.R.map_comp, t.map_step, eqToHom_map]
  rfl

def MonoidalInvolution.diagramInvolution : InvolutionData (SplitDiagram J C) where
  R := t.flip i
  step := t.diagramStep i
  natural := t.diagramStep_natural i
  map_step := t.diagramStep_mapped i

lemma MonoidalInvolution.homotopical_diagramInvolution [Relative C] (h : Homotopical t.R) :
    Homotopical (t.diagramInvolution i).R :=
  fun _ _ _ w _ => h (w _)

lemma MonoidalInvolution.segal_diagramInvolution [Relative C] {F : SplitDiagram J C}
    (w : Homotopical t.R) (s : F.Segal) :
    ((t.diagramInvolution i).R.obj F).Segal :=
  (s.pull i.preservesCuts).post w

variable (k : CutInvolution K) {A : J ⥤ K}
variable (p : PreservesCuts A)
variable (e : A ⋙ k.swap = i.swap ⋙ A)

include e in
private lemma MonoidalInvolution.pull_eq (F : SplitDiagram K C) :
    p.pullObj ((t.flip k).obj F) =
      (t.flip i).obj (p.pullObj F) :=
  pullObj_eq (p.comp k.preservesCuts) (i.preservesCuts.comp p) e
    ((SplitDiagram.post K t.R).obj F)

private def MonoidalInvolution.compare (F : SplitDiagram K C) := eqToHom (t.pull_eq i k p e F)

private lemma MonoidalInvolution.compare_app (F : SplitDiagram K C) (x : J) :
    (t.compare i k p e F).app x =
      eqToHom (congrArg (fun H => t.R.obj (F.obj (Functor.obj H x))) e) :=
  SplitDiagram.app_eqToHom ..

def MonoidalInvolution.pullBetween :
    (t.diagramInvolution k).Intertwiner (t.diagramInvolution i) (p.pull C) where
  app := t.compare i k p e
  natural {F G} f := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change t.R.map (f.app _) ≫ (t.compare i k p e G).app x =
      (t.compare i k p e F).app x ≫ t.R.map (f.app _)
    erw [compare_app, compare_app]
    exact eqToHom_naturality
      (f := fun y => t.R.obj (F.obj y)) (g := fun y => t.R.obj (G.obj y))
      (fun y => t.R.map (f.app y)) (congrArg (fun H => Functor.obj H x) e)
  law F := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change (t.diagramStep k F).app (A.obj x) ≫
        (t.compare i k p e _).app x ≫ t.R.map ((t.compare i k p e _).app _) =
      (t.diagramStep i (p.pullObj F)).app x
    erw [diagramStep_app, compare_app, compare_app, eqToHom_map, diagramStep_app,
      assoc, eqToHom_trans, eqToHom_trans]
    rfl

lemma MonoidalInvolution.pullBetween_app (F : SplitDiagram K C) (x : J) :
    ((t.pullBetween i k p e).app F).app x =
      eqToHom (congrArg (fun H => t.R.obj (F.obj (Functor.obj H x))) e) :=
  compare_app t i k p e F x

end

section
variable {t : MonoidalInvolution C} {i : CutInvolution J} {k : CutInvolution K}
variable {F G : SplitDiagram J C} (u : (t.diagramInvolution i).Equivariant F)

/-- Components of reflection structure. -/
abbrev InvolutionData.Equivariant.component (x : J) :
    F.obj x ⟶ t.R.obj (F.obj (i.swap.obj x)) :=
  u.hom.app x

@[reassoc] lemma InvolutionData.Equivariant.component_map {x y : J} {f : x ⟶ y} (hf : Active f) :
    F.map hf ≫ u.component y =
      u.component x ≫ t.R.map (F.map (i.preservesCuts.active hf)) :=
  u.hom.natural hf

@[reassoc] lemma InvolutionData.Equivariant.component_sq (x : J) :
    u.component x ≫ t.R.map (u.component (i.swap.obj x)) =
      t.step (F.obj x) ≫ eqToHom
        (congrArg (fun y => t.R.obj (t.R.obj (F.obj y))) (i.sq_obj x).symm) := by

  exact (congrArg (fun f => SplitDiagram.Hom.app f x) u.law).trans (t.diagramStep_app ..)

lemma SplitDiagram.app_iso {f : F ⟶ G} [IsIso f] (x : J) :
    IsIso (f.app x) :=
  ⟨(inv f).app x,
    congrArg (fun a => SplitDiagram.Hom.app a x) (IsIso.hom_inv_id f),
    congrArg (fun a => SplitDiagram.Hom.app a x) (IsIso.inv_hom_id f)⟩

instance (x : J) : IsIso (u.component x) :=
  SplitDiagram.app_iso x

lemma InvolutionData.Equivariant.equivariant_component_iff
    (v : (t.diagramInvolution i).Equivariant G) (f : F ⟶ G) :
    u.Intertwines v f ↔
      ∀ x, f.app x ≫ v.component x = u.component x ≫ t.R.map (f.app _) :=
  ⟨fun h x => congrArg (fun a => SplitDiagram.Hom.app a x) h.eq,
    fun h => SplitDiagram.Hom.ext (funext h)⟩

variable {A : J ⥤ K}
variable (p : PreservesCuts A) (e : A ⋙ k.swap = i.swap ⋙ A)

lemma InvolutionData.Equivariant.component_pull {H : SplitDiagram K C}
    (v : (t.diagramInvolution k).Equivariant H) (x : J) :
    ((t.pullBetween i k p e).fixed v).component x =
      v.component (A.obj x) ≫ eqToHom (congrArg
        (fun Q => t.R.obj (H.obj (Functor.obj Q x))) e) :=
  congrArg (v.component (A.obj x) ≫ ·) (t.pullBetween_app i k p e H x)

end

/-- Involution from monoidal structure on the square root. -/
def MonoidalInvolution.ofIso (R : C ⥤ C) [R.Braided] (sq : 𝟭 C ≅ R ⋙ R) [sq.hom.IsMonoidal]
    (ok : ∀ X, R.map (sq.hom.app X) = sq.hom.app (R.obj X)) :
    MonoidalInvolution C where
  R := R
  step X := sq.hom.app X
  iso X := (sq.app X).isIso_hom
  natural f := sq.hom.naturality f
  map_step := ok
  unital := by
    change sq.hom.app _ ≫ η (R ⋙ R) = _
    have g := NatTrans.IsMonoidal.unit (τ := sq.hom)
    change 𝟙 _ ≫ sq.hom.app _ = _ at g
    erw [id_comp] at g
    erw [g, Functor.Monoidal.ε_η]
  tensor X Y := by
    change sq.hom.app _ ≫ δ (R ⋙ R) X Y = _
    have g := NatTrans.IsMonoidal.tensor (τ := sq.hom) X Y
    change 𝟙 _ ≫ sq.hom.app _ = _ at g
    erw [id_comp] at g
    erw [g, assoc, Functor.Monoidal.μ_δ, comp_id]

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open SplitDiagram
universe v u

namespace InvolutionData
variable {C : Type u} [Category.{v} C] (r : InvolutionData C)

def adj : r.R ⊣ r.R where
  unit := r.stepIso.hom
  counit := r.stepIso.inv
  left_triangle_components X := by
    change r.R.map (r.step X) ≫ _ = 𝟙 _
    rw [r.map_step]
    exact Iso.hom_inv_id_app r.stepIso _
  right_triangle_components X := by
    change r.step (r.R.obj X) ≫ _ = 𝟙 _
    rw [← r.map_step, ← r.R.map_comp, ← r.R.map_id]
    exact congrArg _ (Iso.hom_inv_id_app r.stepIso _)

lemma Preserves.llp {r : InvolutionData C} {M : MorphismProperty C}
    (h : r.Preserves M) : r.Preserves M.llp :=
  fun _ _ f hf _ _ p hp => (r.adj.hasLiftingProperty_iff f p).mpr
    (hf _ (h _ hp))

end InvolutionData

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]
  (t : MonoidalInvolution C) (i : CutInvolution J)

def CutInvolution.activeInvolution : InvolutionData (ActiveCat J) :=
  InvolutionData.strict i.preservesCuts.activeCat (by
    suffices ∀ (F : J ⥤ J) (p : PreservesCuts F), F = 𝟭 _ → p.activeCat = 𝟭 _ from
      this _ (i.preservesCuts.comp i.preservesCuts) i.sq
    rintro _ _ rfl; rfl)

lemma MonoidalInvolution.preserves_underlyingCof (h : t.toInvolutionData.Preserves (trivialFib C)) :
    (t.diagramInvolution i).Preserves (underlyingCof J C) := by
  let r := i.activeInvolution.diagramInvolution t.toInvolutionData
  have a : r.Preserves (trivialFib (ActiveCat J ⥤ C)) :=
    fun _ _ f hf => (trivialFib_iff_app (r.R.map f)).mpr fun _ =>
      h _ ((trivialFib_iff_app f).mp hf _)
  exact fun _ _ f hf => a.llp ((forget J C).map f) hf

variable [HasLimitsOfSize.{0, 0} C]

lemma MonoidalInvolution.factorization_fine [MatchingAcyclicity C]
    (h : t.toInvolutionData.Preserves (trivialFib C)) :
    (t.diagramInvolution i).FactorizationData (underlyingCof J C) (objectwiseTrivialFib J C) where
  cellular := cellular_underlyingCof
  preserves := t.preserves_underlyingCof i h
  factor := ⟨⟨factorization J C⟩⟩
  seqClosed := by
    have := objectwiseTrivialFib_seq (J := J) (C := C)
    exact seqColimitClosed_arrow _

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open SplitDiagram
universe v u

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C]
  (t : MonoidalInvolution C) (i : CutInvolution J)

variable [HasLimitsOfSize.{0, 0} C]
section
variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]

lemma SplitDiagram.seqColimitClosed_acyclicMatchingBelow (p : ℕ → Prop) :
    SeqColimitClosed (fun X : SplitDiagram J C => X.AcyclicMatchingBelow p) := by
  intro _ _ hc h I _ P
  exact SubsetDiagram.seqClosed_acyclicMatching p (isColimitOfPreserves
      (P.subsetDiagramFunctor C) hc)
    (fun n => h n P)

lemma SplitDiagram.seqColimitClosed_acyclicMatching :
    SeqColimitClosed (fun X : SplitDiagram J C => X.AcyclicMatching) := by
  intro _ _ hc h
  exact (SplitDiagram.seqColimitClosed_acyclicMatchingBelow _ hc (fun n => AcyclicMatching.below
        (h n) _)).acyclicMatching

namespace MonoidalInvolution
variable {F : C ⥤ C} (η : 𝟭 C ⟶ F)

def equivariantReplacement : PointedEndofunctor (t.diagramInvolution i).EquivariantObj :=
  (t.diagramInvolution i).iterateAttachment ⟨resolveDiagram J η, resolutionUnit η⟩

lemma acyclicMatching_equivariantReplacement (X : (t.diagramInvolution i).EquivariantObj) :
    ((t.equivariantReplacement i η).functor.obj X).obj.AcyclicMatching :=
  (t.diagramInvolution i).iterateAttachment_finishes ⟨resolveDiagram J η, resolutionUnit η⟩
    SplitDiagram.seqColimitClosed_acyclicMatching (acyclicMatching_resolveDiagram η) X

end MonoidalInvolution
end

namespace MonoidalInvolution
variable {F : C ⥤ C} (η : 𝟭 C ⟶ F)
  (s : t.toInvolutionData.Preserves (trivialFib C))
include s

lemma underlyingCof_equivariantReplacement (X : (t.diagramInvolution i).EquivariantObj) :
    underlyingCof J C ((t.equivariantReplacement i η).point.app X).hom :=
  (t.diagramInvolution i).iterateAttachment_cell ⟨resolveDiagram J η, resolutionUnit η⟩
    cellular_underlyingCof
    (t.preserves_underlyingCof i s)
    (fun _ => True) (by intros; trivial)
    (fun _ => underlyingCof_resolutionUnit η _) trivial

variable [MatchingAcyclicity C] [Relative C] [CofCategory C] [RelativeTensor C]
  (d : Homotopical t.R) (w : WeakEq η)
include d w

lemma weakEq_equivariantReplacement {X : (t.diagramInvolution i).EquivariantObj} (h : X.obj.Segal) :
    WeakEq ((t.equivariantReplacement i η).point.app X).hom :=
  ((t.diagramInvolution i).iterateAttachment_cell ⟨resolveDiagram J η, resolutionUnit η⟩
      cellular_trivial_underlyingCof
    ((t.preserves_underlyingCof i s).inf (fun _ _ _ hf => t.homotopical_diagramInvolution i d hf))
    (fun Y => Y.Segal)
    (fun m h => ((segalBelow_iff_weakEq m.2 _).mp (h.below _)).segal)
    (fun h => ⟨underlyingCof_resolutionUnit η _, weakEq_resolutionUnit η w h⟩) h).2

lemma single_equivariantReplacement {X : (t.diagramInvolution i).EquivariantObj} (h : X.obj.Segal)
    (P : C → Prop) (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    {x : J} (hx : arity x = 1) :
    P (((t.equivariantReplacement i η).functor.obj X).obj.obj x) := by
  have hw := t.weakEq_equivariantReplacement i η s d w h
  obtain ⟨g, hg⟩ :=
    (t.diagramInvolution i).iterateAttachment_factors ⟨resolveDiagram J η, resolutionUnit η⟩ X
  have e : WeakEq g := ((weakEq_resolutionUnit η w h).right).mp (hg.symm ▸ hw)
  exact forward (e x) (resolveDiagram_single η w h P good back forward hx)

end MonoidalInvolution

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category Limits

open SplitDiagram
universe v u

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [HasCofFactorization C] [HasLimitsOfSize.{0, 0} C]

variable (t : MonoidalInvolution C)

private lemma fullyFaithful_reflects_lift {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) [F.Full] [F.Faithful]
    {A B X Y : D} {i : A ⟶ B} {p : X ⟶ Y}
    (h : HasLiftingProperty (F.map i) (F.map p)) :
    HasLiftingProperty i p := by
  constructor
  intro _ _ s
  exact ⟨⟨⟨F.preimage (s.map F).lift,
    F.map_injective (by simp), F.map_injective (by simp)⟩⟩⟩

lemma MonoidalInvolution.matchingTrivialFib_post (h : t.toInvolutionData.Preserves (trivialFib C))
    {X Y : SplitDiagram J C} {p : X ⟶ Y} (hp : matchingTrivialFib J C p) :
    matchingTrivialFib J C ((post J t.R).map p) := by
  intro I _ P
  rw [← MorphismProperty.IsWeakFactorizationSystem.rlp (W₁ := SubsetDiagram.pointwiseCof I C)
    (W₂ := SubsetDiagram.matchingTrivialFib I C)]
  intro _ _ f hf
  let s : CutInvolution (SubsetIndex I) := ⟨𝟭 _, .id _, rfl⟩
  let r := t.diagramInvolution s
  let e := SubsetIndex.subsetDiagramEquiv I C
  let a := e.symm.toAdjunction.comp r.adj
  refine (a.hasLiftingProperty_iff f ((P.preservesSlots.pull C).map p)).mp ?_
  refine fullyFaithful_reflects_lift e.functor (SubsetDiagram.pointwiseCof_matchingTrivialFib ?_
      (hp P))
  intro x
  exact h.llp _ (hf x)

variable (i : CutInvolution J)

variable [HasColimitsOfSize.{0, 0} C]

def SplitDiagram.Cofibrant (X : SplitDiagram J C) : Prop :=
  (matchingTrivialFib J C).llp (initial.to X)

lemma SplitDiagram.cofibrant_replacement [MatchingAcyclicity C] (X : SplitDiagram J C) :
    ((replacement J C).obj X).Cofibrant :=
  llp_replacement X

lemma SplitDiagram.Cofibrant.lift {A X Y : SplitDiagram J C} (ha : A.Cofibrant)
    {p : X ⟶ Y} (hp : matchingTrivialFib J C p) (b : A ⟶ Y) :
    ∃ l, l ≫ p = b := by
  have := ha p hp
  let s : CommSq (initial.to X) (initial.to A) p b := ⟨Subsingleton.elim ..⟩
  exact ⟨s.lift, s.fac_right⟩

end

end OAI.CategoryTheory.DG
