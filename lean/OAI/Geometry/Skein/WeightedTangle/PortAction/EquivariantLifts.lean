import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.Geometry.Skein.WeightedTangle.PortAction.ModelComparison
import OAI.Geometry.Skein.WeightedTangle.PortAction.ReflectedModels
import OAI.Geometry.Skein.WeightedTangle.PortAction.WeightDiagrams

/-!
Lifting diagrams across a comparison of site models gives strict, reflection-compatible
approximations of scaled operations.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor Limits

universe v u

attribute [local instance] relativeCluster
open CommutingSquare OAI.CategoryTheory.DG.Grothendieck
universe d e

variable {H : Type} [SmallCategory H]
  {B : H → Type} [∀ h, SubstitutionSystem.{0} (B h)] [IndexedSubstitution B]
  {T : H → Type} [∀ h, SubstitutionSystem.{0} (T h)] [IndexedSubstitution T]
  {D : H → Type d} [∀ h, SubstitutionSystem.{e} (D h)] [IndexedSubstitution D]

section
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {G : I → Type} [∀ i, SubstitutionSystem.{0} (G i)] [IndexedSubstitution G]
  {R : K → Type d} [∀ k, SubstitutionSystem.{e} (R k)] [IndexedSubstitution R]
  {F : I ⥤ K}

abbrev Commuting (g : CutInvolution (TotalContext G)) (r : CutInvolution (TotalContext R))
    (p : IndexedSubstitution.Map G R F) :=
  p.totalMap ⋙ r.swap = g.swap ⋙ p.totalMap

end

open _root_.CategoryTheory.Prod

variable {β : CutInvolution (TotalContext B)} {τ : CutInvolution (TotalContext T)}
  {δ : CutInvolution (TotalContext D)}
  {q : IndexedSubstitution.Map B T (𝟭 H)} {r : IndexedSubstitution.Map B D (𝟭 H)}

structure ModelSquare (cq : Commuting β τ q) (cr : Commuting β δ r) where

  V : Type
  [cat : SmallCategory V]
  P : H × V → Type
  [gramP : ∀ i, SubstitutionSystem.{0} (P i)]
  [lectP : IndexedSubstitution P]
  A : H × V → Type
  [gramA : ∀ i, SubstitutionSystem.{0} (A i)]
  [lectA : IndexedSubstitution A]
  π : CutInvolution (TotalContext P)
  α : CutInvolution (TotalContext A)
  a : IndexedSubstitution.Map P A (𝟭 _)
  b : IndexedSubstitution.Map P B (fst H V)
  p : IndexedSubstitution.Map A T (fst H V)
  productParameter : H × V ⥤ H
  l : IndexedSubstitution.Map A D productParameter
  kb : FiberwiseAspherical b
  kp : FiberwiseAspherical p
  ca : Commuting π α a
  cb : Commuting π β b
  cp : Commuting α τ p
  turn : ReflectionComparison α δ l.totalMap
  validReflection : turn.Valid
  eqn : b.totalMap ⋙ q.totalMap = a.totalMap ⋙ p.totalMap
  across : b.totalMap ⋙ r.totalMap ⟶ a.totalMap ⋙ l.totalMap
  fits : Fits (.strict ca) (.strict cb) turn (.strict cr) across
  stepped (x : TotalContext P) : IsIso (across.app x).fiber

attribute [instance] ModelSquare.cat ModelSquare.gramP ModelSquare.gramA ModelSquare.lectP
  ModelSquare.lectA

namespace ModelSquare

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} C]
  [Relative C] [RelativeTensor C] [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C]
    [LeftProper C]
  {t : MonoidalInvolution C} (ht : t.toInvolutionData.Preserves (trivialFib C))
  (J : Type) [SmallCategory J]

variable {cq : Commuting β τ q} {cr : Commuting β δ r}
  (R : ModelSquare cq cr) {J} (G : EquivariantDiagram J t δ)

section
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {AA : I → Type} [∀ i, SubstitutionSystem.{0} (AA i)] [IndexedSubstitution AA]
  {DD : K → Type d} [∀ k, SubstitutionSystem.{e} (DD k)] [IndexedSubstitution DD]
  {F : I ⥤ K}
  {g : CutInvolution (TotalContext AA)} {i : CutInvolution (TotalContext DD)}

abbrev pullComparison (t : MonoidalInvolution C) {p : IndexedSubstitution.Map AA DD F}
    (h : Commuting g i p) :
    EquivariantMap t g i p :=
  t.pullBetween g i p.strictOnSlots.preservesSlots.toPreservesCuts h

omit [HasColimitsOfSize.{0, 0, v, u} C] [HasLimitsOfSize.{0, 0, v, u} C] [Relative C]
  [RelativeTensor C] [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C]
  [LeftProper C] in
lemma stay_carries (t : MonoidalInvolution C) {p : IndexedSubstitution.Map AA DD F}
    (h : Commuting g i p) :
    (ReflectionComparison.strict h).Carries (pullComparison t h) :=
  ReflectionComparison.strict_carries _ _ _

end

abbrev restriction (t : MonoidalInvolution C) : EquivariantMap t R.α δ R.l :=
  R.validReflection.equivariantMap t R.l.strictOnSlots.preservesSlots.toPreservesCuts

omit [HasColimitsOfSize.{0, 0, v, u} C] [HasLimitsOfSize.{0, 0, v, u} C] [Relative C]
  [RelativeTensor C] [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C]
  [LeftProper C] in
lemma restriction_carries (t : MonoidalInvolution C) : R.turn.Carries (R.restriction t) :=
  R.validReflection.carries t R.l.strictOnSlots.preservesSlots.toPreservesCuts

structure ComparisonDiagram where
  Z : EquivariantDiagram J t R.π
  U : EquivariantDiagram J t R.α
  z : Z ⟶ (postCompose J (pullComparison t R.cb)).obj ((postCompose J (pullComparison t cr)).obj G)
  u : U ⟶ (postCompose J (R.restriction t)).obj G
  link : Z ⟶ (postCompose J (pullComparison t R.ca)).obj U
  F : EquivariantDiagram J t τ
  y : U ⟶ (postCompose J (pullComparison t R.cp)).obj F
  lift : (postCompose J (pullComparison t cr)).obj G ⟶ (postCompose J (pullComparison t cq)).obj F
  src (j : J) (x : TotalContext R.P) :
    (z.app j).hom.app x ≫ (G.obj j).obj.map (R.fits.act x) =
      (link.app j).hom.app x ≫ (u.app j).hom.app (R.a.totalMap.obj x)
  tgt (j : J) (x : TotalContext R.P) :
    (z.app j).hom.app x ≫ (lift.app j).hom.app (R.b.totalMap.obj x) ≫
        eqToHom (congrArg (fun f : TotalContext R.P ⥤ TotalContext T => (F.obj j).obj.obj (f.obj x)) R.eqn) =

      (link.app j).hom.app x ≫ (y.app j).hom.app (R.a.totalMap.obj x)
  fine (j : J) : SplitDiagram.objectwiseTrivialFib _ _ (z.app j).hom
  clean : WeakEq u
  clean_y : WeakEq y
  we : WeakEq lift
  segalTransport (j : J) : SegalTransport (F.obj j).obj

def comparisonMap :
    (postCompose J (pullComparison t R.cb)).obj ((postCompose J (pullComparison t cr)).obj G) ⟶
    (postCompose J (pullComparison t R.ca)).obj ((postCompose J (R.restriction t)).obj G) :=
  (R.fits.whisker (stay_carries t R.ca) (stay_carries t R.cb) (R.restriction_carries t)
    (stay_carries t cr) J).app G

omit [HasColimitsOfSize.{0, 0, v, u} C] [HasLimitsOfSize.{0, 0, v, u} C] [RelativeTensor C]
  [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C] [LeftProper C] in
lemma comparisonMap_we (g : ∀ j, SegalTransport (G.obj j).obj) : WeakEq (R.comparisonMap G) :=
  fun j x => (we_iff_base_step (G.obj j).obj _ _ (R.stepped x)).mpr ((g j).steps ..)

def strictComparison (t : MonoidalInvolution C) (J : Type) [SmallCategory J] :
    postCompose J (pullComparison t cq) ⋙ postCompose J (pullComparison t R.cb) ≅
    postCompose J (pullComparison t R.cp) ⋙ postCompose J (pullComparison t R.ca) :=
  (fits_strict R.ca R.cb R.cp cq R.eqn).square
    (stay_carries t R.ca) (stay_carries t R.cb) (stay_carries t R.cp) (stay_carries t cq) J

omit [HasColimitsOfSize.{0, 0, v, u} C] [HasLimitsOfSize.{0, 0, v, u} C] [Relative C]
  [RelativeTensor C] [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C]
  [LeftProper C] in
lemma strictComparison_app (F : EquivariantDiagram J t τ) (j : J) (x : TotalContext R.P) :
    (((R.strictComparison t J).hom.app F).app j).hom.app x =
      eqToHom (congrArg (fun f : TotalContext R.P ⥤ TotalContext T => (F.obj j).obj.obj (f.obj x))
          R.eqn) := by
  change (F.obj j).obj.map (Active.iso ((eqToHom R.eqn).app x)) = _

  suffices ∀ {f g : TotalContext R.P ⥤ TotalContext T} (e : f = g),
      (F.obj j).obj.map (Active.iso ((eqToHom e).app x)) =
        eqToHom (congrArg (fun f : TotalContext R.P ⥤ TotalContext T => (F.obj j).obj.obj (f.obj x)) e) from this _
  rintro f _ rfl
  exact (F.obj j).obj.map_id _

include ht in
lemma exists_comparison [CofibrantUnit C] [HasLocalPresheafModels C]
    (w : Homotopical (q.strictOnSlots.preservesSlots.splitExtension C)) (g : ∀ j,
        SegalTransport (G.obj j).obj) :
    Nonempty (ComparisonDiagram R G) := by
  obtain ⟨d⟩ := CommonModel.exists_intermediate
    (postComposeMate ht J (pullComparison t R.ca)) (postComposeMate ht J (pullComparison t R.cb))
    (postComposeMate ht J (pullComparison t R.cp)) (postComposeMate ht J (pullComparison t cq))
    (X := (postCompose J (R.restriction t)).obj G)
    (Y := (postCompose J (pullComparison t cr)).obj G) (R.strictComparison t J) (R.comparisonMap G)
    (modelAdjunctionLaunch ht J R.kb _) (modelAdjunctionLaunch ht J R.kp _) (modelAdjunctionWe ht J _ w)
    (fun j => (g j).pull R.l) (fun j => (g j).pull r) (R.comparisonMap_we G g)
  refine ⟨d.Z, d.U, d.z, d.u, d.t, d.F, d.y, d.lift, fun j x => ?_, fun j x => ?_,
    d.fine, d.source, d.target, d.we, d.good⟩
  · exact congrArg (fun n => (n.app j).hom.app x) d.src
  · rw [← strictComparison_app]
    exact congrArg (fun n => (n.app j).hom.app x) d.tgt

def ComparisonDiagram.post {R : ModelSquare cq cr} {G : EquivariantDiagram J t δ}
    (L : ComparisonDiagram R G) {F : EquivariantDiagram J t τ} (f : L.F ⟶ F) (w : WeakEq f) :
      ComparisonDiagram R G where
  Z := L.Z
  U := L.U
  z := L.z
  u := L.u
  link := L.link
  F := F
  y := L.y ≫ (postCompose J (pullComparison t R.cp)).map f
  lift := L.lift ≫ (postCompose J (pullComparison t cq)).map f
  src := L.src
  tgt j x := by
    change _ ≫ ((L.lift.app j).hom.app _ ≫ (f.app j).hom.app _) ≫ _ =
      _ ≫ (L.y.app j).hom.app _ ≫ (f.app j).hom.app _
    erw [assoc, eqToHom_naturality (fun g : TotalContext R.P ⥤ TotalContext T =>
      (f.app j).hom.app (g.obj x)) R.eqn,
      ← assoc ((L.lift.app j).hom.app _), ← assoc, L.tgt j x, assoc]
    rfl
  fine := L.fine
  clean := L.clean
  clean_y := L.clean_y.comp (fun j x => w j _)
  we := L.we.comp (fun j x => w j _)
  segalTransport j := (segalTransport_iff (f := (f.app j).hom) (w j)).mp (L.segalTransport j)

include ht in
lemma exists_strict_comparison [CofibrantUnit C] [HasLocalPresheafModels C]
    [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    [PreservesColimitsOfShape ℕ (MonoidalCategory.tensor C)]
    (w : Homotopical (q.strictOnSlots.preservesSlots.splitExtension C)) (d : Homotopical t.R)
    (g : ∀ j, SegalTransport (G.obj j).obj) :
    ∃ L : ComparisonDiagram R G, ∀ j, (L.F.obj j).obj.AcyclicMatching := by

  obtain ⟨L⟩ := exists_comparison ht R G w g
  let f : L.F ⟶ _ := whiskerLeft L.F (t.equivariantReplacement τ (𝟙 _)).point
  have wf : WeakEq f := fun j =>
    t.weakEq_equivariantReplacement τ _ ht d (WeakEq.id _) (L.segalTransport j).segal
  exact ⟨L.post f wf, fun j => t.acyclicMatching_equivariantReplacement τ _ _⟩

end ModelSquare

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG

open _root_.CategoryTheory Category
universe v v' u u' w

open Limits Functor OAI.CategoryTheory.DG.SplitExtension

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K] {F : J ⥤ K}

def ActivelySurjective (F : J ⥤ K) : Prop :=
  ∀ y, ∃ x, ∃ f : F.obj x ⟶ y, Active f ∧
    ∀ z (g : F.obj z ⟶ y), Active g → ∃! k : z ⟶ x, Active k ∧ F.map k ≫ f = g

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C]

private lemma corner_iso {A : Type u'} [Category.{v'} A] [HasInitial A]
    {R : SplitDiagram J C ⥤ A} (d : Normalization R)
    (h : ∀ {x : J} (e : IsEmpty (Slot x)), IsIso ((d.unnormalized.obj (⊥_ A)).unit e)) (a : A) :
    IsIso (d.normalizationMap a) := by
  refine (d.square a).isIso_inl_of_isIso ?_
  let X := (d.unnormalized.obj (⊥_ A)).recover h
  refine ⟨(Unnormalized.embed J C).map (initial.to X), ?_, ?_⟩
  · exact (d.adj (⊥_ A) X).injective (initial.hom_ext _ _)
  · let f : X ⟶ _ := (Unnormalized.fullyFaithful J C).preimage d.initialMap
    exact congrArg (Unnormalized.embed J C).map (initial.hom_ext (initial.to X ≫ f) (𝟙 _))

open OAI.CategoryTheory.DG.SplitExtension.ActiveLan

private lemma leg_iso (h : PreservesSlots F) {x : J} {y : K} {f : F.obj x ⟶ y} (hf : Active f)
    (has : ∀ z (g : F.obj z ⟶ y), Active g → ∃! k : z ⟶ x, Active k ∧ F.map k ≫ f = g)
    (X : SplitDiagram J C) :
    IsIso (leg h X hf) := by
  choose k hk uk using has
  have ak z g hg := (hk z g hg).1
  let r {z} {g} (hg : Active g) := X.map (ak z g hg)
  have natural {w z} {u : w ⟶ z} {g} (hu : Active u) (hg : Active g) :
      X.map hu ≫ r hg = r ((h.active hu).comp hg) := by

    change X.map _ ≫ X.map _ = X.map _
    rw [← X.map_comp]
    congr 1
    exact uk _ _ _ _ ⟨hu.comp (ak z g hg), by rw [F.map_comp, assoc, (hk z g hg).2]⟩

  refine ⟨desc h X r natural, ?_, ?_⟩
  · rw [leg_desc, ← X.map_id]
    unfold r
    congr 1
    exact (uk _ _ _ _ ⟨Active.id _, by simp⟩).symm
  apply hom_ext h X
  intro z g hg
  rw [← assoc, leg_desc, Category.comp_id]
  unfold r
  rw [legPre]
  exact leg_eq h _ _ (hk z g hg).2

lemma wire_iso (h : PreservesSlots F) (H : ActivelySurjective F) (X : SplitDiagram J C) :
    IsIso ((normalization C h).normalizationMap X) := by
  refine corner_iso _ ?_ X
  intro y e
  obtain ⟨x, f, hf, w⟩ := H y
  let I := ⊥_ (SplitDiagram J C)
  have := leg_iso h hf w I
  have : IsIso (leg h I hf ≫ ActiveLan.unit h I e) := by rw [leg_unit]; infer_instance
  exact IsIso.of_isIso_comp_left (leg h I hf) (ActiveLan.unit h I e)

theorem melt_we [Relative C] (h : PreservesSlots F) (H : ActivelySurjective F)
    {X Y : SplitDiagram J C} (f : X ⟶ Y) (hf : WeakEq f) : WeakEq ((h.splitExtension C).map f) := by
  intro y
  obtain ⟨x, u, hu, w⟩ := H y
  have := leg_iso h hu w X
  have := leg_iso h hu w Y
  have hflow : WeakEq (mapApp h f y) := by
    rw [← (WeakEq.iso (leg h X hu)).right, leg_mapApp]
    exact WeakEq.comp (hf x) (WeakEq.iso _)
  let σ := Unnormalized.eval y (C := C)
  let d := normalization C h
  have := wire_iso h H X
  have := wire_iso h H Y
  change WeakEq (σ.map ((Unnormalized.embed K C).map (d.leftAdjoint.map f)))
  rw [← (WeakEq.iso (σ.map (d.normalizationMap X))).right, ← σ.map_comp,
      ← d.normalizationMap_natural, σ.map_comp]
  exact hflow.comp (WeakEq.iso _)

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open OAI.CategoryTheory.DG.Grothendieck (fiberInclusion fiberInclusion_surj fiberInclusion_inj projection)

section GrothendieckConstruction
variable {H : Type} [SmallCategory H] {E F : H → Type}
  [∀ h, SmallCategory (E h)] [∀ h, SmallCategory (F h)]
  {s : IndexedCat E} {t : IndexedCat F} (c : s.Change t (𝟭 H))

lemma unique_lift_to_fiber {h : H} {x : E h} {y : F h} (e : (c.fiberMap h).obj x ⟶ y)
    (w : ∀ z : E h, Bijective (fun f : z ⟶ x => (c.fiberMap h).map f ≫ e))
    (z : Grothendieck s) (g : c.totalMap.obj z ⟶ (fiberInclusion t h).obj y) :
    ∃! k : z ⟶ (fiberInclusion s h).obj x,
      c.totalMap.map k ≫ (fiberInclusion t h).map e = g := by
  let a := OAI.CategoryTheory.DG.Grothendieck.canonicalMap z g.base
  have ca : Cocart (projection s) a := OAI.CategoryTheory.DG.Grothendieck.lift_cocart ..
  have cb := OAI.CategoryTheory.DG.Grothendieck.cocart_move c a ca
  obtain ⟨l, wg, b⟩ := cb.exists_lift g (𝟙 h) (Category.comp_id _)
  let p := (s.act g.base).obj z.fiber
  obtain ⟨l, rfl⟩ := OAI.CategoryTheory.DG.Grothendieck.fiberInclusion_surj (a := (c.fiberMap h).obj p) (b := y) l b
  obtain ⟨f, rfl⟩ := (w p).2 l
  refine ⟨a ≫ (fiberInclusion s h).map f, ?_, ?_⟩
  · beta_reduce
    erw [c.totalMap.map_comp, assoc, c.map_fiber f, ← (fiberInclusion t h).map_comp]
    exact wg
  intro k hk
  change _ ≫ _ = _ at hk
  have kb := congrArg OAI.CategoryTheory.DG.Grothendieck.Hom.base hk
  obtain ⟨m, e', b'⟩ := ca.exists_lift k (𝟙 h)

    ((Category.comp_id _).trans (kb.symm.trans (Category.comp_id _)))
  obtain ⟨m, rfl⟩ := fiberInclusion_surj (a := p) (b := x) m b'
  have : m = f := by
    refine (w p).1 (fiberInclusion_inj (s := t) (cb.ext ?_ rfl))
    erw [wg, (fiberInclusion t h).map_comp _ e, ← c.map_fiber m, ← assoc, ← c.totalMap.map_comp, e']
    exact hk
  exact e'.symm.trans (by rw [this])

end GrothendieckConstruction

lemma includeSites_activelySurjective (K : ChamberFamily.{0}) :
    ActivelySurjective (includeSites K).totalMap := by
  let c := (includeSites K).change
  rintro ⟨h, y⟩
  have w := includeSites_leaf K h
  obtain ⟨x, ⟨a⟩⟩ := w.exists_liftedContext y
  refine ⟨⟨h, x⟩, (fiberInclusion _ h).map a.fill,
      (OAI.CategoryTheory.DG.Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.active a.fill_active,
    fun z g hg => ?_⟩
  obtain ⟨k, e, u⟩ := unique_lift_to_fiber c (x := x) a.fill (w.represents a) z g
  refine ⟨k, ⟨?_, e⟩, fun l h => u l h.2⟩
  intro i
  apply ((includeSites K).strictOnSlots.preservesSlots.mem_live_map k i).mp
  exact live_comp_le _ _ (e.symm ▸ hg _)

attribute [local instance] relativeCluster DGCat.relativeDK
open OAI.CategoryTheory.DG.DGCat SpatialAlgebra

abbrev SiteModelSquare (K : ChamberFamily.{0}) :=
  ModelSquare (β := indexedSitePresheafFlop K) (τ := extendedSitePresheafFlop K)
    (δ := reversal .bare)
    (q := includeSites _) (r := project _) (includeSites_minus K) (project_minus K)

variable {K : ChamberFamily.{0}} {J : Type} [SmallCategory J]

abbrev LiftDiagram (R : SiteModelSquare K) (X : J ⥤ BareEquivariantModels) :=
  ModelSquare.ComparisonDiagram (t := opInvolution) R X

lemma exists_strict_lift (R : SiteModelSquare K) {S : BareEquivariantModels} {a : StrandDot S.obj}
    {X : J ⥤ BareEquivariantModels} {v : (CategoryTheory.Functor.const J).obj S ⟶ X}
    (h : SingleActionLift S a X v) :
    ∃ L : LiftDiagram R X, ∀ j, (L.F.obj j).obj.AcyclicMatching := by
  have : Limits.PreservesColimitsOfShape ℕ (MonoidalCategory.tensor DGCat) :=
    sifted_tensor ..
  have ht : opInvolution.toInvolutionData.Preserves (trivialFib DGCat) :=
    fun _ _ f hf => (trivialFib_opp f).mpr hf
  refine ModelSquare.exists_strict_comparison ht R X ?_ homotopicalOppDK
    (fun j => ⟨h.segal j, fun {i k} f x => h.steps j ⟨i, x⟩ f.unop⟩)
  exact fun _ _ f w => melt_we _ (includeSites_activelySurjective (ChamberFamily.inputPoints K)) f w

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.SubstitutionSystem Manifold.Collars.CompactBody

variable {K : ChamberFamily.{0}} {D : SmallScaleModel (ChamberFamily.inputPoints K)}

namespace SmallScaleModel.ReflectionStable
variable (E : D.ReflectionStable)

abbrev changeContext (x : TotalContext D.AdmissibleColor) :=
  (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat BareContexts) _).map
    (changes x.fiber)

def turn (E : D.ReflectionStable) :
    ReflectionComparison E.over (SpatialAlgebra.reversal .bare) D.realize.totalMap where
  app x := changeContext x
  act _ := (OAI.CategoryTheory.DG.Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.active (reflectOp_active _)

lemma changeContext_natural {x y : TotalContext D.AdmissibleColor} (f : x ⟶ y) :
    (minus .bare).map (D.realize.totalMap.map f) ≫ changeContext y =
      changeContext x ≫ D.realize.totalMap.map (E.reversal.totalMap.map f) := by
  refine Grothendieck.ext rfl ?_
  let l := (Neg _).map ((realizeAt D y.base).map f.fiber)
  change ((IndexedSubstitution.rename (C := BareContexts) (𝟙 _)).raw.map l) ≫ changes y.fiber =
    𝟙 _ ≫ (IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map f.base)).raw.map (changes x.fiber) ≫
      (realizeAt D y.base).map (E.arr f.fiber)
  rw [Category.id_comp, changes, changes, reflectOp_pull]
  exact E.square f.fiber

lemma validReflection : E.turn.Valid where
  natural f := E.changeContext_natural f
  law x := by
    let v := x.fiber.post AdmissibleColor.color
    let R :=
      Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat BareContexts)
        (parameterFunctor.obj x.base)
    obtain ⟨e, h⟩ := twice_reflectOp v
    change R.map ((Neg _).map (reflectOp _ v)) ≫ R.map (reflectOp _ (v.post ExtendedSite.minus)) = _
    rw [← R.map_comp]
    exact (congrArg R.map h).trans (by rw [eqToHom_map])

lemma site_turn (x : TotalContext D.AdmissibleSite) :
    E.turn.app (D.includeSites.totalMap.obj x) = 𝟙 _ :=
  (congrArg (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat BareContexts) _ |>.map)
    (reflectOp_sites x.base (x.fiber.post AdmissibleSite.page))).trans
    ((Grothendieck.fiberInclusion _ _).map_id _)

private lemma fit_aux {A B T : Type*} [Category* A] [Category* B] [Category* T]
    (p : A ⥤ T) (q : B ⥤ T) (x : A) (y : B)
    (u : p.obj x ⟶ p.obj x) (h : u = 𝟙 _)
    (f g : q.obj y ⟶ p.obj x) (e : f = g) :
    f ≫ u ≫ p.map (𝟙 x) = 𝟙 _ ≫ q.map (𝟙 y) ≫ g := by
  rw [h, e, p.map_id, q.map_id]
  simp

lemma fits :
    CommutingSquare.Fits (.strict E.welcomes) (.strict E.under_forgetSiteCondition)
      E.turn (.strict (project_minus K)) D.across where
  act x := CategoryTheory.StrictBar.step_active (parameterProjection x.base).op _
  comm x :=
    fit_aux D.realize.totalMap (project _).totalMap
      (D.includeSites.totalMap.obj (E.under.swap.obj x))
      (D.forgetSiteCondition.totalMap.obj (E.under.swap.obj x))
      _ (E.site_turn x)
      ((SpatialAlgebra.reversal .bare).swap.map (D.across.app x)) (D.across.app (E.under.swap.obj x))
      (step_minus (x := (project _).totalMap.obj (D.forgetSiteCondition.totalMap.obj x)) _)

end SmallScaleModel.ReflectionStable

structure SmallScaleModel.EquivariantApproximation
    (D : SmallScaleModel (ChamberFamily.inputPoints K)) :
    Prop where
  reflectionStable : D.ReflectionStable
  admissibleSite : FiberwiseAspherical D.forgetSiteCondition
  admissibleColors_aspherical : FiberwiseAspherical D.forgetCondition

def SmallScaleModel.EquivariantApproximation.modelSquare (S : D.EquivariantApproximation) :
    SiteModelSquare K where
  V := ScaleFamily
  P := D.AdmissibleSite
  A := D.AdmissibleColor
  π := S.reflectionStable.under
  α := S.reflectionStable.over
  a := D.includeSites
  b := D.forgetSiteCondition
  p := D.forgetCondition
  productParameter := parameterFunctor
  l := D.realize
  kb := S.admissibleSite
  kp := S.admissibleColors_aspherical
  ca := S.reflectionStable.welcomes
  cb := S.reflectionStable.under_forgetSiteCondition
  cp := S.reflectionStable.over_forgetCondition
  turn := S.reflectionStable.turn
  validReflection := S.reflectionStable.validReflection
  eqn := D.square
  across := D.across
  fits := S.reflectionStable.fits
  stepped x := by
    change IsIso (𝟙 _)
    infer_instance

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
