import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import OAI.AlgebraicTopology.SimplicialSet.GroupoidNerve
import OAI.CategoryTheory.DG.ParameterizedKan
import OAI.CategoryTheory.DG.SimplicialHomotopy.InjectiveModel

/-!
We test homotopy finality and initiality by weak contractibility of the appropriate comma nerves.
-/

/-! ## Limits in spaces -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category
namespace SimplicialHomotopy
open SSet Simplicial
open SSet.modelCategoryQuillen
open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

open scoped InjectivelyFibrantModel

namespace Model
open MorphismProperty

variable {C D : Type*} [Category* C] [Category* D]
  [ModelCategory C] [ModelCategory D] [Relative C] [Relative D]

omit [Relative D] [Relative C] in
theorem right_fibrant {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G)
    (m : trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F)
    (Y : D) (y : IsFibrant Y) : IsFibrant (G.obj Y) := by
  constructor
  rw [← rlp_eq_of_wfs (trivialCofibrations _) (fibrations _)]
  intro _ _ i hi
  have : HasLiftingProperty i (G.map (terminal.from Y)) :=
    (h.hasLiftingProperty_iff i _).mp (by
      have w : (trivialCofibrations D).rlp (terminal.from Y) := by
        rw [rlp_eq_of_wfs (trivialCofibrations _) (fibrations _)]
        exact y.1
      exact w _ (m i hi))
  constructor
  intro a _ _
  let t : IsTerminal (G.obj (⊤_ D)) :=
    haveI := h.isRightAdjoint
    terminalIsTerminal.isTerminalObj G _
  have s : CommSq a i (G.map (terminal.from Y)) (t.from _) :=
    ⟨t.hom_ext _ _⟩
  exact .mk' ⟨s.lift, s.fac_left, terminal.hom_ext _ _⟩

theorem surjective (c : equivs C = _root_.HomotopicalAlgebra.weakEquivalences C)
    {X Y : C} [IsCofibrant X] [IsFibrant Y] :
    Function.Surjective (fun f : X ⟶ Y => ho f) := by
  have : (equivs C).Q.IsLocalization (weakEquivalences C) := by rw [← c]; infer_instance
  exact map_surjective_of_isLocalization (equivs C).Q X Y

theorem mate_eq (c : equivs C = _root_.HomotopicalAlgebra.weakEquivalences C)
    (d : equivs D = _root_.HomotopicalAlgebra.weakEquivalences D)
    {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G)
    (m : cofibrations C ≤ (cofibrations D).inverseImage F)
    {X : C} {Y : D} [IsCofibrant (F.obj X)] [IsFibrant Y]
    {a b : F.obj X ⟶ Y} (e : ho a = ho b) :
    ho (h.homEquiv _ _ a) = ho (h.homEquiv _ _ b) := by
  have : (equivs D).Q.IsLocalization (weakEquivalences D) := by rw [← d]; infer_instance
  have r : RightHomotopyRel a b :=
    (RightHomotopyRel.iff_map_eq (equivs D).Q _ _).mpr e
  obtain ⟨P, _, ⟨g⟩⟩ := r.exists_good_pathObject
  have f0 : (cofibrations D).rlp P.p₀ := by
    rw [rlp_eq_of_wfs (cofibrations _) (trivialFibrations _), mem_trivialFibrations_iff]
    exact ⟨inferInstance, inferInstance⟩
  have w : trivialFibrations _ (G.map P.p₀) := by
    rw [← rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)]
    exact fun _ _ i hi => (h.hasLiftingProperty_iff _ _).mp (f0 _ (m i hi))
  have qw : WeakEq (G.map P.p₀) := by rw [WeakEq,c]; exact w.2
  have iw : WeakEq (G.map P.ι) :=
    qw.left.mp (by rw [← map_comp, P.ι_p₀, G.map_id]; exact WeakEq.id _)
  have := iw.isIso
  have eq : ho (G.map P.p₀) = ho (G.map P.p₁) := by
    rw [← cancel_epi (ho (G.map P.ι)),
      ← ho_comp, ← map_comp, P.ι_p₀, ← ho_comp, ← map_comp, P.ι_p₁]
  calc
    _ = ho (h.homEquiv _ _ (g.h ≫ P.p₀)) := congrArg (ho ∘ h.homEquiv _ _) g.h₀.symm
    _ = ho (h.homEquiv _ _ (g.h ≫ P.p₁)) := by
      rw [h.homEquiv_naturality_right, h.homEquiv_naturality_right, ho_comp, ho_comp, eq]
    _ = _ := congrArg (ho ∘ h.homEquiv _ _) g.h₁

theorem couniversalArrow (c : equivs C = _root_.HomotopicalAlgebra.weakEquivalences C)
    (d : equivs D = _root_.HomotopicalAlgebra.weakEquivalences D)
    [∀ X : C, IsCofibrant X] [∀ X : D, IsCofibrant X]
    {F : C ⥤ D} {G : D ⥤ C} (k : Homotopical F) (h : F ⊣ G)
    (m : cofibrations C ≤ (cofibrations D).inverseImage F)
    (Y : D) (y : IsFibrant Y) :
    CouniversalArrow k.hoAction (ho (h.counit.app Y)) := by
  change CouniversalArrow k.hoAction (x := Y) (y := G.obj Y) _
  have : IsFibrant (G.obj Y) := right_fibrant h (by
    intro _ _ i hi
    constructor
    · exact m _ hi.1
    · rw [← d]
      exact k (by rw [WeakEq,c]; exact hi.2)) Y y
  let ε : F.obj (G.obj Y) ⟶ Y := h.counit.app Y
  change CouniversalArrow k.hoAction (ho ε)
  have t {X} (a : X ⟶ G.obj Y) :
      k.hoAction (ho a) ≫ ho ε = ho ((h.homEquiv X Y).symm a) := by
    rw [Homotopical.hoAction_apply, k.map_ho, ← ho_comp, h.homEquiv_symm_apply]
  constructor
  · intro X g
    obtain ⟨g, rfl⟩ := surjective d g
    refine ⟨ho (h.homEquiv _ _ g), ?_⟩
    rw [t, Equiv.symm_apply_apply]
  · intro X a b e
    obtain ⟨a, rfl⟩ := surjective c a
    obtain ⟨b, rfl⟩ := surjective c b
    rw [t, t] at e
    simpa using mate_eq c d h m e

end Model

local instance (X : SmallSSet) : IsCofibrant X := ⟨show Mono _ by infer_instance⟩

variable {J K : Type} [SmallCategory J] [SmallCategory K]

theorem injectivelyFibrant_ran_spec (u : J ⥤ K) {X : J ⥤ SmallSSet} (x : InjectivelyFibrant X) :
    IsRan u (Y := u.ran.obj X) (X := X) (ho (u.ranCounit.app X)) :=
  Model.couniversalArrow rfl rfl (by exact fun _ _ _ h i => h (u.obj i)) (u.ranAdjunction SmallSSet)
    (fun _ _ _ h i => h (u.obj i)) _ x

theorem injectivelyFibrant_limit {X : J ⥤ SmallSSet} (x : InjectivelyFibrant X) :
    IsHolim (ho (limit.cone X).π) :=
  Model.couniversalArrow rfl rfl (by exact fun _ _ _ h _ => h) (constLimAdj (J := J)
      (C := SmallSSet)) (fun _ _ _ h _ => h) _ x

theorem injectivelyFibrant_cone {X : J ⥤ SmallSSet} (x : InjectivelyFibrant X) {c : Cone X}
    (h : IsLimit c) :
    IsHolim (ho c.π) := by
  let a := h.conePointUniqueUpToIso (limit.isLimit X)
  have := (WeakEq.iso a.hom).isIso
  have b : c.π = (CategoryTheory.Functor.const J).map a.hom ≫ (limit.cone X).π :=
    NatTrans.ext (funext fun j => ((limit.isLimit X).fac c j).symm)
  rw [b, ho_comp, ←hoConst_ho]
  exact (injectivelyFibrant_limit x).pre _

theorem injectivelyFibrant_comp (p : J ⥤ K)
    (g : ∀ k : K, ∃ (T : Type) (a : Discrete T ⥤ CostructuredArrow p k), a.Final)
    {X : K ⥤ SmallSSet} (x : InjectivelyFibrant X) : InjectivelyFibrant (p ⋙ X) := by
  apply Model.right_fibrant (p.lanAdjunction SmallSSet) _ X x
  rw [InjectivelyFibrantModel.tc_eq, InjectivelyFibrantModel.tc_eq]
  intro A B i hi k
  obtain ⟨T, a, ea⟩ := g k
  let C (F : J ⥤ SmallSSet) :=
    (LeftExtension.mk (p.lan.obj F) (p.lanUnit.app F)).coconeAt k
  have h (F) : IsColimit ((C F).whisker a) :=
    (Final.isColimitWhiskerEquiv a (C F)).symm
      (isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _ k)
  apply MorphismProperty.IsStableUnderColimitsOfShape.condition
    _ _ _ _ (h A) (h B)
    (whiskerLeft a (whiskerLeft (CostructuredArrow.proj p k) i))
    (fun _ => hi _)
  intro t
  set z := a.obj t
  change ((p.lanUnit.app A).app z.left ≫ (p.lan.obj A).map z.hom) ≫
    (p.lan.map i).app k = i.app _ ≫ (p.lanUnit.app B).app _ ≫ _
  have q : (i.app z.left ≫ (p.lanUnit.app B).app _) =
      (p.lanUnit.app A).app z.left ≫ (p.lan.map i).app _ :=
    congr_app (p.lanUnit.naturality i) z.left
  rw [assoc, NatTrans.naturality, ← assoc, ← q, assoc]

  rfl

theorem discrete_final {T : Type} (a : Discrete T ⥤ J)
    (H : ∀ j, Unique (Σ t : T, j ⟶ a.obj (.mk t))) :
    a.Final := by
  constructor
  intro j
  have f : Function.Surjective (fun u : Σ t : T, j ⟶ a.obj (.mk t) =>
      (StructuredArrow.mk u.2 : StructuredArrow j a)) :=
    fun y => ⟨⟨y.right.as, y.hom⟩, rfl⟩
  let := H j
  let := f.unique
  infer_instance

theorem injectivelyFibrant_structured (u : J ⥤ K) (k : K) {X : J ⥤ SmallSSet}
    (x : InjectivelyFibrant X) :
    InjectivelyFibrant (StructuredArrow.proj k u ⋙ X) := by
  let p := StructuredArrow.proj k u
  refine injectivelyFibrant_comp p ?_ x
  intro j
  let a (g : k ⟶ u.obj j) : CostructuredArrow p j :=
    CostructuredArrow.mk (Y := StructuredArrow.mk g) (𝟙 j)
  refine ⟨_, Discrete.functor a, discrete_final _ ?_⟩
  intro b
  let g := b.left.hom ≫ u.map b.hom
  let l : b ⟶ a g :=
    CostructuredArrow.homMk (StructuredArrow.homMk b.hom rfl)
      (show b.hom ≫ 𝟙 _ = _ from comp_id _)
  refine { default := ⟨g, l⟩, uniq := ?_ }
  rintro ⟨f, h⟩
  have r : h.left.right = b.hom := by
    simpa using (show h.left.right ≫ 𝟙 _ = b.hom from CostructuredArrow.w h)
  have e : g = f := by
    unfold g; rw [←r]
    exact StructuredArrow.w h.left
  subst f
  have : h = l :=
    CostructuredArrow.hom_ext _ _ (StructuredArrow.hom_ext _ _ r)
  subst h
  rfl

theorem injectivelyFibrant_ran_spec_at (u : J ⥤ K) {X : J ⥤ SmallSSet} (x : InjectivelyFibrant X)
    (k : K) :
    IsHolim (rightAt u (Y := u.ran.obj X) (X := X) (ho (u.ranCounit.app X)) k) := by
  rw [rightAt, res_ho, ← ho_comp]
  exact injectivelyFibrant_cone (injectivelyFibrant_structured u k x)
    (isPointwiseRightKanExtensionOfIsRightKanExtension
      (u.ran.obj X) (u.ranCounit.app X) k)

instance : ExtendsRight SmallSSet where
  cone X := by
    obtain ⟨Y, i, wi, y⟩ := inject X
    exact ⟨_, _, (injectivelyFibrant_limit y).post wi.isoHo.inv⟩
  local_ran u X := by
    obtain ⟨Y, i, wi, y⟩ := inject X
    refine ⟨_, _, (injectivelyFibrant_ran_spec u y).post wi.isoHo.inv, fun j => ?_⟩
    rw [rightAt, HoAction.comp, ← assoc]
    exact (injectivelyFibrant_ran_spec_at u y j).post _

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- The nerve is weakly contractible. Only used on small categories. -/
def Aspheric (I : Type) [SmallCategory I] : Prop :=
  WeakEq (terminal.from (nerve I))

def HomotopyFinal (u : I ⥤ J) : Prop :=
  ∀ j : J, Aspheric (StructuredArrow j u)

def HomotopyInitial (u : I ⥤ J) : Prop :=
  ∀ j : J, Aspheric (CostructuredArrow u j)

class Finality (C : Type z) [Category.{w} C] [Relative C] : Prop where
  preservesHocolim {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J}
    (h : HomotopyFinal u) (Y : J ⥤ C) : PreservesHocolim u Y

class Initiality (C : Type z) [Category.{w} C] [Relative C] : Prop where
  preservesHocolim {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J}
    (h : HomotopyInitial u) (Y : J ⥤ C) : PreservesHolim u Y

theorem HomotopyFinal.preservesHocolim [Finality C] {u : I ⥤ J} (h : HomotopyFinal u) (Y : J ⥤ C) :
    PreservesHocolim u Y :=
  Finality.preservesHocolim h Y

theorem HomotopyInitial.preservesHocolim [Initiality C] {u : I ⥤ J} (h : HomotopyInitial u)
    (Y : J ⥤ C) :
    PreservesHolim u Y :=
  Initiality.preservesHocolim h Y

/-- All locally constant diagrams over aspheric categories are constant up to iso. -/
class FlatSections (C : Type z) [Category.{w} C] [Relative C] : Prop where
  constant {I : Type} [SmallCategory I] (h : Aspheric I)
    (X : I ⥤ C) (hX : Inverts ⊤ X) :
    ∃ (x : C) (p : DerivedHom X ((const I).obj x)), IsIso p

class HasLocalPresheafModels (C : Type z) [Category.{w} C] [Relative C] : Prop where
  presheafModel {I : Type} [SmallCategory I] {W : MorphismProperty I} {X : I ⥤ C}
    (hX : Inverts W X) :
    ∃ (R : I ⥤ Iᵒᵖ ⥤ SmallSSet) (T : (Iᵒᵖ ⥤ SmallSSet) ⥤ C)
      (d : Homotopical T) (e : DerivedHom X (R ⋙ T)), Inverts W R ∧ d.KeepsColimits ∧ IsIso e

open Fiber

/-- Inclusion into the comma over j of the strict fiber. -/
@[simps]
def fiberTest (u : I ⥤ J) (j : J) : u.Fiber j ⥤ CostructuredArrow u j where
  obj x := CostructuredArrow.mk (eqToHom x.2)
  map f := CostructuredArrow.homMk (fiberInclusion.map f)
    ((fiberInclusionCompIsoConst.hom.naturality f).trans (comp_id _))
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl

/-- Category of lifts with given domain of one arrow. -/
abbrev LiftCat (u : I ⥤ J) (i : I) {j : J} (f : u.obj i ⟶ j) :=
  StructuredArrow (CostructuredArrow.mk f) (fiberTest u j)

def AsphericLifts (u : I ⥤ J) : Prop :=
  ∀ (i : I) {j : J} (f : u.obj i ⟶ j), Aspheric (LiftCat u i f)

theorem AsphericLifts.homotopyFinal {u : I ⥤ J} (h : AsphericLifts u) (j : J) :
    HomotopyFinal (fiberTest u j) :=
  fun a => h a.left a.hom

structure AsphericCover (u : I ⥤ J) : Prop where
  asphericLifts : AsphericLifts u
  aspheric (j : J) : Aspheric (u.Fiber j)

/-- The category of covers of the base K lifting to u. -/
structure CoverPullback (u : I ⥤ J) (b : K ⥤ J) where
  X : Type
  [cat : SmallCategory X]
  p : X ⥤ K
  w : X ⥤ I
  covers : AsphericCover p
  eqn : w ⋙ u = p ⋙ b

namespace CoverPullback

attribute [instance] cat

variable {u : I ⥤ J} {b : K ⥤ J}

@[ext]
structure Hom (a d : CoverPullback u b) where
  t : a.X ⥤ d.X
  tp : t ⋙ d.p = a.p
  tw : t ⋙ d.w = a.w

instance : Category (CoverPullback u b) where
  Hom := Hom
  id _ := ⟨𝟭 _, rfl, rfl⟩
  comp f g := ⟨f.t ⋙ g.t,
    (congrArg (f.t ⋙ ·) g.tp).trans f.tp,
    (congrArg (f.t ⋙ ·) g.tw).trans f.tw⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CoverPullback

def ContractibleSections (Y : J ⥤ SmallSSet) : Prop :=
  ∃ p : DerivedHom ((const J).obj (⊤_ SmallSSet)) Y, IsHolim p

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

theorem ho_nerveMap {u v : I ⥤ J} (t : u ⟶ v) :
    ho (nerveMap u) = ho (nerveMap v) :=
  SimplicialHomotopy.ho_homotopy (AlgebraicTopology.SimplicialSet.nerveHomotopy t)

theorem ho_nerveMap_zigzag {u v : I ⥤ J} (h : Zigzag u v) :
    ho (nerveMap u) = ho (nerveMap v) := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rcases s with (⟨t⟩|⟨t⟩)
    · exact ih.trans (ho_nerveMap t.some)
    · exact ih.trans (ho_nerveMap t.some).symm

theorem weakEq_nerveMap_zigzag (u : I ⥤ J) (v : J ⥤ I)
    (l : Zigzag (u ⋙ v) (𝟭 I)) (r : Zigzag (v ⋙ u) (𝟭 J)) :
    WeakEq (nerveMap u) := by
  refine SimplicialHomotopy.sat _ ⟨ho (nerveMap v), ?_, ?_⟩
  · rw [← ho_comp, ← ho_id]
    exact ho_nerveMap_zigzag l
  · rw [← ho_comp, ← ho_id]
    exact ho_nerveMap_zigzag r

theorem weakEq_nerveMap_equivalence (u : I ⥤ J) [u.IsEquivalence] :
    WeakEq (nerveMap u) :=
  weakEq_nerveMap_zigzag u u.inv
    (.of_hom u.asEquivalence.unitIso.inv)
    (.of_hom u.asEquivalence.counitIso.hom)

theorem aspheric_iff {u : I ⥤ J} (h : WeakEq (nerveMap u)) :
    Aspheric I ↔ Aspheric J := by
  unfold Aspheric
  rw [← terminal.comp_from (nerveMap u)]
  exact h.right

theorem aspheric_iff_of_equivalence (e : I ≌ J) :
    Aspheric I ↔ Aspheric J :=
  aspheric_iff (weakEq_nerveMap_equivalence e.functor)

namespace Aspheric

theorem nerveMap_weakEq (hI : Aspheric I) (hJ : Aspheric J) (u : I ⥤ J) :
    WeakEq (nerveMap u) :=
  hJ.left.mp (by rw [terminal.comp_from]; exact hI)

theorem retract (u : I ⥤ J) (v : J ⥤ I) (h : Zigzag (u ⋙ v) (𝟭 I)) (k : Aspheric J) :
    Aspheric I := by
  have := k.isIso
  refine SimplicialHomotopy.sat _ ⟨inv (ho (terminal.from (nerve J))) ≫ ho (nerveMap v), ?_, ?_⟩
  · rw [← terminal.comp_from (nerveMap u), ho_comp, assoc,
      IsIso.hom_inv_id_assoc, ← ho_comp, ← ho_id]
    exact ho_nerveMap_zigzag h
  · rw [assoc, ← ho_comp, terminal.comp_from, IsIso.inv_hom_id]

theorem zigzag {i : I} (h : Zigzag (𝟭 I) ((const I).obj i)) :
    Aspheric I := by
  let s : ⊤_ SmallSSet ⟶ nerve I :=
    ⟨fun _ => ↾fun _ => (const _).obj i, fun _ _ _ => rfl⟩
  refine SimplicialHomotopy.sat _ ⟨ho s, ?_, ?_⟩
  · rw [← ho_comp, ← ho_id]
    exact ho_nerveMap_zigzag h.symm
  · rw [← ho_comp, ← ho_id]
    exact congrArg ho (terminal.hom_ext ..)

theorem isTerminal {i : I} (h : IsTerminal i) : Aspheric I :=
  zigzag (i := i) (.of_hom ⟨h.from, fun _ _ _ => h.hom_ext _ _⟩)

theorem isInitial {i : I} (h : IsInitial i) : Aspheric I :=
  zigzag (i := i) (.symm (.of_hom ⟨h.to, fun _ _ _ => h.hom_ext _ _⟩))

theorem terminal (I : Type) [SmallCategory I] [HasTerminal I] : Aspheric I :=
  isTerminal terminalIsTerminal

theorem initial (I : Type) [SmallCategory I] [HasInitial I] : Aspheric I :=
  isInitial initialIsInitial

end Aspheric

section Connected
open SSet Simplicial Opposite MonoidalCategory OAI.AlgebraicTopology.SimplicialSet
variable {T : Type}

private theorem vert_cons (i : I) {f g : nerve I ⟶ nerve (Discrete T)}
    (h : SSet.Homotopy f g) :
    nerveEquiv (f.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)) = nerveEquiv
      (g.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)) := by
  rw [← h.h₀]
  conv_rhs => rw [← h.h₁]
  let x := nerveEquiv.symm i
  let e : (nerve I ⊗ Δ[1]).Edge (ι₀.app (Opposite.op ⦋0⦌) x) (ι₁.app (Opposite.op ⦋0⦌) x) :=
    Edge.mk ⟨(CategoryTheory.Functor.const _).obj i, stdSimplex.edge 1 0 1 (by decide)⟩
      (by refine Prod.ext rfl ?_; apply stdSimplex.ext; intro j; fin_cases j; rfl)
      (by refine Prod.ext rfl ?_; apply stdSimplex.ext; intro j; fin_cases j; rfl)
  exact Discrete.ext (Discrete.eq_of_hom (nerve.homEquiv (e.map h.h)))

private def vert_i (i : I) : HomotopyClasses (nerve I) (nerve (Discrete T)) → Discrete T :=
  Quot.lift (fun f => nerveEquiv (f.app (Opposite.op ⦋0⦌) (nerveEquiv.symm i)))
    (fun _ _ h => vert_cons i h.some)

private theorem const_of_aspheric (h : Aspheric I) (F : I ⥤ Discrete T) :
    ∃ t, ∀ i, t = F.obj i := by
  let : Unique ((⊤_ SmallSSet) _⦋0⦌) := Types.isTerminalEquivUnique _
    (terminalIsTerminal.isTerminalObj ((evaluation _ (Type)).obj (Opposite.op ⦋0⦌)) _)
  let : Groupoid (Discrete T) := Groupoid.ofIsGroupoid
  obtain ⟨a, ha⟩ := (h (nerve (Discrete T)) (Lifting.GroupoidNerve.kanComplex_nerve (Discrete T))).2
    (Quot.mk _ (nerveMap F))
  induction a using Quot.inductionOn with
  | _ f =>
    refine ⟨nerveEquiv (f.app (Opposite.op ⦋0⦌) default), fun i => ?_⟩
    rw [Subsingleton.elim (default : (⊤_ SmallSSet) _⦋0⦌)
      ((terminal.from (nerve I)).app _ (nerveEquiv.symm i))]
    exact congrArg (vert_i i) ha

theorem Aspheric.nonempty (h : Aspheric I) : Nonempty I := by
  by_contra he
  obtain ⟨t, -⟩ := const_of_aspheric h (T := Empty)
    ⟨fun i => (he ⟨i⟩).elim, fun {i} => (he ⟨i⟩).elim,
      fun i => (he ⟨i⟩).elim, fun {i} => (he ⟨i⟩).elim⟩
  exact t.as.elim

theorem Aspheric.connected (h : Aspheric I) : IsConnected I where
  is_nonempty := h.nonempty
  iso_constant F i := by
    obtain ⟨_, t⟩ := const_of_aspheric h F
    exact ⟨NatIso.ofComponents (fun j => eqToIso ((t j).symm.trans (t i)))
      (fun _ => Subsingleton.elim ..)⟩

end Connected

theorem HomotopyFinal.final {u : I ⥤ J} (h : HomotopyFinal u) : u.Final :=
  ⟨fun j => (h j).connected⟩

theorem HomotopyFinal.of_adjunction {u : I ⥤ J} {v : J ⥤ I} (h : v ⊣ u) : HomotopyFinal u :=
  fun j => .isInitial (mkInitialOfLeftAdjoint u h j)

theorem HomotopyInitial.of_adjunction {u : I ⥤ J} {v : J ⥤ I} (h : u ⊣ v) : HomotopyInitial u :=
  fun j => .isTerminal (mkTerminalOfRightAdjoint v h j)

theorem HomotopyFinal.right_adjoint (u : I ⥤ J) [u.IsRightAdjoint] : HomotopyFinal u :=
  .of_adjunction (.ofIsRightAdjoint u)

theorem HomotopyInitial.left_adjoint (u : I ⥤ J) [u.IsLeftAdjoint] : HomotopyInitial u :=
  .of_adjunction (.ofIsLeftAdjoint u)

theorem aspheric_iff_terminal {j : J} (t : IsTerminal j) :
    Aspheric I ↔ HomotopyFinal ((const I).obj j) := by
  have h (k : J) : Aspheric I ↔ Aspheric (StructuredArrow k ((const I).obj j)) := by
    let p := StructuredArrow.proj k ((const I).obj j)
    let s : I ⥤ StructuredArrow k ((const I).obj j) :=
      { obj := fun i => StructuredArrow.mk (Y := i) (t.from k)
        map := fun f => StructuredArrow.homMk f (t.hom_ext ..)
        map_id := fun _ => StructuredArrow.hom_ext _ _ rfl
        map_comp := fun _ _ => StructuredArrow.hom_ext _ _ rfl }
    have e : p ⋙ s ⟶ 𝟭 _ :=
      ⟨fun _ => StructuredArrow.homMk (𝟙 _) (t.hom_ext ..),
        fun _ _ f => StructuredArrow.hom_ext _ _
          ((comp_id f.right).trans (id_comp _).symm)⟩
    exact aspheric_iff (weakEq_nerveMap_zigzag s p (.refl _) (.of_hom e))
  exact ⟨fun g k => (h k).mp g, fun g => (h j).mpr (g j)⟩

theorem Aspheric.isCocone [Finality C] (h : Aspheric I) (x : C) :
    IsHocolim (𝟙 (Ho.of ((const I).obj x))) := by
  let t := terminalIsTerminal (C := Discrete Unit)
  have g := ((aspheric_iff_terminal t).mp h).preservesHocolim ((const _).obj x)
  have := g.cocone ((isHocolim_tip_iff t (𝟙 _)).mpr (by rw [HoAction.id]; infer_instance))
  rwa [HoAction.id] at this

theorem hoConst_bijective_iff_cocone (x : C) :
    (∀ y : C, Function.Bijective (fun f : DerivedHom x y => hoConst I f)) ↔
      IsHocolim (𝟙 (Ho.of ((const I).obj x))) := by
  refine ⟨fun h => .of_bijective (by simpa), fun h y => ⟨?_, ?_⟩⟩
  · exact fun _ _ e => h.ext (by simpa using! e)
  · intro f
    exact ⟨h.desc f, by simpa using h.fac f⟩

theorem hoConst_bijective_iff_cone (y : C) :
    (∀ x : C, Function.Bijective (fun f : DerivedHom x y => hoConst I f)) ↔
      IsHolim (𝟙 (Ho.of ((const I).obj y))) := by
  refine ⟨fun h => .of_bijective (by simpa), fun h x => ⟨?_, ?_⟩⟩
  · exact fun _ _ e => h.ext (by simpa using! e)
  · intro f
    exact ⟨h.lift f, by simpa using h.fac f⟩

theorem Aspheric.hoConst_bijective [Finality C] (h : Aspheric I) (x y : C) :
    Function.Bijective (fun f : DerivedHom x y => hoConst I f) :=
  (hoConst_bijective_iff_cocone x).mpr (h.isCocone x) y

theorem Aspheric.isCone [Finality C] (h : Aspheric I) (y : C) :
    IsHolim (𝟙 (Ho.of ((const I).obj y))) :=
  (hoConst_bijective_iff_cone y).mp (fun x => h.hoConst_bijective x y)

theorem PreservesHocolim.iff_bijective (u : I ⥤ J) (Y : J ⥤ C) :
    PreservesHocolim u Y ↔ ∀ x, Function.Bijective
      (fun p : DerivedHom Y ((const J).obj x) => res u p) := by
  unfold PreservesHocolim HocolimEquiv HocolimEquiv.pull
  simp only [id_comp]

theorem preservesHocolim_all_iff_ran (u : I ⥤ J) :
    (∀ Y : J ⥤ C, PreservesHocolim u Y) ↔ ∀ x : C,
      IsRan u (Y := (const J).obj x) (𝟙 (Ho.of (u ⋙ (const J).obj x))) := by
  simp only [PreservesHocolim.iff_bijective]
  constructor
  · intro h x
    exact .of_bijective (fun Y => by simpa using! h Y x)
  · intro h Y x
    refine ⟨fun _ _ e => (h x).ext (by simpa using! e), fun f => ?_⟩
    exact ⟨(h x).lift f, by simpa using (h x).fac f⟩

theorem preservesHocolim_all_iff_cone [PointwiseConservative C] [ExtendsRight C] (u : I ⥤ J) :
    (∀ Y : J ⥤ C, PreservesHocolim u Y) ↔ ∀ (x : C) (j : J),
      IsHolim (𝟙 (Ho.of ((const (StructuredArrow j u)).obj x))) := by
  rw [preservesHocolim_all_iff_ran]
  simp only [isRan_iff, rightAt, HoAction.id, comp_id]
  refine forall_congr' fun x => forall_congr' fun j => ?_
  rw [← ho_id]
  rfl

theorem PreservesHolim.iff_bijective (u : I ⥤ J) (Y : J ⥤ C) :
    PreservesHolim u Y ↔ ∀ x, Function.Bijective
      (fun p : DerivedHom ((const J).obj x) Y => res u p) := by
  unfold PreservesHolim HolimEquiv HolimEquiv.pull
  simp only [comp_id]

theorem preservesHolim_all_iff_lan (u : I ⥤ J) :
    (∀ Y : J ⥤ C, PreservesHolim u Y) ↔ ∀ x : C,
      IsLan u (Y := (const J).obj x) (𝟙 (Ho.of (u ⋙ (const J).obj x))) := by
  simp only [PreservesHolim.iff_bijective]
  constructor
  · intro h x
    exact .of_bijective (fun Y => by simpa using! h Y x)
  · intro h Y x
    refine ⟨fun _ _ e => (h x).ext (by simpa using! e), fun f => ?_⟩
    exact ⟨(h x).desc f, by simpa using (h x).fac f⟩

theorem preservesHolim_all_iff_cocone [PointwiseConservative C] [ExtendsLeft C] (u : I ⥤ J) :
    (∀ Y : J ⥤ C, PreservesHolim u Y) ↔ ∀ (x : C) (j : J),
      IsHocolim (𝟙 (Ho.of ((const (CostructuredArrow u j)).obj x))) := by
  rw [preservesHolim_all_iff_lan]
  simp only [isLan_iff, leftAt, HoAction.id, id_comp]
  refine forall_congr' fun x => forall_congr' fun j => ?_
  rw [← ho_id]
  rfl

theorem finality_of_hoConst [ExtendsRight C] [PointwiseConservative C]
    (h : ∀ {I : Type} [SmallCategory I], Aspheric I → ∀ x : C,
      IsHocolim (𝟙 (Ho.of ((const I).obj x)))) : Finality C where
  preservesHocolim {_ _} _ _ {u} hu :=
    (preservesHocolim_all_iff_cone u).mpr (fun x j =>
      (hoConst_bijective_iff_cone _).mp fun y =>
        (hoConst_bijective_iff_cocone _).mpr (h (hu j) y) x)

instance (priority := 100) [ExtendsLeft C] [PointwiseConservative C] [Finality C] :
    Initiality C where
  preservesHocolim {_ _} _ _ {u} hu :=
    (preservesHolim_all_iff_cocone u).mpr (fun x j => (hu j).isCocone x)

end

end OAI.CategoryTheory.DG
