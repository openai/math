import OAI.CategoryTheory.DG.ContractibleSections
import OAI.Geometry.Skein.CouponArray.PointedRows

/-!
A bisimplicial resolution by marked flags detects vanishing on an atomic grid.
-/

/-! ## Grid vanishing -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray Category Limits

lemma Resolution.uniqueSection [ElementsComparison.ElementTest]
    {A : OperationCategory} {X : ActionSystem A} {S : Resolution X} (g : S.IsResolution)
    {F : Element X ⥤ SmallSSet} (h : Element.InvertsPullbacks F)
    (l : ∀ k, ContractibleSections ((S.aug k).elementMap ⋙ F)) :
    ContractibleSections F := by
  apply (S.rightKan_forgetLevel g h).unique_iff.mp
  apply ContractibleSections.viaIncoming S.degree
  exact fun k => (atLevel_test (S := S) k F).unique_iff.mp (l k)

namespace LabeledGrids

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {H : Decoration} {X Y : ChargedArrays K}
variable {A B C : ArrayFamily} {P Q R : Topology.Prism}

theorem uniqueSection [ElementsComparison.ElementTest] (G : GridResolution X.toArraySystem)
    {F : LabeledElements σ H X ⥤ SmallSSet} (h : InvertsFullSelections F)
    (test : ∀ k (x : LabeledElements σ H (level G.aug k)),
      gridProperty (singleCell (G.form k)) x →
        WeakEq (terminal.from (F.obj ((((flags G.aug σ H).aug k).elementMap).obj x)))) :
    ContractibleSections F := by
  apply Resolution.uniqueSection (isResolution_flags σ H G.aug G.resolves) h.stable
  intro k
  exact (PreservesHolim.unique_iff (rightKan_singleCell (G.form k)
    (h.labelPreservingMap (LabelPreservingMap.via (G.aug.app k))))).mp
      (.of_terminal (fun x => test k _ x.property))

end LabeledGrids

/-! ## Evaluating limits at an object -/

variable {J K : Type} [SmallCategory J] [SmallCategory K]

def ComputesLimit (F : J ⥤ SmallSSet) (j : J) :=
  ∀ (A : SmallSSet) (p : DerivedHom ((const J).obj A) F), IsHolim p → IsIso (hoEval j p)

namespace ComputesLimit

variable {F : J ⥤ SmallSSet}

lemma first (F : J ⥤ SmallSSet) {j : J} (h : IsInitial j) : ComputesLimit F j :=
  fun _ p => (isHolim_root_iff h p).mp

lemma push {u : K ⥤ J} {k : K} (w : PreservesHolim u F)
    (h : ComputesLimit (u ⋙ F) k) : ComputesLimit F (u.obj k) := by
  intro A p hp
  rw [← hoEval_res]
  exact h _ _ (w.cone hp)

lemma slide {j j' : J} (e : j ⟶ j') (w : WeakEq (F.map e)) :
    ComputesLimit F j ↔ ComputesLimit F j' := by
  have := w.isIso
  unfold ComputesLimit
  refine forall_congr' fun _ => forall_congr' fun p =>
    imp_congr_right fun _ => ?_
  have v := hoEval_natural e p
  erw [const_obj_map, ho_id, id_comp] at v
  erw [← v]
  exact (isIso_comp_right_iff ..).symm

end ComputesLimit

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray Category Limits

local notation "Δo" => SimplexCategoryᵒᵖ

section
variable {X Y : SmallSSet}

def WeaklyContractible (X : SmallSSet) := WeakEq (terminal.from X)

lemma WeaklyContractible.final {X : SmallSSet} (h : IsTerminal X) :
    WeaklyContractible X := WeakEq.iso
  (h.uniqueUpToIso terminalIsTerminal).hom

lemma WeaklyContractible.out (hx : WeaklyContractible X) (hy : WeaklyContractible Y) (f : X ⟶ Y) :
    WeakEq f := by
  apply WeakEq.left hy |>.mp
  erw [terminal.comp_from]
  exact hx

lemma WeaklyContractible.back {f : X ⟶ Y} (w : WeakEq f) (h : WeaklyContractible Y) :
    WeaklyContractible X := by
  simpa only [terminal.comp_from] using! w.comp h

lemma we_of_bijective (f : X ⟶ Y) (b : ∀ n, Function.Bijective (f.app n)) : WeakEq f :=
  have : ∀ n, IsIso (f.app n) := fun n => (isIso_iff_bijective _).mpr (b n)
  have := NatIso.isIso_of_isIso_app f
  .iso f

def terminalSpace : SmallSSet := (const Δo).obj Unit

def isTerminal_terminalSpace : IsTerminal terminalSpace :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => ↾fun _ => (), fun _ _ _ => rfl⟩)
    (fun _ _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

variable {J : Type} {A : J → SmallSSet}

lemma product.null [Finite J] (h : ∀ j, WeaklyContractible (A j)) :
    WeaklyContractible (product A) := by
  let f := fun j => isTerminal_terminalSpace.from (A j)
  apply WeaklyContractible.back (product.we f (fun j => WeaklyContractible.out (h j)
        (.final isTerminal_terminalSpace) _))
  exact WeaklyContractible.back (we_of_bijective (isTerminal_terminalSpace.from _) (fun _ =>
    ⟨fun _ _ _ => funext fun _ => rfl, fun _ => ⟨fun _ => (), rfl⟩⟩)) (.final isTerminal_terminalSpace)

def coproduct (A : J → SmallSSet) : SmallSSet where
  obj n := Σ j, (A j).obj n
  map f := ↾fun x => ⟨x.1, (A x.1).map f x.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (@Sigma.mk J (fun j => (A j).obj n) x.1) ((A x.1).map_id_apply _ x.2)
  map_comp {_ _ n} _ _ := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (@Sigma.mk J (fun j => (A j).obj n) x.1) ((A x.1).map_comp_apply _ _ x.2)

namespace coproduct

def inc (A : J → SmallSSet) (j : J) : A j ⟶ coproduct A where
  app _ := ↾fun x => ⟨j, x⟩
  naturality _ _ _ := rfl

def desc (p : ∀ j, A j ⟶ X) : coproduct A ⟶ X where
  app n := ↾fun x => (p x.1).app n x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => (p x.1).naturality_apply _ x.2

def act {B : J → SmallSSet} (f : ∀ j, A j ⟶ B j) : coproduct A ⟶ coproduct B :=
  desc fun j => f j ≫ inc B j

def isColimit (A : J → SmallSSet) : IsColimit (Cofan.mk _ (inc A)) :=
  Cofan.IsColimit.mk _ (fun c => desc c.inj) (fun _ _ => rfl) (by
    intro c f h
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (h x.1) n) x.2)

lemma we {B : J → SmallSSet} (f : ∀ j, A j ⟶ B j) (hw : ∀ j, WeakEq (f j)) : WeakEq (act f) :=
  (SimplicialHomotopy.cocone_compare (SimplicialHomotopy.discrete_isHocolim (isColimit A))
      (Cofan.mk _ (inc B))
    (f := Discrete.natTrans (fun j => f j.as)) (fun _ => hw _) (act f) (fun _ => rfl)).mp
    (SimplicialHomotopy.discrete_isHocolim (isColimit B))

def center (A : J → SmallSSet) : coproduct A ⟶ (const Δo).obj J where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

lemma we_center (h : ∀ j, WeaklyContractible (A j)) : WeakEq (center A) := by
  let f := fun j => isTerminal_terminalSpace.from (A j)
  have w : WeakEq (center (fun _ : J => terminalSpace)) :=
    we_of_bijective _ (fun _ => ⟨by
      rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl, fun j => ⟨⟨j, ()⟩, rfl⟩⟩)
  exact (we f (fun j => WeaklyContractible.out (h j) (.final isTerminal_terminalSpace) _)).comp w

end coproduct

variable (p : X ⟶ (const Δo).obj J)

def fiberOverDiscrete (j : J) : SmallSSet where
  obj n := {x : X.obj n // p.app n x = j}
  map f := ↾fun x => ⟨X.map f x.val, (p.naturality_apply f _).trans x.property⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_id_apply _ x.val)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_comp_apply _ _ x.val)

lemma we_of_bloom (h : ∀ j, WeaklyContractible (fiberOverDiscrete p j)) : WeakEq p := by
  let f : coproduct (fiberOverDiscrete p) ⟶ X :=
    ⟨fun _ => ↾fun x => x.2.val, fun _ _ _ => rfl⟩
  apply (we_of_bijective f ?_).right.mp
  · have : f ≫ p = coproduct.center _ :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.property)
    rw [this]
    exact coproduct.we_center h
  · intro n
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ e
      cases e
      rfl
    · exact fun x => ⟨⟨_, x, rfl⟩, rfl⟩

end

namespace Resolution

variable {A : OperationCategory} {X : ActionSystem A} (S : Resolution X)
local notation "D" => Topology.Prism.simplexFunctor

def flags (a : A.Color) (P : Topology.Prism) : SmallSSet where
  obj k := (S.level k).State P a
  map f := ↾(S.face f).mapState
  map_id _ := ConcreteCategory.hom_ext _ _ S.id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (S.comp _ _)

def state (a : A.Color) (P : Topology.Prism) :
    S.flags a P ⟶ (const Δo).obj (X.State P a) where
  app k := ↾(S.aug k).mapState
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ (S.comm _)

def bisimplicial (a : A.Color) : Δo ⥤ SmallSSet where
  obj n := S.flags a ((Topology.Prism.simplexFunctor).obj n.unop)
  map f := ⟨fun k => ((S.level k).singular a).map f,
    fun _ _ g => ConcreteCategory.hom_ext _ _ (fun x => ((S.face g).natural _ _ x).symm)⟩
  map_id _ := NatTrans.ext (funext fun k => ((S.level k).singular a).map_id _)
  map_comp _ _ := NatTrans.ext (funext fun k => ((S.level k).singular a).map_comp _ _)

def bisimplicialAugmentation (a : A.Color) :
    S.bisimplicial a ⟶ X.singular a ⋙ const Δo where
  app n := S.state a ((Topology.Prism.simplexFunctor).obj n.unop)
  naturality _ _ _ := NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ ((S.aug k).natural _ _))

lemma good_of_bloom
    (h : ∀ a P x, WeaklyContractible (fiberOverDiscrete (S.state a P) x)) :
    S.IsResolution :=
  fun a => SimplicialHomotopy.diagonal_homotopical (show WeakEq
      (S.bisimplicialAugmentation a) from fun _ =>
    we_of_bloom _ (h a _))

end Resolution

namespace PointedRows
variable {K : Type} {I : FiniteIndex} (σ : I ↪ K) {X : ChargedArrays K} {b : ElementaryCoupons X}

lemma isResolution_flags (W : CouponGrid b) : (flags b W.aug σ).IsResolution := by
  apply Resolution.good_of_bloom
  intro d P x
  let v (i) := ArraySystem.lifts W.aug (x i).val
  let f : fiberOverDiscrete ((flags b W.aug σ).state d P) x ⟶ product v :=
    ⟨fun _ => ↾fun y i =>
      ⟨(y.val i).val, congrArg (fun z => (z i).val) y.property⟩, fun _ _ _ => rfl⟩
  apply WeaklyContractible.back (we_of_bijective f ?_)
  · apply product.null
    intro i
    obtain ⟨t, h⟩ := (x i).property
    change _ = (x i).val at h
    change WeaklyContractible (ArraySystem.lifts W.aug (x i).val)
    rw [← h]; exact W.contract _ _ _
  · intro n
    constructor
    · intro _ _ e
      exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun y => (y i).val) e))
    · intro y
      exact ⟨⟨fun i => ⟨(y i).val, by rw [(y i).property]; exact (x i).property⟩,
        funext fun i => Subtype.ext (y i).property⟩, rfl⟩

end PointedRows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

/-! To restrict to a full-markings subcategory, use a right Kan extension computed by exits. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG Limits
open CouponArray

section
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

structure OutgoingDiagram (I : Type) [SmallCategory I] (x : J) where
  diagram : I ⥤ J
  leg (i) : x ⟶ diagram.obj i
  comm {i j} (f : i ⟶ j) : leg i ≫ diagram.map f = leg j

variable {x y : J}

namespace OutgoingDiagram
variable (S : OutgoingDiagram I x)

def UniversalFactorization (f : x ⟶ y) :=
  ∃ i, ∃ p : S.diagram.obj i ⟶ y, S.leg i ≫ p = f ∧
    ∀ j (q : S.diagram.obj j ⟶ y), S.leg j ≫ q = f → ∃! g, S.diagram.map g ≫ p = q

def map (U : J ⥤ K) : OutgoingDiagram I (U.obj x) where
  diagram := S.diagram ⋙ U
  leg i := U.map (S.leg i)
  comm f := (U.map_comp ..).symm.trans (congrArg U.map (S.comm f))

lemma universalFactorization_lift (U : J ⥤ K) [U.Faithful] (f : x ⟶ y)
    (lift : ∀ i p, U.map (S.leg i) ≫ p = U.map f → ∃ g, U.map g = p)
    (h : (S.map U).UniversalFactorization (U.map f)) :
    S.UniversalFactorization f := by
  obtain ⟨i, p, w, v⟩ := h
  obtain ⟨r, rfl⟩ := lift i p w
  refine ⟨i, r, U.map_injective ((U.map_comp ..).trans w), ?_⟩
  intro j q e
  obtain ⟨g, c, u⟩ := v j (U.map q)
    ((U.map_comp ..).symm.trans (congrArg U.map e))
  exact ⟨g, U.map_injective ((U.map_comp ..).trans c),
    fun _ a => u _ ((U.map_comp ..).symm.trans (congrArg U.map a))⟩

def FactorsThrough (p : ObjectProperty J) := ∀ i, p (S.diagram.obj i)

variable {S} {p : ObjectProperty J}

def index (h : S.FactorsThrough p) : I ⥤ StructuredArrow x p.ι where
  obj i := StructuredArrow.mk (T := p.ι) (Y := (⟨_, h i⟩ : p.FullSubcategory)) (S.leg i)
  map f := StructuredArrow.homMk ⟨S.diagram.map f⟩ (S.comm f)
  map_id _ := StructuredArrow.hom_ext _ _ (p.hom_ext (S.diagram.map_id _))
  map_comp _ _ := StructuredArrow.hom_ext _ _ (p.hom_ext (S.diagram.map_comp _ _))

lemma rightKan_index (h : S.FactorsThrough p) (l : ∀ y, p y → ∀ f : x ⟶ y,
      S.UniversalFactorization f)
    (F : StructuredArrow x p.ι ⥤ SmallSSet) :
    PreservesHolim (index h) F := by
  apply PreservesHolim.by_counit
  intro a
  obtain ⟨i, r, w, v⟩ := l _ a.right.property a.hom
  refine ⟨i, StructuredArrow.homMk ⟨r⟩ w, ?_⟩
  intro j f
  obtain ⟨g, c, u⟩ := v j _ (StructuredArrow.w f)
  exact ⟨g, StructuredArrow.hom_ext _ _ (p.hom_ext c),
    fun _ e => u _ (congrArg (fun k => k.right.hom) e)⟩

end OutgoingDiagram

def IsRightKanAt (p : ObjectProperty J) (F : J ⥤ SmallSSet) (x : J) :=
  IsHolim (rightAt p.ι (Y := F) (𝟙 _) x)

lemma IsRightKanAt.isRightKan {p : ObjectProperty J} {F : J ⥤ SmallSSet}
    (h : ∀ x, IsRightKanAt p F x) : IsRightKan p F :=
  ((isRan_iff _ (Y := F) (𝟙 _)).mpr h).hocolimEquiv

end

section
variable {P : Topology.Prism} {A : ArrayFamily} {M R : Set A.Cells} {H : Decoration}
open Window

def isInitial_fullWindow (sub : R ⊆ M) : IsInitial (Window.all sub) :=
  IsInitial.ofUniqueHom (fun a => homOfLE a.hi) (fun _ _ => Subsingleton.elim ..)

lemma rightKan_generatorFamilies (F : Window H P M R ⥤ SmallSSet)
    (w : ∀ ⦃x y : Window H P M R⦄ (f : x ⟶ y), f.arrayMap.Exhaust → WeakEq (F.map f)) :
    PreservesHolim (bands H P M R) F := by
  apply PreservesHolim.by_unit
  intro x
  let k := (factor (x := x) x.foot le_rfl).some
  refine ⟨x.foot, k, w k (exhaust k (x.foot.domain H P).symm.subset), ?_⟩
  intro a f
  exact ⟨homOfLE (le_foot f), unique _ _, fun _ _ => Subsingleton.elim ..⟩

variable {J : Type} [SmallCategory J] {x : J}

lemma rightKan_at (S : OutgoingDiagram (Window H P M R) x) (sub : R ⊆ M)
    {p : ObjectProperty J} {F : J ⥤ SmallSSet}
    (h : S.FactorsThrough p)
    (l : ∀ y, p y → ∀ f : x ⟶ y, S.UniversalFactorization f)
    (w : ∀ ⦃a b : Window H P M R⦄ (f : a ⟶ b), f.arrayMap.Exhaust →
      WeakEq (F.map (S.diagram.map f)))
    (e : WeakEq (F.map (S.leg (bandOf H P (Window.all sub))))) :
    IsRightKanAt p F x := by
  let Y := StructuredArrow.proj x p.ι ⋙ p.ι ⋙ F
  have g : PreservesHolim (bands H P M R ⋙ OutgoingDiagram.index h) Y :=
    PreservesHolim.trans (rightKan_generatorFamilies _ w) (OutgoingDiagram.rightKan_index h l _)
  apply g.cone_iff _ |>.mp
  rw [isHolim_root_iff (isInitial_fullWindow sub)]
  erw [hoEval_res, hoEval_rightAt, HoAction.id, comp_id]
  exact e.isIso

end

variable {v : ArrayAction} {H : Decoration}

def windowDiagram (x : MarkedArrays v H) (M R : Set x.Cells) :
    OutgoingDiagram (Window H x.prism M R) x where
  diagram := {
    obj := fun a => x.push a.arrayMap
    map := fun {a b} f => (x.send _ a.linear).lift (x.keeps_send _ _) (x.send _ b.linear)
      (𝟙 _) _ f.linear rfl f.comm
    map_id := fun _ => MarkedArrays.Hom.ext rfl rfl
    map_comp := fun _ _ => MarkedArrays.Hom.ext rfl rfl
  }
  leg a := x.send _ a.linear
  comm f := MarkedArrays.Hom.ext rfl f.comm

lemma deck_leads {x y : MarkedArrays v H} {M R : Set x.Cells}
    (f : x ⟶ y)
    (lo : R ⊆ f.arrayMap.domain) (hi : f.arrayMap.domain ⊆ M) :
    (windowDiagram x M R).UniversalFactorization f := by
  obtain ⟨a, g, l, w, u⟩ := Window.trim f.base _ f.linear lo hi
  refine ⟨a, (x.send _ a.linear).lift (x.keeps_send _ _) f _ _ l rfl w, MarkedArrays.Hom.ext rfl w,
      ?_⟩
  intro b q eq
  have r : q.base = f.base := congrArg (fun t => t.base) eq
  obtain ⟨k, c, n⟩ := u b q.arrayMap (by
    rw [← r]
    exact congrArg (fun t => t.arrayMap) eq)
  exact ⟨k, MarkedArrays.Hom.ext r.symm c, fun _ e => n _ (congrArg (fun t => t.arrayMap) e)⟩

namespace product
variable {I J : Type} {A : I → SmallSSet} {X : SmallSSet}

lemma lift_we [Finite I] (p : ∀ i, X ⟶ A i) :
    WeakEq (lift p) ↔ WeakEq (Pi.lift p) := by
  rw [← SimplicialHomotopy.finite_fan_iff]
  exact (SimplicialHomotopy.cone_compare (Fan.mk X p) (SimplicialHomotopy.finite_isHolim
        (product.isLimit A))
    (.id _) (lift p) (fun _ => (comp_id _).symm)).symm

def reindex (A : I → SmallSSet) (u : J → I) : product A ⟶ product (A ∘ u) :=
  lift fun j => proj A (u j)

lemma reindex_we (A : I → SmallSSet) (u : J → I) (h : Function.Bijective u) :
    WeakEq (reindex A u) := by
  apply we_of_bijective
  intro n
  exact (Equiv.piCongrLeft (fun i => (A i).obj n) (Equiv.ofBijective u h)).symm.bijective

end product

def cellFactors (F : MarkedArrays v H ⥤ SmallSSet) (x : MarkedArrays v H) : x.M → SmallSSet :=
  fun i => F.obj (x.cell i)

def cellComparison (F : MarkedArrays v H ⥤ SmallSSet) (x : MarkedArrays v H) :
    F.obj x ⟶ product (cellFactors F x) :=
  product.lift (fun i : x.M => F.map (x.pick i))

structure SatisfiesProductCondition (F : MarkedArrays v H ⥤ SmallSSet) : Prop where
  inverts_pullbacks (x : MarkedArrays v H) {P} (r : P ⟶ x.prism) : WeakEq (F.map (x.step r))
  cellComparison_equivalence (x : MarkedArrays v H) : WeakEq (cellComparison F x)

def allCellsMarked (v : ArrayAction) (H : Decoration) : ObjectProperty (MarkedArrays v H) :=
  fun x => ∀ i, i ∈ x.M

variable {F : MarkedArrays v H ⥤ SmallSSet}

lemma SatisfiesProductCondition.null (h : SatisfiesProductCondition F) (x : MarkedArrays v H)
    (w : ∀ i, WeaklyContractible (cellFactors F x i)) : WeaklyContractible (F.obj x) :=
  .back (h.cellComparison_equivalence x) (product.null w)

variable {x y : MarkedArrays v H}

lemma SatisfiesProductCondition.cell (h : SatisfiesProductCondition F) (f : x ⟶ y)
    (s : f.arrayMap.Select) (k : f.Keeps)
    {i j} (p : f.arrayMap.hit i j) :
    ∃ g : x.cell i ⟶ y.cell j, WeakEq (F.map g) ∧ x.pick i ≫ g = f ≫ y.pick j := by
  let u := (x.cell i).step f.base
  let a := x.pick i ≫ u
  let b := f ≫ y.pick j
  have ka : a.Keeps := .comp (x.keeps_send _ _) ((x.cell i).keeps_step _)
  have kb : b.Keeps := k.comp (y.keeps_send _ _)
  have eq : a.arrayMap = b.arrayMap :=
    (ArrayMap.seq_id _).trans (s.cell p).symm
  let r := a.lift ka b (𝟙 _) (.id ..) .id rfl ((ArrayMap.seq_id _).trans eq)
  let t := b.lift kb a (𝟙 _) (.id ..) .id rfl ((ArrayMap.seq_id _).trans eq.symm)
  have : IsIso r :=
    ⟨t, MarkedArrays.Hom.ext rfl (ArrayMap.seq_id _), MarkedArrays.Hom.ext rfl (ArrayMap.seq_id _)⟩
  refine ⟨u ≫ r, by rw [F.map_comp]; exact (h.inverts_pullbacks _ _).comp (.iso _), ?_⟩
  rw [← assoc]
  exact MarkedArrays.Hom.ext rfl ((ArrayMap.seq_id _).trans eq)

lemma SatisfiesProductCondition.sees (h : SatisfiesProductCondition F) (f : x ⟶ y)
    (s : f.arrayMap.Select) (k : f.Keeps)
    (all : x.M ⊆ f.arrayMap.domain) :
    WeakEq (F.map f) := by
  choose i hi ui using fun j : y.M => s.left j
  let u (j : y.M) : x.M := ⟨i j, f.locked (hi j) j.property⟩
  have bij : Function.Bijective u := by
    constructor
    · intro j j' e
      have a : i j = i j' := congrArg Subtype.val e
      exact Subtype.ext (f.linear (a ▸ hi j) (hi j'))
    · intro l
      obtain ⟨j, p⟩ := all l.property
      have b : j ∈ y.M := k j fun _ q => (s.left j).unique p q ▸ l.property
      exact ⟨⟨j, b⟩, Subtype.ext (ui ⟨j, b⟩ _ p).symm⟩
  choose g w r using fun j => h.cell f s k (hi j)
  let z := fun j => show ((cellFactors F x) ∘ u) j ⟶ cellFactors F y j from F.map (g j)
  apply (h.cellComparison_equivalence y).left.mp
  have eq :
      F.map f ≫ cellComparison F y = cellComparison F x ≫ product.reindex _ u ≫ product.act z := by
    ext n a
    refine funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app
      (show F.map f ≫ F.map (y.pick j) = F.map (x.pick (i j)) ≫ F.map (g j) from ?_) n) a
    rw [← F.map_comp, ← F.map_comp, r]
  rw [eq]
  exact (h.cellComparison_equivalence x).comp ((product.reindex_we _ u bij).comp (product.we z w))

lemma SatisfiesProductCondition.whole (h : SatisfiesProductCondition F) :
    IsRightKan (allCellsMarked v H) F := by
  apply IsRightKanAt.isRightKan
  intro x
  apply rightKan_at (windowDiagram x x.M ∅) (Set.empty_subset _)
  · intro a j i p
    exact a.hi ⟨j, p⟩
  · intro y hy f
    refine deck_leads f (Set.empty_subset _) ?_
    rintro _ ⟨j, p⟩
    exact f.locked p (hy j)
  · intro a b f e
    have k : MarkedArrays.Hom.Keeps ((windowDiagram x x.M ∅).diagram.map f) :=
      fun j _ i p => b.hi ⟨j, p⟩
    exact h.sees _ f.select k (fun i _ => e i)
  · let a := Window.all (Set.empty_subset x.M)
    exact h.sees _ (Window.bandOf H x.prism a).select (x.keeps_send _ _)
      (a.domain H x.prism).symm.subset

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FreeCoupon
open _root_.CategoryTheory Functor OAI.CategoryTheory.DG Limits
open CouponArray

namespace LabeledGrids

variable {A : ArrayFamily} {P : Topology.Prism}

def withoutLabels (X : ArraySystem) : ChargedArrays Empty where
  toArraySystem := X
  charge _ _ := 0
  charge_pull _ _ := rfl
  charge_act _ _ _ := (Finset.sum_const_zero).symm

abbrev nil : FiniteIndex := .fin 0

lemma impossible (i : nil) : False := Fin.elim0 i

def emptyLabels : nil ↪ Empty :=
  ⟨fun i => (impossible i).elim, fun {i} => (impossible i).elim⟩

abbrev UnlabeledElements (X : ArraySystem) (H : Decoration) :=
  LabeledElements emptyLabels H (withoutLabels X)

variable {X : ArraySystem}

def unit (H : Decoration) (x : X.Arrays P A) : UnlabeledElements X H :=
  ⟨P, ⟨A, fun i => (impossible i).elim⟩,
    ⟨x, fun _ => 1, ⟨by
      have : IsEmpty nil := ⟨impossible⟩
      simp [inputLabels, cellLabels, withoutLabels],
     fun i => (impossible i).elim⟩⟩⟩

def toUnlabeled {H : Decoration} (x y : UnlabeledElements X H)
    (r : y.prism ⟶ x.prism) (w : ArrayMap H y.prism x.color.shapes y.color.shapes) (l : w.Linear)
    (e : X.mapArrays w (X.pullArrays r x.state.grids) = y.state.grids) : x ⟶ y :=
  ⟨r, ⟨w, l, fun i => (impossible i).elim⟩,
    LabeledFamily.ext e (funext fun i => (impossible i).elim)⟩

end LabeledGrids

namespace Atomic
open ArrayFamily SpatialAlgebra

variable {v : ArrayAction} {H : Decoration}
variable {A B : ArrayFamily} {P Q : Topology.Prism}

def grid (v : ArrayAction) (x : LayoutFamily P A) (n : x.Cast H) : v.labeledLayouts.Arrays P A :=
  fun j => ⟨x j, fun i => (Decoration.forgetDecoration H).objectFamily (n ⟨j, i⟩)⟩

lemma pullArrays_grid (v : ArrayAction) (x : LayoutFamily P A) (n : x.Cast H) (r : Q ⟶ P) :
    v.labeledLayouts.pullArrays r (grid v x n) =
      grid v (x.pull r) (H := H) (fun i => (n i).pull r) := rfl

lemma mapArrays_grid {f : ArrayMap H P A B} {x y} (a : v.ActsOn f x y) (n : x.Cast H) :
    v.labeledLayouts.mapArrays f (grid v x n) = grid v y (v.actOnLabels a n) :=
  funext fun j => v.actOnLayout_eq _ _ (a.atBar j)

def layout (x : v.labeledLayouts.Arrays P A) : LayoutFamily P A :=
  fun j => (x j).layout

def cast (H : Decoration) (x : v.labeledLayouts.Arrays P A) : (layout x).Cast H :=
  fun i => (Decoration.forgetDecoration H).objectFamily.symm ((x i.1).cast i.2)

def markedArray (v : ArrayAction) (H : Decoration) (x : v.labeledLayouts.Arrays P A) :
    MarkedArrays v H :=
  ⟨P, A, layout x, .univ, fun i _ => cast H x i⟩

lemma grid_injective (v : ArrayAction) (x : LayoutFamily P A) :
    Function.Injective (grid (H := H) v x) := by
  intro n m e
  funext i
  apply (Decoration.forgetDecoration H).objectFamily.injective
  have k := congrFun e i.1
  dsimp [grid] at k
  injection k with z h
  exact congrFun h i.2

lemma fits (x : v.labeledLayouts.Arrays P A) (n : (layout x).Cast H) :
    (markedArray v H x).Fits n ↔ grid v _ n = x := by
  rw [show grid v _ n = x ↔ grid v _ n = grid v (layout x) (cast H x) from Iff.rfl,
    (grid_injective _ _).eq_iff]
  exact ⟨fun h => funext fun i => h i trivial,
    fun e => fun i _ => congrFun e i⟩

def action {x : v.labeledLayouts.Arrays P A} {y : v.labeledLayouts.Arrays Q B}
    (r : Q ⟶ P) (f : ArrayMap H Q A B) (l : f.Linear)
    (e : v.labeledLayouts.mapArrays f (v.labeledLayouts.pullArrays r x) = y) : markedArray v H x ⟶
      markedArray v H y where
  base := r
  arrayMap := f
  linear := l
  actsOn := congrArg layout e
  locked _ _ _ _ := trivial
  fits := by
    intro n h
    apply (fits y _).mpr
    erw [← mapArrays_grid, ← pullArrays_grid, (fits x _).mp h, e]

lemma map_pull_grids {x : v.labeledLayouts.Arrays P A} {y : v.labeledLayouts.Arrays Q B}
    (f : markedArray v H x ⟶ markedArray v H y) :
    v.labeledLayouts.mapArrays f.arrayMap (v.labeledLayouts.pullArrays f.base x) = y := by
  have e := (fits y _).mp (f.fits ((fits x (cast H x)).mpr rfl))
  rw [← mapArrays_grid, ← pullArrays_grid] at e
  exact e

def represent (v : ArrayAction) (H : Decoration) :
    LabeledGrids.UnlabeledElements v.labeledLayouts H ⥤ MarkedArrays v H where
  obj x := markedArray v H x.state.grids
  map f := action _ _ f.operation.linear (LabeledGrids.map_pull_grids f)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma packed (x : MarkedArrays v H) (h : allCellsMarked v H x) :
    markedArray v H (grid v x.layoutFamily x.fill) = x := by
  rcases x with ⟨P, A, c, M, n⟩
  have univ : M = Set.univ := Set.eq_univ_iff_forall.mpr h
  subst M
  refine congrArg (MarkedArrays.mk P A c Set.univ) (funext fun i => funext fun p => ?_)
  exact MarkedArrays.fits _ i p

variable {F : MarkedArrays v H ⥤ SmallSSet}

lemma rightKan_represent (d : SatisfiesProductCondition F) : PreservesHolim (represent v H) F := by
  refine d.whole.via _ (fun _ _ => trivial) ?_
  have s (x : MarkedArrays v H) (h : allCellsMarked v H x) : ∃ a, (represent v H).obj a = x :=
    ⟨LabeledGrids.unit H (grid v x.layoutFamily x.fill), packed x h⟩
  intro x h
  obtain ⟨a, rfl⟩ := s x h
  refine ⟨a, 𝟙 _, WeakEq.iso _, ?_⟩
  intro b f
  refine ⟨LabeledGrids.toUnlabeled a b _ _ f.linear (map_pull_grids f), Category.id_comp _, ?_⟩
  intro g e
  rw [Category.id_comp] at e
  exact LabeledGrids.arrow_ext (congrArg (fun r => r.base) e) (congrArg (fun r => r.arrayMap) e)

lemma complete (d : SatisfiesProductCondition F) :
    LabeledGrids.InvertsFullSelections (represent v H ⋙ F) :=
  fun _ _ f s e =>
    d.sees ((represent v H).map f) s (fun _ _ => trivial) (fun i _ => e i)

lemma cell_null (d : SatisfiesProductCondition F) (x : v.labeledLayouts.Arrays P A) (i : A.Cells)
    (n : WeaklyContractible (F.obj (markedArray v H (v.labeledLayouts.mapArrays
            (.cell H P i) x)))) :
    WeaklyContractible (F.obj ((markedArray v H x).cell i)) := by
  let f := action (x := x) (𝟙 P) (.cell H P i) (ArrayMap.linear_cell i) rfl
  let g := ((markedArray v H x).pick i).lift ((markedArray v H x).keeps_send _ _) f
    (𝟙 P) (.id ..) .id rfl (ArrayMap.seq_id _)
  exact WeaklyContractible.back (d.sees g .id (fun _ _ => trivial) (fun j _ =>
    ⟨j, (ArrayMap.id_hit ..).mpr rfl⟩)) n

lemma generatingRow_act_cell {X : ArraySystem} (G : GridSplitting X) {a : ArrayIdx}
    (x : X.atP P a) (s : (singleCell G).holds x) (i : Cell a) :
    G.GeneratingRow (X.act (.cell _ _ i) x) := by
  obtain rfl := dim_last G s
  have e : (Bar.cell (Disk P) (Height P) i) = .id .. :=
    Bar.ext (Bar.inert_cell i).1.end_one (Bar.inert_cell i).2.end_eq
  rw [e, X.act_id]
  exact IsGeneratingRow.spec G s.1

lemma detect {p : Atom} (g : AtomicGrid v p) (d : SatisfiesProductCondition F)
    (h : ∀ t : LabeledLayout Topology.Prism.unit (1, 1), p.test _ (t.cast unitCell) →
      WeaklyContractible (F.obj (MarkedArrays.full v H t)))
    (k : SimplexCategoryᵒᵖ) (t : (g.F.obj k).atP P (1, 1))
    (hgen : (g.form k).GeneratingRow t) :
    WeaklyContractible (F.obj (MarkedArrays.full v H ((g.aug.app k).on t))) := by
  let r := Topology.Prism.const Topology.Prism.unit P.point
  apply WeaklyContractible.back (d.inverts_pullbacks _ r)
  change WeaklyContractible (F.obj (MarkedArrays.full v H (v.labeledLayouts.pull r
          ((g.aug.app k).on t))))
  erw [← (g.aug.app k).pull]
  exact h _ (g.atom k _ ((g.form k).generatingRow_pull r _ hgen))

lemma uniqueSection [ElementsComparison.ElementTest] {p : Atom} (g : AtomicGrid v p)
    (d : SatisfiesProductCondition F)
    (h : ∀ t : LabeledLayout Topology.Prism.unit (1, 1), p.test _ (t.cast unitCell) →
      WeaklyContractible (F.obj (MarkedArrays.full v H t))) :
    ContractibleSections F := by
  apply (rightKan_represent d).unique_iff.mp
  apply LabeledGrids.uniqueSection g.toGridResolution (complete d)
  intro k x s
  change WeaklyContractible (F.obj (markedArray v H ((g.aug.app k).maps x.state.grids)))
  apply d.null
  rintro ⟨⟨i, j⟩, _⟩
  apply cell_null d
  change WeaklyContractible (F.obj (MarkedArrays.full v H
    (v.labeledLayouts.act (.cell _ _ j) ((g.aug.app k).on (x.state.grids i)))))
  erw [← (g.aug.app k).act]
  exact detect g d h k _ (generatingRow_act_cell _ _ (s i) _)

end Atomic
end FreeCoupon

open _root_.CategoryTheory OAI.CategoryTheory.DG FreeCoupon

theorem AtomicGrid.vanishing [ElementsComparison.ElementTest] {v : ArrayAction} {A : Atom}
    (g : AtomicGrid v A) (H : Decoration) :
    MarkedArrays.Vanishing v H A :=
  fun _ s c h _ _ hp => (ContractibleSections.iff hp).mp (Atomic.uniqueSection g
    ⟨fun x _ r => s x _ r, fun x => (product.lift_we _).mpr (c x)⟩ h)

end

end OAI.Geometry.Skein.CouponArray
