import OAI.CategoryTheory.DG.ElementsDescent
import OAI.Geometry.Skein.CouponArray.GeometricResolution
import OAI.Geometry.Skein.CouponArray.OrderedSubstitutions

/-!
The generator calculation gives the universal property of the coupon diagram and extends prescribed
markings.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray Category Limits

namespace IntervalPlacement
open LittleDisks FramedFamily

private def all (t : ℝ) : LittleDisk ℝ :=
  ⟨⟨0,(1+t^2)⁻¹,by positivity⟩,by
    change ‖(0:ℝ)‖ + _ ≤ _
    rw [norm_zero, zero_add]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))⟩

private lemma all_ok :
    (LittleDisk.plot ℝ).Admissible Topology.Prism.interval.cell all := by
  intro x _
  constructor
  · exact (smoothAt_const _).smoothGermWithin
  · apply SmoothAt.smoothGermWithin
    have : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1+t^2)⁻¹) :=
      (contDiff_const.add (contDiff_id.pow 2)).inv (fun t => by positivity)
    exact (smoothAt_self_iff _ _ _ _).mpr (Filter.Eventually.of_forall fun _ => this.contDiffAt)

def path : Height Topology.Prism.interval :=
  ⟨_,all_ok.isPlot⟩

lemma path_zero (P : Topology.Prism) : path.pull (Topology.Prism.const P 0) = 1 :=
  PlacementFamily.ext (fun _ => LittleDisk.ext (Homothety.ext rfl (by change (1+(0:ℝ)^2)⁻¹ = 1; norm_num)))

lemma path_one (P : Topology.Prism) : path.pull (Topology.Prism.const P 1) = (Inner.middle P).val :=
  PlacementFamily.ext (fun _ => LittleDisk.ext (Homothety.ext rfl (by change (1+(1:ℝ)^2)⁻¹ = 1/2; norm_num)))

def full : SmallSSet where
  obj n := Height (Topology.Prism.simplexFunctor.obj n.unop)
  map f := ↾fun x => x.pull (Topology.Prism.simplexFunctor.map f.unop)
  map_id _ := by rw [unop_id, Topology.Prism.simplexFunctor.map_id]; rfl
  map_comp _ _ := by rw [unop_comp, Topology.Prism.simplexFunctor.map_comp]; rfl

def inner : SmallSSet where
  obj n := Inner (Topology.Prism.simplexFunctor.obj n.unop)
  map f := ↾fun x => x.pull (Topology.Prism.simplexFunctor.map f.unop)
  map_id _ := by rw [unop_id, Topology.Prism.simplexFunctor.map_id]; rfl
  map_comp _ _ := by rw [unop_comp, Topology.Prism.simplexFunctor.map_comp]; rfl

def mid : full ⟶ inner where
  app _ := ↾fun x => Inner.act x (Inner.middle _)
  naturality _ _ _ := rfl

def inc : inner ⟶ full where
  app _ := ↾fun x => x.val
  naturality _ _ _ := rfl

lemma strict_mul {P : Topology.Prism} (x : Inner P) (y : Height P) : strict (x.val * y) :=
  fun t => ⟨(x.property t).1.trans_le (LittleDisk.nest_lo _ _),
    (LittleDisk.nest_hi _ _).trans_lt (x.property t).2⟩

open OAI.CategoryTheory.DG.SimplicialHomotopy SSet MonoidalCategory Simplicial OAI.CategoryTheory.DG.PrismTest

private def move : full ⊗ Δ[1] ⟶ full where
  app _ := ↾fun x => (show Height _ from x.1) * path.pull (timeCoordinate x.2)
  naturality m n f := by
    ext x
    change _ * path.pull (timeCoordinate ((Δ[1] : SmallSSet).map f x.2)) = _
    rw [timeCoordinate_natural]; rfl

private def moveIn : inner ⊗ Δ[1] ⟶ inner where
  app _ := ↾fun x => ⟨_,strict_mul x.1 (path.pull (timeCoordinate x.2))⟩
  naturality m n f := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change _ * path.pull (timeCoordinate ((Δ[1] : SmallSSet).map f x.2)) = _
    rw [timeCoordinate_natural]; rfl)

lemma we_mid : WeakEq mid := by
  refine sat _ ⟨ho inc,?_,?_⟩ <;> rw [← ho_comp, ← ho_id] <;> symm
  · refine ho_homotopy (homotopy move ?_ ?_)
    · ext n x
      change (show Height _ from x) * path.pull _ = x
      erw [timeCoordinate_zero x,path_zero,mul_one]
    · ext n x
      change (show Height _ from x) * path.pull _ = _
      erw [timeCoordinate_one x,path_one]
      rfl
  · refine ho_homotopy (homotopy moveIn ?_ ?_)
    · ext n x
      apply Subtype.ext
      change x.val * path.pull _ = x.val
      erw [timeCoordinate_zero x,path_zero,mul_one]
    · ext n x
      apply Subtype.ext
      change x.val * path.pull _ = _
      erw [timeCoordinate_one x,path_one]
      rfl

end IntervalPlacement

namespace Representable

variable {A : OperationCategory} {X : ActionSystem A}

def actionSystem (a : A.Color) : ActionSystem A where
  State P b := A.Op P a b
  act r f x := A.seq (A.pull r x) f
  unit x := by rw [A.id_pull, A.seq_id]
  assoc _ _ _ _ _ := by rw [A.pull_seq, A.pull_pull, A.seq_seq]

def identityElement (a : A.Color) : Element (actionSystem a) := ⟨Topology.Prism.unit,a,A.id _ _⟩

def initial (a : A.Color) : IsInitial (identityElement a) := by
  have e (y : Element (actionSystem a)) (r : y.prism ⟶ Topology.Prism.unit) (f : A.Op y.prism a y.color) :
      (actionSystem a).act r f (identityElement a).state = f := by
    change A.seq (A.pull _ (A.id ..)) _ = _
    rw [A.pull_id, A.id_seq]
  exact IsInitial.ofUniqueHom (fun y => ⟨terminalMap _, y.state, e y _ _⟩)
    (fun y f => Element.ext (terminalMap_eq _) ((e y _ _).symm.trans f.act_eq))

variable {a : A.Color}

def evaluate (x : X.State Topology.Prism.unit a) : ActionMap A.ident (actionSystem a) X where
  mapState f := X.act (terminalMap _) f x
  natural r f y := (X.assoc (terminalMap _) r y f x).symm

lemma computesLimit [ElementsComparison.ElementTest] (x : X.State Topology.Prism.unit a)
    (w : ∀ c, WeakEq ((evaluate x).singular c))
    {F : Element X ⥤ SmallSSet} (h : Element.InvertsPullbacks F) :
    ComputesLimit F ⟨Topology.Prism.unit,a,x⟩ := by
  have e : (evaluate x).elementMap.obj (identityElement a) = ⟨Topology.Prism.unit,a,x⟩ :=
    congrArg (Element.mk _ _) (by
      change X.act (terminalMap Topology.Prism.unit) (A.id ..) x = _
      rw [← terminalMap_eq (𝟙 _), X.unit])
  rw [← e]
  exact ComputesLimit.push ((evaluate x).rightKan_elementMap w h) (ComputesLimit.first _ (initial a))

end Representable

namespace PointedRows
variable {K : Type} {I : FiniteIndex} {X : ChargedArrays K}
variable {P : Topology.Prism}

def step (y : PointedRow) (v : Vertex y.length) : Vertex 1 :=
  if v ≤ y.marked.castSucc then 0 else 1

local macro "bounds" : tactic => `(tactic|
    (simp only [Vertex, Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_succ, Fin.val_castSucc] at * <;> omega))

def markedVerticalBar (y : PointedRow) (t : Height P) : VerticalBar (Height P) 1 y.length where
  hit _ j := y.marked = j
  right_unique a b := a.symm.trans b
  put _ := t
  vertex := step y
  mono := by
    intro i j h
    unfold step
    split_ifs <;> bounds
  span i j := by
    show y.marked = j ↔ _
    unfold Over step
    split_ifs <;> bounds
  ordered_placements _ _ h := (h.ne (Subsingleton.elim ..)).elim

def lift (y : PointedRow) (t : Height P) : RowMap P start y := ⟨markedVerticalBar y t,rfl⟩

lemma vertex_step {y : PointedRow} (f : VerticalBar (Height P) 1 y.length) (h : f.hit 0 y.marked) :
    f.vertex = step y := by
  obtain ⟨l,r⟩ := (f.span ..).mp h
  funext v
  unfold step
  split
  · rename_i h
    have := f.mono h
    bounds
  · have := f.mono (show y.marked.succ ≤ v by bounds)
    bounds

lemma elift {y : PointedRow} (f : RowMap P start y) :
    lift y (f.heightMap.put f.hit) = f := by
  refine RowMap.ext (VerticalBar.ext (Incidence.ext ?_ ?_) (vertex_step f.heightMap f.hit).symm)
  · intro i j
    obtain rfl : i = start.marked := @Subsingleton.elim (Fin 1) _ ..
    exact ⟨fun h => (show y.marked = j from h) ▸ f.hit,f.heightMap.right_unique f.hit⟩
  · intro i j h _
    obtain rfl : i = start.marked := @Subsingleton.elim (Fin 1) _ ..
    change y.marked = j at h
    subst j
    rfl

def heads (I : FiniteIndex) : (operationCategory I).Color := fun _ => start

def cast (d : (operationCategory I).Color) :
    product (fun _ : I => IntervalPlacement.full) ⟶ (Representable.actionSystem (heads I)).singular d where
  app _ := ↾fun t i => lift (d i) (t i)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t =>
    ((operationCategory I).seq_id ((operationCategory I).pull (Topology.Prism.simplexFunctor.map f.unop)
      (show (operationCategory I).Op _ (heads I) d from fun i => lift (d i) (t i)))).symm

lemma we_cast (d : (operationCategory I).Color) : WeakEq (cast d) :=
  we_of_bijective _ (fun _ =>
    Function.bijective_iff_has_inverse.mpr
      ⟨fun f i => (f i).heightMap.put (f i).hit, fun _ => rfl, fun f => funext fun i => elift (f i)⟩)

variable (σ : I ↪ K) (b : ElementaryCoupons X)

def generatorMap (d : (operationCategory I).Color) :
    product (fun _ : I => IntervalPlacement.inner) ⟶ (actionSystem b (𝟙 _) σ).singular d where
  app _ := ↾fun t i => ⟨b.elementaryCoupon (σ i) (d i).marked (t i),_,rfl⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    funext fun _ => Subtype.ext ((X.act_id _).trans (b.pull _ _ _ _)).symm

lemma we_generatorMap (d : (operationCategory I).Color) : WeakEq (generatorMap σ b d) := by
  apply we_of_bijective
  intro n
  constructor
  · exact fun _ _ e => funext fun i => b.unique _ _ _ _ (congrArg (fun x => (x i).val) e)
  · intro x
    choose t h using fun i => (x i).property
    exact ⟨t,funext fun i => Subtype.ext (h i)⟩

def generatorFamily : (actionSystem b (𝟙 _) σ).State Topology.Prism.unit (heads I) :=
  fun i => ⟨b.elementaryCoupon (σ i) start.marked (Inner.middle _),_,rfl⟩

lemma shoot (d : (operationCategory I).Color) :
    WeakEq ((Representable.evaluate (generatorFamily σ b)).singular d) := by
  apply (we_cast d).right.mp
  suffices cast d ≫ _ = product.act (fun _ => IntervalPlacement.mid) ≫ generatorMap σ b d by
    rw [this]
    exact (product.we _ (fun _ => IntervalPlacement.we_mid)).comp (we_generatorMap σ b d)
  ext n t
  refine funext fun i => Subtype.ext ?_
  let f := lift (d i) (t i)
  change X.act f.bar (X.pull _ (b.elementaryCoupon ..)) = _
  rw [b.pull]
  exact b.rows f.heightMap _ _ _ _ f.hit

def generatorElement : ElementOp b (𝟙 _) σ := ⟨Topology.Prism.unit,heads I,generatorFamily σ b⟩

end PointedRows

namespace LabeledGrids

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {X : ChargedArrays K} {H : Decoration}

def center (σ : I ↪ K) (H : Decoration) (b : ElementaryCoupons X) : LabeledElements σ H X :=
  (PointedRows.compare b (𝟙 _) σ H).elementMap.obj (PointedRows.generatorElement σ b)

theorem generator_computesLimit [ElementsComparison.ElementTest] {b : ElementaryCoupons X} (W : CouponGrid b)
    {F : LabeledElements σ H X ⥤ SmallSSet} (h : InvertsSelections F) :
    ComputesLimit F (center σ H b) :=
  .push ((PointedRows.compareFlags b W.aug σ H).rightKan_map (PointedRows.isResolution_flags σ W)
      (isResolution_flags σ H W.aug W.resolves) h.invertsFullSelections.stable
      (fun k => PointedRows.compare_test (PointedRows.kind b W k)
        (h.labelPreservingMap (LabelPreservingMap.via (W.aug.app k)))))
    (Representable.computesLimit (PointedRows.generatorFamily σ b) (PointedRows.shoot σ b) (h.invertsFullSelections.stable.pull _))

end LabeledGrids

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace FreeCoupon
open _root_.CategoryTheory Functor OAI.CategoryTheory.DG CouponArray

variable {v : ArrayAction} {H : Decoration} {I : FiniteIndex} {K : Type}
variable {P Q R : Topology.Prism}

namespace LabeledGrids
variable {σ : I ↪ K} {X Y : ChargedArrays K}

def toDistinct (σ : I ↪ K) (H : Decoration) (X : ChargedArrays K) :
    ActionMap (operationCategory I H).ident (actionSystem σ H X) (actionSystem σ H X.distinct) where
  mapState x :=
    ⟨fun i => ⟨x.grids i, Charge.nodup_le inputLabels_nodup
      ((total_le x.grids i).trans_eq x.labels.total)⟩,x.colors,x.labels⟩
  natural _ _ _ := rfl

lemma rightKan_toDistinct [ElementsComparison.ElementTest] {F : LabeledElements σ H X.distinct ⥤ SmallSSet}
    (h : InvertsSelections F) :
    PreservesHolim (toDistinct σ H X).elementMap F := by
  apply ActionMap.rightKan_elementMap _ _ h.invertsFullSelections.stable
  intro a
  exact we_of_bijective _ fun _ =>
    Function.bijective_iff_has_inverse.mpr
      ⟨(LabelPreservingMap.via X.distinctLabels.inc).apply,fun _ => rfl, fun _ => rfl⟩

def mapElement (σ : I ↪ K) (H : Decoration) (b : ElementaryCoupons X) (u : LabelPreservingMap X.distinct Y) :
    LabeledElements σ H Y :=
  (u.change σ H).elementMap.obj ((toDistinct σ H X).elementMap.obj (center σ H b))

lemma mapElement_computesLimit [ElementsComparison.ElementTest] {F : LabeledElements σ H Y ⥤ SmallSSet} (h : InvertsSelections F)
    {b : ElementaryCoupons X} (g : CouponGrid b)
    (u : LabelPreservingMap X.distinct Y) (w : ∀ a, WeakEq ((ArraySystem.nat u.hom).app a)) :
    ComputesLimit F (mapElement σ H b u) := by
  refine ComputesLimit.push (LabelPreservingMap.rightKan_labelMap σ H u w h.invertsFullSelections.stable)
    (ComputesLimit.push (rightKan_toDistinct (h.labelPreservingMap u)) (generator_computesLimit g ?_))
  exact fun _ _ f => h ((u.change σ H).elementMap.map ((toDistinct σ H X).elementMap.map f))

variable {A : ArrayFamily} {p q : I → A.Cells}

lemma computesLimit_iff_of_pullback {F : LabeledElements σ H X ⥤ SmallSSet} (h : InvertsSelections F)
    (x : LabeledFamily σ H X P ⟨A,p⟩) (y : LabeledFamily σ H X Q ⟨A,q⟩)
    (r : Q ⟶ P) (e : X.pullArrays r x.grids = y.grids)
    (t : ∀ i, (x.colors i).shift r = y.colors i) :
    ComputesLimit F ⟨_,_,x⟩ ↔ ComputesLimit F ⟨_,_,y⟩ := by
  let z : LabeledElements σ H X := ⟨_,_,x⟩
  let z' : LabeledElements σ H X := ⟨_,_,y⟩
  have w := (X.mapArrays_id H _).trans e
  let d : ShapeMap H Q z.color z'.color :=
    ⟨_,.id,aims (x := z) (y := z') w⟩
  let f : z ⟶ z' := ⟨r,d,LabeledFamily.ext w (funext fun i =>
    show d.decorationAt i * (x.colors i).shift r = _ from
      (one_mul ((x.colors i).shift r)).trans (t i))⟩
  exact ComputesLimit.slide f (h f .id)

lemma computesLimit_iff_of_commonFamily {F : LabeledElements σ H X ⥤ SmallSSet} (h : InvertsSelections F)
    (x : LabeledFamily σ H X P ⟨A,p⟩) (y : LabeledFamily σ H X Q ⟨A,q⟩)
    (r : P ⟶ R) (s : Q ⟶ R) (b : X.Arrays R A)
    (e : X.pullArrays r b = x.grids) (f : X.pullArrays s b = y.grids)
    (t : ∀ i, x.colors i = 1) (u : ∀ i, y.colors i = 1) :
    ComputesLimit F ⟨_,_,x⟩ ↔ ComputesLimit F ⟨_,_,y⟩ :=
  let z : LabeledFamily σ H X R ⟨A,p⟩ :=
    ⟨b,fun _ => 1,by rw [← cellLabels_pullArrays r, e]; exact x.labels⟩
  (computesLimit_iff_of_pullback h z x _ e (fun i => (t i).symm)).symm.trans
    (computesLimit_iff_of_pullback h z y _ f (fun i => (u i).symm))

end LabeledGrids

open ArrayFamily

lemma variable_unique (v : ArrayAction) {c : K → EdgeColor Topology.Prism.unit}
    {x y : TermArray c P (1,1)} {k} (h : x.Variable k) (g : y.Variable k) :
    x = y := by
  rcases x with ⟨l,n,a⟩
  rcases y with ⟨m,b,d⟩
  obtain ⟨e,p⟩ := h
  obtain ⟨f,q⟩ := g
  obtain rfl := (v.single P).1 (a₁ := l) (a₂ := m) (e.symm.trans f)
  have z : n = b := by
    funext i
    obtain rfl := unique_pin i
    exact p.trans q.symm
  cases z
  rfl

variable {L : InputColors H} {σ : I ≃ L.Pos}

namespace SubstitutionFamily

variable {x : LayoutFamily P (band I)}

def StartsWithVariables (t : SubstitutionFamily L x) (σ : I ≃ L.Pos) :=
  ∀ i, Renaming.Var (t.substitution (bandCells I i)) (σ i)

lemma StartsWithVariables.variableAt {t : SubstitutionFamily L x} (h : t.StartsWithVariables σ) (v : ArrayAction) (i) :
    (t.draw v i).Variable (σ i) := by
  obtain ⟨e,n⟩ := h i
  exact ⟨congrArg (Decoration.forgetDecoration H).color e,
    (congrArg (Decoration.forgetDecoration H).operation n).trans (forgetDecoration_select ..)⟩

lemma StartsWithVariables.uses {t : SubstitutionFamily L x} (h : t.StartsWithVariables σ) (i) :
    σ i ∈ (t.substitution (bandCells I i)).used := by
  obtain ⟨_,n⟩ := h i
  rw [n, used_select]
  exact rfl

lemma StartsWithVariables.decoration {t : SubstitutionFamily L x} (h : t.StartsWithVariables σ) (i) :
    t.decoration (σ i) = 1 := by
  have k := h.uses i
  rw [← t.decoration_eq k]
  obtain ⟨_,n⟩ := h i
  revert k
  rw [n]
  exact decorationAt_select _ _

end SubstitutionFamily

open LabeledGrids

lemma orderedSubstitution_computesLimit [ElementsComparison.ElementTest]
    (w : CouponResolution v L.underlyingColors)
    {x : LayoutFamily Topology.Prism.unit (band I)} {t : SubstitutionFamily L x} (a : t.StartsWithVariables σ)
    {F : OrderedSubstitutions v σ ⥤ SmallSSet} (h : InvertsSelections F) :
    ComputesLimit F (t.record v σ) := by
  choose b f g using fun i => w.path (σ i)
  let u : LabelPreservingMap w.X.distinct (substitutionGrids v L) := ⟨w.termArray,w.charge⟩
  let z := mapElement σ.toEmbedding H w.elementaryCoupons u
  exact (computesLimit_iff_of_commonFamily (A := band I)
    (p := t.outputOfInput ∘ σ) (q := bandCells I)
    h (t.record v σ).state z.state
    (Topology.Prism.const _ 0) (Topology.Prism.const _ 1) (R := Topology.Prism.interval)
    b (funext fun i => variable_unique v (f i) (a.variableAt v i))
    (funext g) a.decoration (fun _ => rfl)).mpr
      (mapElement_computesLimit h w.gridResolution u w.realizes)

namespace GeneratorInputs

variable (v H) (x : LayoutFamily Topology.Prism.unit (band I))

abbrev assignment := MarkedContext.band v H Topology.Prism.unit I x
abbrev operation : InputColors H := (assignment v H x).profile.fiber

abbrev here : SubstitutionCategory v (operation v H x) :=
  StructuredArrow.mk (T := MarkedArrays.profileStructure v H) (Y := ⟨assignment v H x⟩) (𝟙 _)

def order : I ≃ (operation v H x).Pos :=
  (bandCells I).trans
    ((Equiv.Set.univ _).symm.trans (assignment v H x).positionEquiv.symm)

lemma position_order (i) :
    (assignment v H x).selectedCell (order v H x i) = bandCells I i :=
  congrArg Subtype.val ((assignment v H x).positionEquiv.apply_symm_apply
    ⟨bandCells I i,trivial⟩)

lemma starts (t : SubstitutionFamily (operation v H x) x) (r : (here v H x).Realizes t) :
    t.StartsWithVariables (order v H x) := by
  intro i
  rw [← position_order v H x i]
  exact SubstitutionCategory.event_var (x := (assignment v H x).profile) (terminalMap _)
    (SubstitutionFamily.selectedLabels (L := operation v H x) (assignment v H x) t)
    (SubstitutionFamily.apart_selectedLabels (L := operation v H x) (assignment v H x) t) r.slots.symm _

lemma computesLimit_of_resolution [ElementsComparison.ElementTest]
    (w : CouponResolution v (operation v H x).underlyingColors)
    (F : SubstitutionCategory v (operation v H x) ⥤ SmallSSet) (h : SubstitutionCategory.InvertsEquivalences F) :
    ComputesLimit F (here v H x) := by
  obtain ⟨t,r⟩ := SubstitutionCategory.exists_realizes (here v H x)
    ⟨fun _ => .inl trivial, fun _ _ m => m⟩
  have s := starts v H x t r
  refine OrderedSubstitutions.computesLimit (order v H x) ⟨r,?_⟩ h
    (orderedSubstitution_computesLimit w s (OrderedSubstitutions.invertsSelections _ h))
  intro j _
  obtain ⟨i,rfl⟩ := (bandCells I).surjective j
  exact ⟨_,s.uses i⟩

end GeneratorInputs
end FreeCoupon

open FreeCoupon OAI.CategoryTheory.DG

theorem couponCriterion_of_couponResolution [ElementsComparison.ElementTest] {v : ArrayAction}
    (h : ∀ n (c : Fin n → EdgeColor Topology.Prism.unit), Nonempty (CouponResolution v c)) (H : Decoration) :
    MarkedArrays.CouponCriterion v H :=
  fun _ x => GeneratorInputs.computesLimit_of_resolution v H x (h _ _).some

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

open CouponArray

theorem extension_of_marking (H : Decoration) : MarkedArrays.CouponCriterion Diagram.gridOperations H :=
  couponCriterion_of_couponResolution (fun _ => GridResolution.has_couponResolution) H

theorem atomic_vanishing (H : Decoration) : MarkedArrays.Vanishing Diagram.gridOperations H separatedEnds :=
  GridResolution.atomicGrid.vanishing H

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
