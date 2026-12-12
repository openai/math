import OAI.Geometry.Skein.CouponArray.ElementaryOperations
import OAI.Geometry.Skein.CouponArray.LabeledResolutions

/-!
The right Kan extension can be tested on families of individually marked generator cells.
-/

/-!
## Reductions per level

A complete coefficients system has unchanged limit on passing all the way to the last
subcategory.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG

section
open Category

variable {J : Type} [SmallCategory J]

def IsRightKan (p : ObjectProperty J) (F : J ⥤ SmallSSet) := PreservesHolim p.ι F

namespace IsRightKan
variable {F : J ⥤ SmallSSet} {p q : ObjectProperty J}

lemma all (p : ObjectProperty J) (hp : ∀ x, p x) (F : J ⥤ SmallSSet) : IsRightKan p F := by
  refine PreservesHolim.by_counit _ _ fun x => ⟨⟨x, hp x⟩, 𝟙 x, ?_⟩
  intro _ f
  exact ⟨⟨f⟩, comp_id _, fun _ e => p.hom_ext ((comp_id _).symm.trans e)⟩

lemma reflect (h : IsRightKan q F) (le : p ≤ q)
    (a : ∀ x, q x → ∃ y, p y ∧ ∃ u : x ⟶ y, WeakEq (F.map u) ∧
      ∀ z, p z → ∀ f : x ⟶ z, ∃! g, u ≫ g = f) :
    IsRightKan p F := by
  refine (PreservesHolim.before_iff h (ObjectProperty.ιOfLE le)).mpr ?_
  apply PreservesHolim.by_unit

  intro x
  obtain ⟨y, hy, u, w, k⟩ := a _ x.property
  refine ⟨⟨y, hy⟩, ⟨u⟩, w, ?_⟩
  intro z f
  obtain ⟨g, hg, e⟩ := k _ z.property f.hom
  exact ⟨⟨g⟩, q.hom_ext hg,
    fun _ v => p.hom_ext (e _ (congrArg (fun i => i.hom) v))⟩

lemma coreflect (h : IsRightKan q F) (le : p ≤ q)
    (a : ∀ y, q y → ∃ x, p x ∧ ∃ u : x ⟶ y,
      ∀ z, p z → ∀ f : z ⟶ y, ∃! g, g ≫ u = f) :
    IsRightKan p F := by
  refine (PreservesHolim.before_iff h (ObjectProperty.ιOfLE le)).mpr ?_
  apply PreservesHolim.by_counit
  intro y
  obtain ⟨x, hx, u, k⟩ := a _ y.property
  refine ⟨⟨x, hx⟩, ⟨u⟩, ?_⟩
  intro z f
  obtain ⟨g, hg, e⟩ := k _ z.property f.hom
  exact ⟨⟨g⟩, q.hom_ext hg,
    fun _ v => p.hom_ext (e _ (congrArg (fun i => i.hom) v))⟩

lemma via {I : Type} [SmallCategory I] (h : IsRightKan p F)
    (u : I ⥤ J) (ok : ∀ i, p (u.obj i))
    (a : ∀ x, p x → ∃ i, ∃ v : x ⟶ u.obj i, WeakEq (F.map v) ∧
      ∀ k (f : x ⟶ u.obj k), ∃! g, v ≫ u.map g = f) :
    PreservesHolim u F := by
  refine (PreservesHolim.before_iff h (p.lift u ok)).mpr ?_
  apply PreservesHolim.by_unit
  intro x
  obtain ⟨i, v, w, k⟩ := a _ x.property
  refine ⟨i, ⟨v⟩, w, ?_⟩
  intro y f
  obtain ⟨g, hg, e⟩ := k y f.hom
  exact ⟨g, p.hom_ext hg, fun _ r => e _ (congrArg (fun j => j.hom) r)⟩

end IsRightKan
end

open CouponArray Category

namespace LabeledGrids

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {H : Decoration} {X Y : ChargedArrays K}
variable {A B C : ArrayFamily} {P Q R : Topology.Prism}

def gridProperty (s : GridCondition X.toArraySystem) : ObjectProperty (LabeledElements σ H X) :=
  fun x => s.All x.state.grids

variable {s t : GridCondition X.toArraySystem} {F : LabeledElements σ H X ⥤ SmallSSet}

lemma LabeledFamily.cancel_map_decoration {a b : LabeledShapes I} (x y : LabeledFamily σ H X P a)
    (p : ShapeMap H P a b)
    (e : x.grids = y.grids) (h : x.map (𝟙 _) p = y.map (𝟙 _) p) :
    x = y := by
  apply LabeledFamily.ext e
  exact funext fun i => mul_left_cancel (a := p.decorationAt i)
    (show p.decorationAt i * x.colors i = _ from congrArg (fun w => w.colors i) h)

lemma isRightKan_of_split (sp : t.Split s) (h : IsRightKan (gridProperty t) F) :
    IsRightKan (gridProperty s) F := by
  refine h.coreflect (fun _ m i => sp.1 (m i)) ?_
  intro y hy
  obtain ⟨A, xb, p, hx, pl, pe, pw, k⟩ := GridCondition.split_operation sp H y.state.grids hy
  obtain ⟨pos, hp⟩ := PrescribedLabels.of_allLabels
    ((allLabels_mapArrays pl pe xb).symm.trans (pw.symm ▸ y.state.labels.total))
  let a : LabeledShapes I := ⟨A, pos⟩
  let d : ShapeMap H y.prism a y.color := ⟨p, pl, hp.hit (by
    rw [← cellLabels_mapArrays, pw]; exact y.state.labels)⟩
  let xt : LabeledFamily σ H X y.prism a :=
    ⟨xb, fun i => (d.decorationAt i)⁻¹ * y.state.colors i, hp⟩
  let x : LabeledElements σ H X := ⟨y.prism, a, xt⟩
  have w : xt.map (𝟙 _) d = y.state := by
    refine LabeledFamily.ext ?_ (funext fun i => mul_inv_cancel_left (d.decorationAt i)
        (y.state.colors i))
    change X.mapArrays p (X.pullArrays (𝟙 _) xb) = _
    rw [ArraySystem.verticalBar_id, pw]

  refine ⟨x, hx, ⟨𝟙 _, d, w⟩, ?_⟩
  intro z hz f
  obtain ⟨g, ⟨ge, gw⟩, u⟩ := k _ f.operation.operation (s.all_pullArrays _ f.base hz) (map_pull_grids f)
  let c : ShapeMap H y.prism z.color a :=
    ⟨g, pe.cancel (ge.symm ▸ f.operation.linear), aims (x := z) (y := x) gw⟩
  have cd : (operationCategory I H).seq ((operationCategory I H).pull (𝟙 _) c) d = f.operation :=
    ShapeMap.ext ge
  have cg : z.state.map f.base c = xt := by
    apply LabeledFamily.cancel_map_decoration _ _ d gw
    rw [w]
    exact ((actionSystem σ H X).assoc f.base (𝟙 _) c d z.state).trans
      (by erw [cd, id_comp]; exact f.act_eq)
  refine ⟨⟨f.base, c, cg⟩, arrow_ext (id_comp _) ge, ?_⟩
  intro h eh
  have e : h.base = f.base :=
    (id_comp h.base).symm.trans (congrArg (fun k => k.base) eh)
  exact arrow_ext e (u _ ⟨congrArg (fun k => k.operation.operation) eh, by erw [← e]; exact map_pull_grids h⟩)

lemma isRightKan_of_slice (hc : InvertsFullSelections F) (sl : t.Slice s)
    (h : IsRightKan (gridProperty t) F) :
    IsRightKan (gridProperty s) F := by
  refine h.reflect (fun _ m i => sl.1 (m i)) ?_
  intro x hx
  obtain ⟨B, p, hy, pl, pe, ps, k⟩ := GridCondition.slice_operation sl H x.state.grids hx
  choose pos hp using fun i => pe (x.color.positions i)
  let b : LabeledShapes I := ⟨B, pos⟩
  let d : ShapeMap H x.prism x.color b := ⟨p, pl, hp⟩
  let y : LabeledElements σ H X := ⟨x.prism, b, x.state.map (𝟙 _) d⟩
  refine ⟨y, ?_, ⟨𝟙 _, d, rfl⟩, hc _ ps pe, ?_⟩
  · change s.All (X.mapArrays p (X.pullArrays (𝟙 _) x.state.grids))
    rw [ArraySystem.verticalBar_id]
    exact hy
  intro z hz f
  obtain ⟨g, ge, u⟩ := k f.base f.operation.operation (by rw [map_pull_grids]; exact hz)
  have ga (i) : g.hit (pos i) (z.color.positions i) := by
    have h := f.operation.preserves_position i
    erw [← ge, ArrayMap.seq_hit] at h
    obtain ⟨j, a, h⟩ := h
    obtain rfl := pl a (hp i)
    exact h
  let c : ShapeMap H z.prism b z.color :=
    ⟨g, (ps.pull f.base).cancel (ge.symm ▸ f.operation.linear), ga⟩
  have dc : (operationCategory I H).seq ((operationCategory I H).pull f.base d) c = f.operation :=
    ShapeMap.ext ge

  refine ⟨⟨f.base, c, ((actionSystem σ H X).assoc (𝟙 _) f.base d c x.state).trans ?_⟩,
    arrow_ext (comp_id _) ge, ?_⟩
  · erw [dc, comp_id]; exact f.act_eq
  intro h eh
  have e : h.base = f.base :=
    (comp_id h.base).symm.trans (congrArg (fun k => k.base) eh)
  exact arrow_ext e (u _ (by erw [← e]; exact congrArg (fun k => k.operation.operation) eh))

theorem rightKan_singleCell (G : GridSplitting X.toArraySystem) (hc : InvertsFullSelections F) :
    IsRightKan (gridProperty (singleCell G)) F :=
  isRightKan_of_slice hc (slices_last G)
    (isRightKan_of_split (columns_split G)
      (isRightKan_of_slice hc (slices_single G)
        (isRightKan_of_split (rows_split G)
          (IsRightKan.all (gridProperty (GridCondition.any _)) (fun _ _ => trivial) _))))

open ArrayFamily

def labeledShapes (I : FiniteIndex) : LabeledShapes I := ⟨band I, bandCells I⟩

lemma one_charge (x : X.atP P (1, 1)) : X.total x = X.charge x unitCell :=
  Finset.sum_eq_single_of_mem unitCell (Finset.mem_univ _)
    (fun _ _ ne => (ne (unique_pin _)).elim)

structure GeneratorFamily (σ : I ↪ K) (G : GridSplitting X.toArraySystem) where
  P : Topology.Prism
  grids : X.Arrays P (band I)
  generatingRow (i) : G.GeneratingRow (grids i)
  charge (i) : X.charge (grids i) unitCell = {σ i}

namespace GeneratorFamily

variable {G : GridSplitting X.toArraySystem}

instance : SmallCategory (GeneratorFamily σ G) where
  Hom x y := {r : y.P ⟶ x.P // X.pullArrays r x.grids = y.grids}
  id x := ⟨𝟙 _, X.verticalBar_id x.grids⟩
  comp f g := ⟨g.val ≫ f.val, by rw [← ArraySystem.verticalBar_verticalBar, f.property, g.property]⟩
  id_comp _ := Subtype.ext (comp_id _)
  comp_id _ := Subtype.ext (id_comp _)
  assoc _ _ _ := Subtype.ext (assoc ..).symm

def toElement (x : GeneratorFamily σ G) (t : I → H.Plot x.P) : LabeledElements σ H X :=
  ⟨x.P, labeledShapes I, ⟨x.grids, t, by
    constructor
    · change allLabels X x.grids = _
      rw [allLabels_eq]
      exact Finset.sum_congr rfl fun i _ => (one_charge _).trans (x.charge i)
    · intro i
      change _ ∈ X.charge (x.grids i) unitCell
      rw [x.charge]; simp⟩⟩

lemma ok (x : GeneratorFamily σ G) (t : I → H.Plot x.P) :
    gridProperty (singleCell G) (x.toElement t) :=
  fun i => ⟨.intro (x.generatingRow i), rfl⟩

def toLabeledElements (σ : I ↪ K) (H : Decoration) (G : GridSplitting X.toArraySystem) :
    GeneratorFamily σ G ⥤ LabeledElements σ H X where
  obj x := x.toElement 1
  map f := ⟨f.val, (operationCategory I H).id _ _, LabeledFamily.ext
    ((ArraySystem.mapArrays_id _ H _).trans f.property)
    (funext (fun _ => one_mul (1 : H.Plot _)))⟩
  map_id _ := arrow_ext rfl rfl
  map_comp _ _ := arrow_ext rfl (ArrayMap.id_seq _).symm

variable {x : LabeledElements σ H X} (hx : gridProperty (singleCell G) x)
variable {y : GeneratorFamily σ G} {t : I → H.Plot y.P}

include hx in
lemma inert (f : x ⟶ y.toElement t) (i : I) : (f.operation.operation.bar i).Inert := by
  apply inert_of_generatingRows G
    (X.pull f.base (x.state.grids (f.operation.operation.src i))) _
    ((FreeCoupon.generatingRow G).pull _ _ (hx _).1)
  change IsGeneratingRow G (X.mapArrays f.operation.operation (X.pullArrays f.base x.state.grids) i)
  exact (congrFun (map_pull_grids f) i).symm ▸ ((ok y t) i).1

include hx in
lemma part (f : x ⟶ y.toElement t) (i : I) :
    f.operation.operation.part i =
      ⟨(x.color.positions i).1, ⟨.cell _ _ (x.color.positions i).2,
        fun _ => (y.toElement t).state.colors i * ((x.state.colors i).shift f.base)⁻¹⟩⟩ := by
  let h := f.operation.preserves_position i
  let c := h.choose
  have p : (f.operation.operation.bar i).hit c unitCell := h.choose_spec.1
  have e : x.color.positions i = ⟨_, c⟩ := h.choose_spec.2
  have b := (inert hx f i).cell p
  erw [Bar.cell_self _ _ unitCell, Bar.seq_id] at b
  rw [e]
  apply congrArg (Component.mk _)
  refine DecoratedBar.ext b ?_
  intro j k pj _
  obtain rfl := unique_pin k
  obtain rfl : j = c := ((inert hx f i).left _).unique pj p
  change f.operation.decorationAt i = (y.toElement t).state.colors i * _
  exact (eq_mul_inv_iff_mul_eq).mpr (map_decoration f i)

include hx in
lemma uniq {f g : x ⟶ y.toElement t} (e : f.base = g.base) : f = g := by
  refine arrow_ext e (ArrayMap.ext ?_)
  intro i
  rw [part hx f i, part hx g i, e]

def changeColors (y : GeneratorFamily σ G) (s t : I → H.Plot y.P) : y.toElement s ⟶ y.toElement t :=
  let f : ArrayMap H y.P (band I) (band I) :=
    ⟨fun i => ⟨i, ⟨.id .., fun _ => t i * (s i)⁻¹⟩⟩⟩
  ⟨𝟙 _, ⟨f, ArrayMap.linear_of_injective (fun _ _ h => h),
    fun i => ⟨unitCell,(Bar.id_hit ..).mpr rfl,rfl⟩⟩, by
      apply LabeledFamily.ext
      · exact (ArraySystem.mapArrays_id _ H (X.pullArrays (𝟙 _) y.grids)).trans (X.verticalBar_id _)
      · exact funext fun i => inv_mul_cancel_right (t i) (s i)⟩

instance (y : GeneratorFamily σ G) (s t : I → H.Plot y.P) : IsIso (changeColors y s t) :=
  ⟨changeColors y t s, uniq (ok y s) (id_comp _), uniq (ok y t) (id_comp _)⟩

def singleCells (x : LabeledElements σ H X) : X.Arrays x.prism (band I) :=
  X.mapArrays (.selectCells H _ x.color.positions) x.state.grids

include hx in
lemma solves (f : x ⟶ y.toElement t) : X.pullArrays f.base (singleCells x) = y.grids := by
  rw [singleCells, ArraySystem.pullArrays_mapArrays]
  refine Eq.trans ?_ (map_pull_grids f)
  funext i
  let w := X.pullArrays f.base x.state.grids
  exact congrArg (fun p => X.act p.decoratedBar.bar (w p.src)) (part hx f i).symm

private lemma singleCell_generatingRow {a} (b : X.atP P a) (h : (singleCell G).holds b) (c : Cell a) :
    G.GeneratingRow (X.act (.cell _ _ c) b) ∧
      X.charge (X.act (.cell _ _ c) b) unitCell = X.charge b c := by
  obtain rfl := dim_last G h
  obtain rfl := unique_pin c
  rw [Bar.cell_self, ArraySystem.act_id]
  exact ⟨IsGeneratingRow.spec G h.1, rfl⟩

variable (hc : ∀ {P} (b : X.atP P (1, 1)) k, G.GeneratingRow b →
    k ∈ X.charge b unitCell → X.charge b unitCell = {k})

include hx hc in
lemma erase_exists :
    (∀ i, G.GeneratingRow (singleCells x i)) ∧
    (∀ i, X.charge (singleCells x i) unitCell = {σ i}) ∧
    Function.Injective x.color.positions := by
  have h (i) : G.GeneratingRow (singleCells x i) ∧
      X.charge (singleCells x i) unitCell = cellLabels X x.state.grids (x.color.positions i) :=
    singleCell_generatingRow _ (hx _) _
  have e (i) : X.charge (singleCells x i) unitCell = {σ i} :=
    hc _ _ (h i).1 ((h i).2.symm ▸ x.state.labels.has i)

  refine ⟨fun i => (h i).1, e, ?_⟩
  intro i j v
  have w := x.state.labels.has i
  rw [v, ← (h j).2, e] at w
  exact σ.injective (Multiset.mem_singleton.mp w)

include hc in
theorem rightKan_generatorFamilies (h : InvertsSelections F) : PreservesHolim (toLabeledElements σ H G) F := by
  apply IsRightKan.via (rightKan_singleCell G h.invertsFullSelections) _ (fun i => ok i 1)
  intro x hx
  obtain ⟨a, b, c⟩ := erase_exists hx hc
  let z : GeneratorFamily σ G := ⟨x.prism, singleCells x, a, b⟩
  let v : x ⟶ z.toElement x.state.colors :=
    ⟨𝟙 x.prism, ⟨.selectCells H x.prism x.color.positions, ArrayMap.linear_pins _ c,
        fun i => (ArrayMap.pins_hit ..).mpr rfl⟩, LabeledFamily.ext (by
          change X.mapArrays _ (X.pullArrays (𝟙 _) _) = _
          rw [ArraySystem.verticalBar_id]
          rfl) (funext (fun _ => one_mul _))⟩
  refine ⟨z, v ≫ changeColors z x.state.colors 1, ?_, ?_⟩
  · rw [F.map_comp]
    exact WeakEq.comp (h v (ArrayMap.select_pins _)) (.iso _)
  intro y f
  refine ⟨⟨f.base, solves hx (y := y) f⟩, ?_, ?_⟩
  · apply uniq hx (y := y)
    change f.base ≫ (𝟙 _ ≫ 𝟙 _) = _
    erw [id_comp, comp_id]
  intro g hg
  have e := congrArg (fun i => i.base) hg
  change g.val ≫ (𝟙 _ ≫ 𝟙 _) = f.base at e
  erw [id_comp, comp_id] at e
  exact Subtype.ext e

end GeneratorFamily
end LabeledGrids

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
