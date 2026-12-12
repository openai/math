import OAI.CategoryTheory.DG.NerveProducts
import OAI.Geometry.Skein.CouponArray.CouponCriterion
import OAI.Geometry.Skein.CouponArray.ResolutionFunctor

/-!
Flags of labeled grids give resolutions compatible with changes of labels.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray
open scoped Classical

namespace LabeledGrids

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {H : Decoration} {X Y : ChargedArrays K}
variable {A B C : ArrayFamily} {P Q R : Topology.Prism}

scoped instance (I : FiniteIndex) : Fintype I := Fintype.ofFinite _

def inputLabels (σ : I ↪ K) : Multiset K := ∑ i, {σ i}

lemma mem_inputLabels {k : K} : k ∈ inputLabels σ ↔ ∃ i, σ i = k := by
  simp [inputLabels, Multiset.mem_sum, eq_comm]

lemma inputLabels_nodup : (inputLabels σ).Nodup := by
  apply Charge.nodup (fun _ => Multiset.nodup_singleton _)
  rintro i j k hi hj
  apply σ.injective
  rw [← Multiset.mem_singleton.mp hi, ← Multiset.mem_singleton.mp hj]

def cellLabels (X : ChargedArrays K) (x : X.Arrays P A) (a : A.Cells) := X.charge (x a.1) a.2

def allLabels (X : ChargedArrays K) (x : X.Arrays P A) := ∑ a, cellLabels X x a

lemma allLabels_eq (x : X.Arrays P A) : allLabels X x = ∑ j, X.total (x j) :=
  Fintype.sum_sigma (cellLabels X x)

lemma total_le (x : X.Arrays P A) (j) : X.total (x j) ≤ allLabels X x := by
  rw [allLabels_eq]
  exact Finset.single_le_sum (f := fun i => X.total (x i)) (fun _ _ => bot_le)
    (Finset.mem_univ j)

lemma cellLabels_pullArrays (r : Q ⟶ P) (x : X.Arrays P A) :
    cellLabels X (X.pullArrays r x) = cellLabels X x := by
  funext a
  exact congrFun (X.charge_pull r (x a.1)) a.2

lemma cellLabels_mapArrays (f : ArrayMap H P A B) (x : X.Arrays P A) :
    cellLabels X (X.mapArrays f x) = sweep f.hit (cellLabels X x) := by
  funext b
  change X.charge (X.act (f.bar b.1) (x _)) _ = _
  rw [X.charge_act]
  apply Finset.sum_bij (fun i _ => (⟨f.src b.1, i⟩ : A.Cells))
  · intro i h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Finset.mem_filter.mp h).2, rfl⟩
  · intro i _ j _ e; cases e; rfl
  · intro a h
    obtain ⟨rid, hb, rfl⟩ := (Finset.mem_filter.mp h).2
    exact ⟨rid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intros; rfl

lemma allLabels_mapArrays {f : ArrayMap H P A B} (l : f.Linear) (e : f.Exhaust) (x : X.Arrays P A) :
    allLabels X (X.mapArrays f x) = allLabels X x := by
  rw [allLabels, cellLabels_mapArrays]
  exact (sweep_eq _ _ l).mpr fun i _ => e i

/-- Recognize positioning from the function of cell charges. -/
structure PrescribedLabels (σ : I ↪ K) (p : I → A.Cells) (m : A.Cells → Multiset K) : Prop where
  total : (∑ a, m a) = inputLabels σ
  has (i) : σ i ∈ m (p i)

variable {p : I → A.Cells} {q : I → B.Cells}
  {m : A.Cells → Multiset K}

namespace PrescribedLabels

lemma of_allLabels (e : (∑ a, m a) = inputLabels σ) :
    ∃ p, PrescribedLabels σ p m := by
  have h (i) : ∃ a, σ i ∈ m a := by
    have t : σ i ∈ inputLabels σ := mem_inputLabels.mpr ⟨i, rfl⟩
    rw [← e, Multiset.mem_sum] at t
    obtain ⟨a, _, w⟩ := t
    exact ⟨a, w⟩
  choose p hp using h
  exact ⟨p, e, hp⟩

variable (h : PrescribedLabels σ p m)
include h

lemma only {a i} (w : σ i ∈ m a) : a = p i :=
  Charge.right (by rw [h.total]; exact inputLabels_nodup) w (h.has i)

lemma locate {a k} (w : k ∈ m a) : ∃ i, σ i = k ∧ p i = a := by
  have t : k ∈ inputLabels σ := h.total ▸ Multiset.mem_sum.mpr ⟨a, Finset.mem_univ _, w⟩
  obtain ⟨i, rfl⟩ := mem_inputLabels.mp t
  exact ⟨i, rfl, (h.only w).symm⟩

lemma carrier {a} (w : m a ≠ 0) : ∃ i, p i = a := by
  obtain ⟨k, t⟩ := Multiset.exists_mem_of_ne_zero w
  obtain ⟨i, _, e⟩ := h.locate t
  exact ⟨i, e⟩

variable {f : ArrayMap H P A B}

lemma push (l : f.Linear) (r : ∀ i, f.hit (p i) (q i)) :
    PrescribedLabels σ q (sweep f.hit m) := by
  constructor
  · rw [← h.total, sweep_eq _ _ l]
    intro a w
    obtain ⟨i, rfl⟩ := h.carrier w
    exact ⟨_, r i⟩
  · exact fun i => Multiset.mem_of_le
      (sweep_input _ _ _ _ (r i)) (h.has i)

lemma hit (t : PrescribedLabels σ q (sweep f.hit m)) (i) : f.hit (p i) (q i) := by
  obtain ⟨a, ha, w⟩ := Multiset.mem_sum.mp (t.has i)
  obtain rfl := h.only w
  exact (Finset.mem_filter.mp ha).2

end PrescribedLabels

structure LabeledShapes (I : FiniteIndex) where
  shapes : ArrayFamily
  positions : I → shapes.Cells

structure ShapeMap (H : Decoration) (P : Topology.Prism) (a b : LabeledShapes I) where
  operation : ArrayMap H P a.shapes b.shapes
  linear : operation.Linear
  preserves_position (i) : operation.hit (a.positions i) (b.positions i)

variable {a b : LabeledShapes I}

lemma ShapeMap.ext {f g : ShapeMap H P a b} (e : f.operation = g.operation) : f = g := by
  cases f; cases g; cases e; rfl

def ShapeMap.decorationAt (f : ShapeMap H P a b) (i) :=
  f.operation.decorationAt (f.preserves_position i)

def operationCategory (I : FiniteIndex) (H : Decoration) : OperationCategory where
  Color := LabeledShapes I
  Op := ShapeMap H
  id _ _ := ⟨.id .., .id, fun _ => (ArrayMap.id_hit ..).mpr rfl⟩
  seq f g := ⟨f.operation.seq g.operation, f.linear.seq g.linear,
    fun i => (ArrayMap.seq_hit ..).mpr ⟨_, f.preserves_position i, g.preserves_position i⟩⟩
  id_seq _ := ShapeMap.ext (ArrayMap.id_seq ..)
  seq_id _ := ShapeMap.ext (ArrayMap.seq_id ..)
  seq_seq _ _ _ := ShapeMap.ext (ArrayMap.assoc ..)
  pull r f := ⟨f.operation.pull r, f.linear.pull r, f.preserves_position⟩
  pull_id _ _ := rfl
  pull_seq _ _ _ := rfl
  id_pull _ := rfl
  pull_pull _ _ _ := rfl

lemma decorationAt_seq {d} (f : ShapeMap H P a b) (g : ShapeMap H P b d) (i) :
    ShapeMap.decorationAt ((operationCategory I H).seq f g) i = g.decorationAt i *
      f.decorationAt i :=
  ArrayMap.decorationAt_seq (f.preserves_position i) (g.preserves_position i)

structure LabeledFamily (σ : I ↪ K) (H : Decoration) (X : ChargedArrays K) (P : Topology.Prism)
    (a : LabeledShapes I) where
  grids : X.Arrays P a.shapes
  colors : I → H.Plot P
  labels : PrescribedLabels σ a.positions (cellLabels X grids)

lemma LabeledFamily.ext {x y : LabeledFamily σ H X P a}
    (e : x.grids = y.grids) (t : x.colors = y.colors) : x = y := by
  cases x; cases y; cases e; cases t; rfl

def LabeledFamily.map (r : Q ⟶ P) (f : ShapeMap H Q a b) (x : LabeledFamily σ H X P a) :
    LabeledFamily σ H X Q b :=
  ⟨X.mapArrays f.operation (X.pullArrays r x.grids), fun i => f.decorationAt i *
      (x.colors i).shift r,
    by rw [cellLabels_mapArrays, cellLabels_pullArrays]; exact x.labels.push f.linear f.preserves_position⟩

def actionSystem (σ : I ↪ K) (H : Decoration) (X : ChargedArrays K) :
    ActionSystem (operationCategory I H) where
  State := LabeledFamily σ H X
  act := LabeledFamily.map
  unit x := LabeledFamily.ext
    (by change X.mapArrays (.id H _ _) _ = _; rw [ArraySystem.mapArrays_id, ArraySystem.verticalBar_id])
    (funext (fun i => one_mul (x.colors i)))
  assoc r s f g x := by
    apply LabeledFamily.ext
    · change X.mapArrays _ (X.pullArrays _ (X.mapArrays _ _)) = X.mapArrays _ _
      rw [ArraySystem.pullArrays_mapArrays, ArraySystem.mapArrays_mapArrays,
          ArraySystem.verticalBar_verticalBar]
      rfl
    · funext i
      change _ = ShapeMap.decorationAt ((operationCategory I H).seq _ _) _ * _
      rw [decorationAt_seq, mul_assoc]
      rfl

abbrev LabeledElements (σ : I ↪ K) (H : Decoration) (X : ChargedArrays K) :=
  Element (actionSystem σ H X)

section

variable {x y : LabeledElements σ H X}

lemma arrow_ext {f g : x ⟶ y} (e : f.base = g.base)
    (w : f.operation.operation = g.operation.operation) : f = g := Element.ext e (ShapeMap.ext w)

lemma map_pull_grids (f : x ⟶ y) :
    X.mapArrays f.operation.operation (X.pullArrays f.base x.state.grids) = y.state.grids :=
  congrArg LabeledFamily.grids f.act_eq

lemma map_decoration (f : x ⟶ y) (i) :
    f.operation.decorationAt i * (x.state.colors i).shift f.base = y.state.colors i :=
  congrArg (fun z => z.colors i) f.act_eq

lemma aims {r : y.prism ⟶ x.prism} {f : ArrayMap H y.prism x.color.shapes y.color.shapes}
    (w : X.mapArrays f (X.pullArrays r x.state.grids) = y.state.grids) (i) :
    f.hit (x.color.positions i) (y.color.positions i) := by
  apply x.state.labels.hit
  rw [← cellLabels_pullArrays r x.state.grids, ← cellLabels_mapArrays, w]
  exact y.state.labels

end

/-- Map of pictures preserving charges. -/
structure LabelPreservingMap (X Y : ChargedArrays K) where
  hom : X.toArraySystem ⟶ Y.toArraySystem
  charge {P : Topology.Prism} {a : ArrayIdx} (x : X.atP P a) : Y.charge (hom.on x) = X.charge x

namespace LabelPreservingMap

variable (u : LabelPreservingMap X Y)

lemma cellLabels (x : X.Arrays P A) :
    LabeledGrids.cellLabels Y (u.hom.maps x) = LabeledGrids.cellLabels X x :=
  funext fun z => congrFun (u.charge (x z.1)) z.2

def apply (x : LabeledFamily σ H X P a) : LabeledFamily σ H Y P a :=
  ⟨u.hom.maps x.grids, x.colors, by rw [LabelPreservingMap.cellLabels]; exact x.labels⟩

def change (σ : I ↪ K) (H : Decoration) :
    ActionMap (operationCategory I H).ident (actionSystem σ H X) (actionSystem σ H Y) where
  mapState := u.apply
  natural _ _ _ := LabeledFamily.ext (by
    change u.hom.maps (X.mapArrays _ _) = _
    erw [ArraySystem.Hom.maps_mapArrays, ArraySystem.Hom.maps_verticalBar]
    rfl) rfl

end LabelPreservingMap

/-- Invert the inert bundle arrows using every cell once and without decorations (this includes
prism steps). -/
def InvertsFullSelections (F : LabeledElements σ H X ⥤ SmallSSet) : Prop :=
  ∀ ⦃x y : LabeledElements σ H X⦄ (f : x ⟶ y), f.operation.operation.Select →
    f.operation.operation.Exhaust → WeakEq (F.map f)

def InvertsSelections (F : LabeledElements σ H X ⥤ SmallSSet) : Prop :=
  ∀ ⦃x y : LabeledElements σ H X⦄ (f : x ⟶ y), f.operation.operation.Select → WeakEq (F.map f)

lemma InvertsSelections.invertsFullSelections {F : LabeledElements σ H X ⥤ SmallSSet}
    (h : InvertsSelections F) :
    InvertsFullSelections F :=
  fun _ _ f a _ => h f a

lemma InvertsFullSelections.stable {F : LabeledElements σ H X ⥤ SmallSSet}
    (h : InvertsFullSelections F) :
    Element.InvertsPullbacks F :=
  fun _ _ _ => h _ .id .id

lemma InvertsFullSelections.labelPreservingMap (u : LabelPreservingMap X Y)
    {F : LabeledElements σ H Y ⥤ SmallSSet} (h : InvertsFullSelections F) :
    InvertsFullSelections ((u.change σ H).elementMap ⋙ F) :=
  fun _ _ f => h ((u.change σ H).elementMap.map f)

lemma InvertsSelections.labelPreservingMap (u : LabelPreservingMap X Y)
    {F : LabeledElements σ H Y ⥤ SmallSSet} (h : InvertsSelections F) :
    InvertsSelections ((u.change σ H).elementMap ⋙ F) :=
  fun _ _ f => h ((u.change σ H).elementMap.map f)

namespace LabelPreservingMap

def via {Z : ArraySystem} (u : Z ⟶ X.toArraySystem) : LabelPreservingMap (X.via u) X :=
  ⟨u, fun _ => rfl⟩

lemma ind {L : ∀ (Y : ChargedArrays K), LabelPreservingMap Y X → Prop}
    (h : ∀ (Z : ArraySystem) (u : Z ⟶ X.toArraySystem), L _ (via u)) :
    ∀ u, L Y u := by
  rcases Y with ⟨Z, c, g, j⟩
  rintro ⟨u, w⟩
  change Z ⟶ X.toArraySystem at u
  have e : @c = fun {_ _} x => X.charge (u.on x) := by
    funext P a x
    exact (w x).symm
  subst c
  exact h _ _

end LabelPreservingMap

local notation "Δo" => SimplexCategoryᵒᵖ
variable {G : Δo ⥤ ArraySystem} (z : G ⟶ (const _).obj X.toArraySystem)

abbrev level (k) := X.via (z.app k)

def face {k l} (f : k ⟶ l) : LabelPreservingMap (level z k) (level z l) where
  hom := G.map f
  charge x := congrArg X.charge (ArraySystem.compatible z f x)

def flags (σ : I ↪ K) (H : Decoration) : Resolution (actionSystem σ H X) where
  level k := actionSystem σ H (level z k)
  face f := (face z f).change σ H
  aug k := (LabelPreservingMap.via (z.app k)).change σ H
  id x := LabeledFamily.ext (by
    change (G.map _).maps x.grids = _
    rw [G.map_id]
    rfl) rfl
  comp _ _ x := LabeledFamily.ext (by
    change (G.map _).maps x.grids = _
    rw [G.map_comp]
    rfl) rfl
  comm f x := LabeledFamily.ext
    (funext (fun i => ArraySystem.compatible z f (x.grids i))) rfl

end LabeledGrids

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG

section
open Category Limits Opposite
open SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

variable {X Y X' Y' : SmallSSet}

structure IdentifiesSubset (i : X ⟶ Y) (p : ∀ n, Y.obj n → Prop) : Prop where
  inj (n) : Function.Injective (i.app n)
  mem (n x) : p n (i.app n x)
  surjOn (n y) : p n y → ∃ x, i.app n x = y

variable {i : X ⟶ Y} {p : ∀ n, Y.obj n → Prop}

lemma IdentifiesSubset.mono (h : IdentifiesSubset i p) : Mono i := by
  constructor
  intro Z g g' e
  apply NatTrans.ext
  funext n
  exact ConcreteCategory.hom_ext _ _ fun x =>
    h.inj n (ConcreteCategory.congr_hom (NatTrans.congr_app e n) x)

lemma IdentifiesSubset.fib (h : IdentifiesSubset i p)
    (r : ∀ {m n} (f : m ⟶ n) y, p n (Y.map f y) → p m y) :
    Fibration i := by
  have := h.mono
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  constructor
  intro a b s
  obtain ⟨j, hj⟩ := exists_ne k

  have w := h.mem _ (SSet.yonedaEquiv (horn.ι k j hj ≫ a))
  rw [← SSet.yonedaEquiv_comp, assoc, s.w, ← assoc, horn.ι_ι] at w
  obtain ⟨x, t⟩ := h.surjOn _ (SSet.yonedaEquiv b)
    (r (SimplexCategory.δ j).op _ (by rw [SSet.yonedaEquiv_naturality]; exact w))
  have e : SSet.yonedaEquiv.symm x ≫ i = b := by
    rw [SSet.yonedaEquiv_symm_comp, t, Equiv.symm_apply_apply]
  exact .mk' ⟨_, by rw [← cancel_mono i, assoc, e, s.w], e⟩

lemma IdentifiesSubset.lift (h : IdentifiesSubset i p) (f : X' ⟶ Y)
    (a : ∀ n x, p n (f.app n x)) : ∃ g, g ≫ i = f := by
  choose g hg using fun n x => h.surjOn _ _ (a n x)
  refine ⟨⟨fun n => ↾(g n), ?_⟩,
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (hg n))⟩
  intro m n e
  refine ConcreteCategory.hom_ext _ _ (fun x => h.inj n ?_)
  change i.app n (g n _) = i.app n (X.map e (g m x))
  rw [i.naturality_apply, hg, hg]
  exact f.naturality_apply ..

lemma IdentifiesSubset.we (h : IdentifiesSubset i p)
    (r : ∀ {m n} (f : m ⟶ n) y, p n (Y.map f y) → p m y)
    (a : X' ⟶ X) (b : Y' ⟶ Y) (j : X' ⟶ Y')
    (k : IdentifiesSubset j (fun n x => p n (b.app n x))) (w : a ≫ i = j ≫ b) (hw : WeakEq b) :
    WeakEq a := by
  have := h.fib r
  have := h.mono
  have := k.mono
  apply SimplicialHomotopy.right_proper (IsPullback.mk' w (fun _ _ _ _ e => (cancel_mono j).mp e) _)
    hw
  intro _ s t e
  obtain ⟨l, lw⟩ := k.lift t (fun n x => by
    change p n ((t ≫ b).app n x)
    rw [← e]; exact h.mem n (s.app n x))
  exact ⟨l, by rw [← cancel_mono i, assoc, w, ← assoc, lw, e], lw⟩

variable {J : Type}

def product (A : J → SmallSSet) : SmallSSet where
  obj n := ∀ j, (A j).obj n
  map f := ↾fun x j => (A j).map f (x j)
  map_id _ := by ext x j; exact (A j).map_id_apply _ _
  map_comp _ _ := by ext x j; exact (A j).map_comp_apply _ _ _

namespace product

def proj (A : J → SmallSSet) (j : J) : product A ⟶ A j where
  app _ := ↾fun x => x j
  naturality _ _ _ := rfl

variable {A B : J → SmallSSet}

def lift (p : ∀ j, X ⟶ A j) : X ⟶ product A where
  app n := ↾fun x j => (p j).app n x
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => funext fun j => (p j).naturality_apply _ x

def act (f : ∀ j, A j ⟶ B j) : product A ⟶ product B :=
  lift fun j => proj A j ≫ f j

def isLimit (A : J → SmallSSet) : IsLimit (Fan.mk _ (proj A)) :=
  Fan.IsLimit.mk _ (fun c => lift c.proj) (fun _ _ => rfl) (by
    intro c f h
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x => funext fun j =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (h j) n) x)

lemma we [Finite J] (f : ∀ j, A j ⟶ B j) (hw : ∀ j, WeakEq (f j)) : WeakEq (act f) :=
  (SimplicialHomotopy.cone_compare (Fan.mk _ (proj A)) (SimplicialHomotopy.finite_isHolim
        (isLimit B))
    (f := Discrete.natTrans (fun j => f j.as)) (fun _ => hw _) (act f) (fun _ => rfl)).mp
    (SimplicialHomotopy.finite_isHolim (isLimit A))

end product
end

open CouponArray MonoidalCategory

namespace LabeledGrids

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {H : Decoration} {X Y : ChargedArrays K}
variable {A B C : ArrayFamily} {P Q R : Topology.Prism}

local notation "Δo" => SimplexCategoryᵒᵖ

def decorationFamilies (I : FiniteIndex) (H : Decoration) : SmallSSet where
  obj n := I → H.Plot (Topology.Prism.simplexFunctor.obj n.unop)
  map f := ↾fun x i => (x i).shift (Topology.Prism.simplexFunctor.map f.unop)
  map_id _ := by rw [unop_id, Topology.Prism.simplexFunctor.map_id]; rfl
  map_comp _ _ := by rw [unop_comp, Topology.Prism.simplexFunctor.map_comp]; rfl

variable (σ H)

def ambientGrids (X : ChargedArrays K) (a : LabeledShapes I) : SmallSSet :=
  product (fun j => X.dia.x (a.shapes.dim j)) ⊗ decorationFamilies I H

def showLabeledFamily (X : ChargedArrays K) (a : LabeledShapes I) :
    (actionSystem σ H X).singular a ⟶ ambientGrids H X a where
  app _ := ↾fun x => (x.grids, x.colors)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext (X.mapArrays_id H (X.pullArrays (Topology.Prism.simplexFunctor.map f.unop)
          x.grids)) ?_
    exact funext fun i => one_mul ((x.colors i).shift (Topology.Prism.simplexFunctor.map f.unop))

lemma select_show (X : ChargedArrays K) (a : LabeledShapes I) :
    IdentifiesSubset (showLabeledFamily σ H X a) (fun _ y => PrescribedLabels σ a.positions
        (cellLabels X y.1)) where
  inj _ _ _ e := LabeledFamily.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  mem _ x := x.labels
  surjOn _ y h := ⟨⟨y.1, y.2, h⟩, rfl⟩

variable {G : Δo ⥤ ArraySystem} (z : G ⟶ (const _).obj X.toArraySystem)

def ambientGridsFlags (G : Δo ⥤ ArraySystem) (a : LabeledShapes I) : SmallSSet :=
  product (fun j => ArraySystem.diag G (a.shapes.dim j)) ⊗ decorationFamilies I H

def showFlags (a : LabeledShapes I) :
    (flags z σ H).diag a ⟶ ambientGridsFlags H G a where
  app _ := ↾fun x => (x.grids, x.colors)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ((G.obj _).mapArrays_id H
      ((G.obj _).pullArrays (Topology.Prism.simplexFunctor.map f.unop) ((G.map f).maps x.grids))) ?_
    exact funext fun i => one_mul ((x.colors i).shift (Topology.Prism.simplexFunctor.map f.unop))

theorem isResolution_flags (hw : ∀ a, WeakEq (ArraySystem.realize z a)) :
    (flags z σ H).IsResolution := by
  intro a
  let f : ambientGridsFlags H G a ⟶ ambientGrids H X a :=
    product.act (fun j => ArraySystem.realize z (a.shapes.dim j)) ⊗ₘ 𝟙 _
  apply (select_show σ H X a).we _ _ f (showFlags σ H z a)
  · exact {
      inj := fun _ _ _ e => LabeledFamily.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
      mem := fun _ x => x.labels
      surjOn := fun _ y h => ⟨⟨y.1, y.2, h⟩, rfl⟩
    }
  · rfl
  · exact SimplicialHomotopy.weakEq_tensor (product.we _ (fun _ => hw _)) (.id _)
  · intro m n g y h
    rw [← cellLabels_pullArrays (Topology.Prism.simplexFunctor.map g.unop)]
    exact h

lemma LabelPreservingMap.rightKan_labelMap [ElementsComparison.ElementTest]
    (u : LabelPreservingMap Y X)
    (hw : ∀ a, WeakEq ((ArraySystem.nat u.hom).app a))
    {F : LabeledElements σ H X ⥤ SmallSSet} (h : Element.InvertsPullbacks F) :
    PreservesHolim (u.change σ H).elementMap F := by
  apply ActionMap.rightKan_elementMap _ _ h
  revert hw
  refine LabelPreservingMap.ind (X := X) (L := fun _ u =>
    (∀ a, WeakEq ((ArraySystem.nat u.hom).app a)) → ∀ a, WeakEq ((u.change σ H).singular a)) ?_ u
  intro _ v w
  exact isResolution_flags σ H ((const _).map v) w

end LabeledGrids

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
