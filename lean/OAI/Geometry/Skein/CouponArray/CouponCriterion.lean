import OAI.CategoryTheory.DG.HomotopyFinality
import OAI.Geometry.Skein.CouponArray.MarkedContexts

/-!
Arrays of terms and simplicial grid resolutions formulate a criterion for recovering an algebra from
elementary coupons.
-/

/-! ## Two limit criteria -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Limits SpatialAlgebra OAI.CategoryTheory.DG

structure Atom where
  test (c : EdgeColor Topology.Prism.unit) : ObjectFamily c → Prop

namespace MarkedArrays

/-- Mark an entire filled array. -/
def full (v : ArrayAction) (H : Decoration) {P : Topology.Prism} {a : ArrayIdx}
    (t : LabeledLayout P a) :
    MarkedArrays v H :=
  ⟨P, .singleton a, fun _ => t.layout, .univ, fun i _ => (Decoration.forgetDecoration
        H).objectFamily.symm (t.cast i.2)⟩

def Vanishing (v : ArrayAction) (H : Decoration) (A : Atom) : Prop :=
  ∀ (X : MarkedArrays v H ⥤ SmallSSet),
    (∀ (x : MarkedArrays v H) (P : Topology.Prism) (r : P ⟶ x.prism), WeakEq (X.map (x.step r))) →
    (∀ (x : MarkedArrays v H), WeakEq (Pi.lift (fun i : x.M => X.map (x.pick i)))) →
    (∀ t : LabeledLayout Topology.Prism.unit (1, 1), A.test _ (t.cast (0, 0)) →
      WeakEq (terminal.from (X.obj (full v H t)))) →
    ∀ (L : SmallSSet) (p : DerivedHom ((const _).obj L) X), IsHolim p →
      WeakEq (terminal.from L)

/-- Coupon localization criterion. -/
def CouponCriterion (v : ArrayAction) (H : Decoration) : Prop :=
  ∀ (I : FiniteIndex) (x : LayoutFamily Topology.Prism.unit (ArrayFamily.band I)),
    let L : ActiveCat (MarkedContext v H) := ⟨MarkedContext.band v H Topology.Prism.unit I x⟩
    ∀ (X : StructuredArrow ((profileStructure v H).obj L) (profileStructure v H) ⥤ SmallSSet),
      (∀ ⦃a b : StructuredArrow ((profileStructure v H).obj L) (profileStructure v H)⦄ (f : a ⟶ b),
          W v H f.right → WeakEq (X.map f)) →
      ∀ (C : SmallSSet) (p : DerivedHom ((const _).obj C) X), IsHolim p →
        IsIso (hoEval (StructuredArrow.mk (Y := L) (𝟙 _)) p)

end MarkedArrays

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG

structure GridSplitting (X : ArraySystem) where
  Row {P a} : X.atP P a → Prop
  GeneratingRow {P m} : X.atP P (m, 1) → Prop
  generatingRow_isRow {P m} (x : X.atP P (m, 1)) : GeneratingRow x → Row x
  row_pull {P Q a} (r : Q ⟶ P) (x : X.atP P a) : Row x → Row (X.pull r x)
  generatingRow_pull {P Q m} (r : Q ⟶ P) (x : X.atP P (m, 1)) : GeneratingRow x → GeneratingRow (X.pull r x)
  row_act {P a b} (f : BarFamily P a b) (x : X.atP P a) :
    f.vertical.Inert → Row x → Row (X.act f x)
  generatingRow_pick {P m n} (u : Fin n ↪ Fin m) (x : X.atP P (m, 1)) :
    GeneratingRow x → GeneratingRow (X.act (.columns _ (.pick _ u) 1) x)

  vertical {P m n} (y : X.atP P (m, n)) :
    ∃ (l : ℕ) (g : VerticalBar (Height P) l n) (x : X.atP P (m, l)),
      g.Full ∧ Row x ∧ X.act (.rows _ m g) x = y
  length {P m l l' n} (g : VerticalBar (Height P) l n) (g' : VerticalBar (Height P) l' n)
      (x : X.atP P (m, l)) (x' : X.atP P (m, l')) :
    g.Full → g'.Full → Row x → Row x' →
    X.act (.rows _ m g) x = X.act (.rows _ m g') x' → l = l'
  vertical_unique {P m l n} (g g' : VerticalBar (Height P) l n)
      (x x' : X.atP P (m, l)) :
    g.Full → g'.Full → Row x → Row x' →
    X.act (.rows _ m g) x = X.act (.rows _ m g') x' → g = g' ∧ x = x'

  horizontal {P n} (y : X.atP P (n, 1)) :
    Row y → ∃ (l : ℕ) (g : HorizontalBar (Disk P) l n) (x : X.atP P (l, 1)),
      g.Full ∧ GeneratingRow x ∧ X.act (.columns _ g 1) x = y
  permutation {P n l l'} (g : HorizontalBar (Disk P) l n) (g' : HorizontalBar (Disk P) l' n)
      (x : X.atP P (l, 1)) (x' : X.atP P (l', 1)) :
    g.Full → g'.Full → GeneratingRow x → GeneratingRow x' →
    X.act (.columns _ g 1) x = X.act (.columns _ g' 1) x' →
    ∃ u : Fin l' ≃ Fin l,
      (HorizontalBar.pick _ u.toEmbedding).seq g' = g ∧
      X.act (.columns _ (.pick _ u.toEmbedding) 1) x = x'

local notation "Δo" => SimplexCategoryᵒᵖ

namespace ArraySystem
variable {X : ArraySystem}

def diag (F : Δo ⥤ ArraySystem) (a : ArrayIdx) : SmallSSet where
  obj n := (F.obj n).atP (Topology.Prism.simplexFunctor.obj n.unop) a
  map {m n} f :=
    ↾fun x => (F.obj n).pull (Topology.Prism.simplexFunctor.map f.unop) ((F.map f).on x)
  map_id n := by
    rw [F.map_id, unop_id, Topology.Prism.simplexFunctor.map_id]
    exact ConcreteCategory.hom_ext _ _ fun x => (F.obj n).pull_id x
  map_comp {l m n} f g := by
    rw [F.map_comp, unop_comp, Topology.Prism.simplexFunctor.map_comp]
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change _ = (F.obj n).pull _ ((F.map g).on ((F.obj m).pull _ ((F.map f).on x)))
    rw [(F.map g).pull, (F.obj n).pull_pull]
    rfl

def realize {F : Δo ⥤ ArraySystem} (z : F ⟶ (const _).obj X) (a : ArrayIdx) :
    diag F a ⟶ X.dia.x a where
  app n := ↾fun x => (z.app n).on x
  naturality m n f := by
    have e : F.map f ≫ z.app n = z.app m := by
      exact (z.naturality f).trans (Category.comp_id ..)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ((z.app n).pull ..).trans (congrArg
      (fun h : F.obj m ⟶ X => X.pull (Topology.Prism.simplexFunctor.map f.unop) (h.on x)) e)

variable {P : Topology.Prism} {a : ArrayIdx} {F : Δo ⥤ ArraySystem}

lemma compatible (z : F ⟶ (const _).obj X) {m n : Δo} (f : m ⟶ n)
    (x : (F.obj m).atP P a) :
    (z.app n).on ((F.map f).on x) = (z.app m).on x :=
  congrArg (fun h : F.obj m ⟶ X => h.on x) ((z.naturality f).trans (Category.comp_id ..))

def lifts (z : F ⟶ (const _).obj X) (y : X.atP P a) : SmallSSet where
  obj n := {x : (F.obj n).atP P a // (z.app n).on x = y}
  map f := ↾fun x => ⟨(F.map f).on x.val, (compatible z f x.val).trans x.property⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (F.map _).on x.val = x.val
    rw [F.map_id]; rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change (F.map _).on x.val = (F.map g).on ((F.map f).on x.val)
    rw [F.map_comp]; rfl

end ArraySystem

structure GridResolution (X : ArraySystem) where
  F : Δo ⥤ ArraySystem
  aug : F ⟶ (const _).obj X
  form (k : Δo) : GridSplitting (F.obj k)
  resolves (a : ArrayIdx) : WeakEq (ArraySystem.realize aug a)

structure AtomicGrid (v : ArrayAction) (A : Atom) extends GridResolution v.labeledLayouts where
  atom (k : Δo) (x : (F.obj k).atP Topology.Prism.unit (1, 1)) :
    (form k).GeneratingRow x → A.test _ (((aug.app k).on x).cast (0, 0))

variable {K : Type} {X : ChargedArrays K}

structure CouponGrid (b : ElementaryCoupons X) extends GridResolution X.toArraySystem where
  singleCoupon {P} (k : Δo) (x : (F.obj k).atP P (1, 1)) (c : K) :
    (form k).GeneratingRow x → c ∈ X.charge ((aug.app k).on x) (0, 0) →
      b.SingleCoupon c ((aug.app k).on x)
  split {P l n} (k : Δo) (g : VerticalBar (Height P) l n)
      (x : (F.obj k).atP P (1, l)) (c : K) :
    g.Full → (form k).Row x →
    b.SingleCoupon c (X.act (.rows _ 1 g) ((aug.app k).on x)) →
      b.SingleCoupon c ((aug.app k).on x)
  generatingRow_of_singleCoupon {P} (k : Δo) (x : (F.obj k).atP P (1, 1)) (c : K) :
    (form k).Row x → b.SingleCoupon c ((aug.app k).on x) → (form k).GeneratingRow x
  contract {P n} (c : K) (i : Fin n) (t : Inner P) :
    WeakEq (Limits.terminal.from (ArraySystem.lifts aug (b.elementaryCoupon c i t)))

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG SpatialAlgebra

variable {K : Type}

namespace Charge

variable {I : Type} {m : I → Multiset K}

theorem nodup_le {s t : Multiset K} (h : t.Nodup) (e : s ≤ t) : s.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h ⊢
  exact fun k => (Multiset.le_iff_count.mp e k).trans (h k)

theorem right [Fintype I] (h : (∑ i, m i).Nodup)
    {i j : I} {k : K} (a : k ∈ m i) (b : k ∈ m j) : i = j := by
  classical
  by_contra ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Multiset.nodup_add] at h
  exact (Multiset.disjoint_left.mp h.2.2) a
    (Multiset.mem_sum.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩, b⟩)

theorem nodup (h : ∀ i, (m i).Nodup)
    (d : ∀ i j k, k ∈ m i → k ∈ m j → i = j) (S : Finset I) :
    (∑ i ∈ S, m i).Nodup := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Multiset.nodup_add]
    refine ⟨h i, ih, Multiset.disjoint_left.mpr (fun {k} a b => ?_)⟩
    obtain ⟨j, hj, b⟩ := Multiset.mem_sum.mp b
    obtain rfl := d i j k a b
    exact hi hj

def ofSet [Finite K] (s : Set K) := s.toFinite.toFinset.val

theorem ofSet_nodup [Finite K] (s : Set K) : (ofSet s).Nodup := Finset.nodup _

theorem mem_ofSet [Finite K] (s : Set K) (k : K) : k ∈ ofSet s ↔ k ∈ s :=
  Set.Finite.mem_toFinset _

end Charge

namespace ChargedArrays
variable (X : ChargedArrays K) {P : Topology.Prism} {a : ArrayIdx}

/-- Transfer charges along any `ArraySystem` hom. -/
def via {Y : ArraySystem} (f : Y ⟶ X.toArraySystem) : ChargedArrays K where
  toArraySystem := Y
  charge y := X.charge (f.on y)
  charge_pull r y := by rw [f.pull, X.charge_pull]
  charge_act g y j := by rw [f.act, X.charge_act]

def distinctLabels : ArraySystem.Stable X.toArraySystem where
  holds x := (X.total x).Nodup
  pull _ _ h := by rw [total_pull]; exact h
  act _ _ h := Charge.nodup_le h (X.total_le ..)

abbrev distinct := X.via X.distinctLabels.inc

end ChargedArrays

namespace ElementaryCoupons
variable {X : ChargedArrays K} (b : ElementaryCoupons X) {P : Topology.Prism} {n : ℕ}

lemma charge_eq_zero (c : K) (i : Fin n) (t : Inner P) (j)
    (ne : j ≠ (0, i)) :
    X.charge (b.elementaryCoupon c i t) j = 0 := by
  rcases j with ⟨w, j⟩
  obtain rfl : w = 0 := @Subsingleton.elim (Fin 1) _ _ _
  exact b.off_charge c i t j fun e => ne (by rw [e])

lemma total (c : K) (i : Fin n) (t : Inner P) :
    X.total (b.elementaryCoupon c i t) = {c} := by
  rw [ChargedArrays.total, Finset.sum_eq_single_of_mem (0, i) (Finset.mem_univ _) (fun j _ =>
    b.charge_eq_zero c i t j), b.at_charge]

def elementaryDistinct (c : K) (i : Fin n) (t : Inner P) :
    X.distinct.atP P (1, n) :=
  ⟨b.elementaryCoupon c i t, by
    change (X.total _).Nodup
    rw [b.total]
    exact Multiset.nodup_singleton _⟩

def center (c : K) : X.distinct.atP Topology.Prism.unit (1, 1) :=
  b.elementaryDistinct c 0 (Inner.middle _)

end ElementaryCoupons

abbrev terminalMap (P : Topology.Prism) : P ⟶ Topology.Prism.unit :=
  Topology.Prism.const P Topology.Prism.unit.point

abbrev constantColors (c : K → EdgeColor Topology.Prism.unit) (P : Topology.Prism) :=
  fun k => (c k).pull (terminalMap P)

theorem terminalMap_eq {P} (r : P ⟶ Topology.Prism.unit) : r = terminalMap P :=
  Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..

/-- Labeled array with a disjoint-context term at each cell. -/
structure TermArray (c : K → EdgeColor Topology.Prism.unit) (P : Topology.Prism)
    (a : ArrayIdx) where
  layout : Layout P a
  operation : ∀ i, Operation (constantColors c P) (layout.edgeColor i)
  disjointUses : DisjointUses operation

namespace TermArray
variable {c : K → EdgeColor Topology.Prism.unit} {P Q : Topology.Prism} {a b d : ArrayIdx}

lemma ext (x y : TermArray c P a) (e : x.layout = y.layout)
    (n : e ▸ x.operation = y.operation) : x = y := by
  cases x; cases y
  dsimp at *
  cases e
  cases n
  rfl

def pull (x : TermArray c P a) (r : Q ⟶ P) : TermArray c Q a :=
  ⟨x.layout.pull r, fun i => (x.operation i).pull r, x.disjointUses⟩

def act (v : ArrayAction) (f : BarFamily P a b) (x : TermArray c P a) : TermArray c P b :=
  ⟨v.act f x.layout, fun j => (v.induce (f := f) rfl j).sub x.operation x.disjointUses,
    OperationOps.disjointUses_sub (v.disjointUses _) x.disjointUses⟩

lemma act_eq {v : ArrayAction} {f : BarFamily P a b} {x : TermArray c P a} {y : TermArray c P b}
    (e : v.Acts f x.layout y.layout) :
    act v f x = y ↔ ∀ j, (v.induce e j).sub x.operation x.disjointUses = y.operation j := by
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · subst y; rfl
  · rcases y with ⟨l, n, a⟩
    change v.act _ _ = l at e
    subst l
    exact ext _ _ rfl (funext h)

def arraySystem (v : ArrayAction) (c : K → EdgeColor Topology.Prism.unit) : ArraySystem where
  atP := TermArray c
  pull r x := x.pull r
  act := act v
  pull_id _ := rfl
  pull_pull _ _ _ := rfl
  act_id x :=
    (act_eq (v.act_id x.layout)).mpr fun j => by rw [v.induce_id, Operation.var_sub]

  act_act g f x := by
    have a : v.Acts f x.layout (act v f x).layout := rfl
    have b : v.Acts g _ (act v g (act v f x)).layout := rfl
    symm
    refine (act_eq (a.seq b)).mpr fun j => ?_
    rw [v.seq a b (v.disjointUses a)]
    exact (v.induce b j).sub_sub _ _ _ _ (act v f x).disjointUses
  pull_act r f x := by
    have a : v.Acts f x.layout (act v f x).layout := rfl
    symm
    refine (act_eq (a.pull r)).mpr fun j => ?_
    rw [v.pull]
    exact ((v.induce a j).pull_sub ..).symm

section
variable [Finite K]

def charge (x : TermArray c P a) (i) := Charge.ofSet (x.operation i).used

lemma mem_charge (x : TermArray c P a) (i) (k : K) :
    k ∈ x.charge i ↔ k ∈ (x.operation i).used := Charge.mem_ofSet ..

lemma nodup (x : TermArray c P a) (s : Finset (Cell a)) :
    (∑ i ∈ s, x.charge i).Nodup :=
  Charge.nodup (fun _ => Charge.ofSet_nodup _) (fun i j k a b =>
    x.disjointUses ((x.mem_charge i k).mp a) ((x.mem_charge j k).mp b)) s

def chargedArrays (v : ArrayAction) (c : K → EdgeColor Topology.Prism.unit) : ChargedArrays K where
  toArraySystem := arraySystem v c
  charge := charge
  charge_pull _ _ := rfl
  charge_act f x j := by
    refine ((Charge.ofSet_nodup _).ext (nodup x _)).mpr fun k => ?_
    rw [Charge.mem_ofSet]
    change k ∈ ((v.induce (f := f) rfl j).sub (operation x) (disjointUses x)).used ↔ _
    simp [Operation.used_sub, v.used, Multiset.mem_sum, mem_charge]

end

def Variable (x : TermArray c P (1, 1)) (k : K) :=
  ∃ e : constantColors c P k = x.layout.edgeColor (0, 0),
    x.operation (0, 0) = selectOperation (constantColors c P) k _ e

end TermArray

variable [Finite K]

structure CouponResolution (v : ArrayAction) (c : K → EdgeColor Topology.Prism.unit) where
  X : ChargedArrays K
  elementaryCoupons : ElementaryCoupons X
  gridResolution : CouponGrid elementaryCoupons
  termArray : X.distinct.toArraySystem ⟶ TermArray.arraySystem v c
  charge {P a} (x : X.distinct.atP P a) :
    TermArray.charge (termArray.on x) = X.charge x.val
  realizes (a : ArrayIdx) : WeakEq ((ArraySystem.nat termArray).app a)
  path (k : K) :
    ∃ x : TermArray c Topology.Prism.interval (1, 1),
      (x.pull (Topology.Prism.const Topology.Prism.unit 0)).Variable k ∧
      x.pull (Topology.Prism.const Topology.Prism.unit 1) = termArray.on (elementaryCoupons.center k)

end

end OAI.Geometry.Skein.CouponArray

/-! Propagation from the identity arrow in the coupon criterion. -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SimplexCategory

private lemma nonempty_map_discrete {T : Type} {X Y : SmallSSet} (f : DerivedHom X Y) :
    Nonempty (Y ⟶ nerve (Discrete T)) → Nonempty (X ⟶ nerve (Discrete T)) := by
  induction f using DerivedHom.induct with
  | arr g => exact Nonempty.map (g ≫ ·)
  | rev h =>
    rintro ⟨g⟩
    let : Groupoid (Discrete T) := Groupoid.ofIsGroupoid
    obtain ⟨a, -⟩ :=
      (h (nerve (Discrete T))
          (AlgebraicTopology.SimplicialSet.Lifting.GroupoidNerve.kanComplex_nerve _)).2
        (Quot.mk _ g)
    induction a using Quot.inductionOn with
    | _ u => exact ⟨u⟩
  | comp _ _ h k => exact fun x => h (k x)

private def discreteFunctor : Type ⥤ Cat where
  obj T := Cat.of (Discrete T)
  map f := (Discrete.functor (fun i => Discrete.mk (f i))).toCatHom

lemma propagate {I : Type} [SmallCategory I] (W : MorphismProperty I) (i : I)
    (test : ∀ (X : I ⥤ SmallSSet), (∀ ⦃a b⦄ (f : a ⟶ b), W f → WeakEq (X.map f)) →
      ∀ (C : SmallSSet) (p : DerivedHom ((Functor.const _).obj C) X), IsHolim p → IsIso (hoEval i p))
    (P : I → Prop) (hi : P i)
    (forward : ∀ ⦃a b⦄, (a ⟶ b) → P a → P b)
    (back : ∀ ⦃a b⦄ (f : a ⟶ b), W f → P b → P a) (j : I) :
    P j := by
  let Y : I ⥤ Type := {
    obj a := PLift (P a)
    map f := ↾(fun x => ⟨forward f x.down⟩)
    map_id _ := by ext; apply Subsingleton.elim
    map_comp _ _ := by ext; apply Subsingleton.elim
  }
  let X := Y ⋙ discreteFunctor ⋙ nerveFunctor
  obtain ⟨C, p, h⟩ := ExtendsRight.cone X
  have : IsIso (hoEval i p) := by
    refine test X ?_ C p h
    intro a b f w
    have : IsIso (Y.map f) :=
      (isIso_iff_bijective _).mpr ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun y => ⟨⟨back f w y.down⟩, Subsingleton.elim _ _⟩⟩
    exact WeakEq.iso ((discreteFunctor ⋙ nerveFunctor).map (Y.map f))
  obtain ⟨g⟩ := nonempty_map_discrete (T := PLift (P j)) (inv (hoEval i p) ≫ hoEval j p) ⟨𝟙 _⟩
  let x : Discrete (PLift (P i)) := ⟨⟨hi⟩⟩
  exact (nerveEquiv (g.app (Opposite.op (SimplexCategory.mk 0)) (nerveEquiv.symm x))).as.down

namespace MarkedArrays

variable {v : ArrayAction} {H : Decoration}

lemma CouponCriterion.spread (r : CouponCriterion v H)
    (P : MorphismProperty (ActiveCat (RectangleIndex H)))
    (id : ∀ x, P (𝟙 x))
    (forward : ∀ ⦃x y z⦄ (a : x ⟶ (profileStructure v H).obj y) (f : y ⟶ z),
      P a → P (a ≫ (profileStructure v H).map f))
    (back : ∀ ⦃x y z⦄ (a : x ⟶ (profileStructure v H).obj y) (f : y ⟶ z),
      W v H f → P (a ≫ (profileStructure v H).map f) → P a)
    (I : FiniteIndex) (w : LayoutFamily Topology.Prism.unit (ArrayFamily.band I))
    (x : ActiveCat (MarkedContext v H))
    (a : (profileStructure v H).obj ⟨MarkedContext.band v H Topology.Prism.unit I w⟩ ⟶
        (profileStructure v H).obj x) :
    P a := by
  let L : ActiveCat (MarkedContext v H) := ⟨MarkedContext.band v H Topology.Prism.unit I w⟩
  let w' :
      MorphismProperty (StructuredArrow ((profileStructure v H).obj L) (profileStructure v H)) :=
    fun _ _ f => W v H f.right
  refine propagate w'
    (StructuredArrow.mk (Y := L) (𝟙 _)) (r I w)
    (fun t => P t.hom) (id _) ?_ ?_ (StructuredArrow.mk (Y := x) a)
  · intro g h f
    rw [← StructuredArrow.w f]
    exact forward _ _
  · intro g h f k
    rw [← StructuredArrow.w f]
    exact back _ _ k

end MarkedArrays

open MarkedContext ArrayFamily SpatialAlgebra

private lemma narrow (a : EdgeColor Topology.Prism.unit) {n : ℕ}
    (c : Fin n → EdgeColor Topology.Prism.unit) (e : n = 1) (h : ∀ i, c i = a) :
    Index.atCell ⟨n, c⟩ = SpatialAlgebra.singleton a := by
  subst n; rw [show c = fun _ => a from funext h]

lemma MarkedContext.exists_band_singleton (v : ArrayAction) (a : EdgeColor Topology.Prism.unit) :
    ∃ I x, (MarkedContext.band v .plain Topology.Prism.unit I x).profile =
      SpatialAlgebra.singleton a := by
  obtain ⟨z, hz⟩ := (v.single _).2 a
  let I := FiniteIndex.fin 1
  let l := MarkedContext.band v .plain Topology.Prism.unit I (fun _ => z)
  let u : l.Pos ≃ Fin 1 :=
    l.positionEquiv.trans ((Equiv.Set.univ _).trans (bandCells I).symm)
  have e : l.width = 1 := by simpa [MarkedContext.Pos] using Nat.card_congr u
  refine ⟨I, (fun _ => z), narrow a _ e (fun i => ?_)⟩
  change z.edgeColor (l.selectedCell i).2 = _
  exact (congrArg z.edgeColor (unique_pin _)).trans hz

end

end OAI.Geometry.Skein.CouponArray
