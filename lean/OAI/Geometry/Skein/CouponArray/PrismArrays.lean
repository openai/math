import OAI.Geometry.LittleDisks
import OAI.Geometry.Skein.CouponArray.Bars
import OAI.Topology.Prism

/-!
Little disks and ordered affine intervals give two directions of composition for arrays over a
prism.
-/

namespace OAI.Geometry.Skein.Coupon

noncomputable section

open _root_.CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSet Simplicial

abbrev SSet := _root_.SSet.{0}

open SSet.modelCategoryQuillen
open HomotopicalAlgebra (fibrations)

abbrev Index := ℕ × ℕ

abbrev node : Index := (1, 0)

abbrev arrow : Index := (1, 1)

def endpointIndex {n : ℕ} (k : Fin n) (i : Bool) : Fin (n+1) :=
  if i then k.succ else k.castSucc

abbrev pts (X : SSet) := X _⦋0⦌

-- Simplicial category, with designated spines.
structure Shape where
  hom : Index → Index → SSet
  mul {i j k} : hom i j ⊗ hom j k ⟶ hom i k
  unit (i) : 𝟙_ _ ⟶ hom i i
  law₀ {i j} : unit i ▷ hom i j ≫ mul = (λ_ _).hom
  law₁ {i j} : hom i j ◁ unit j ≫ mul = (ρ_ _).hom
  assoc (i j k l) :
    mul ▷ hom k l ≫ mul =
    (α_ _ _ _).hom ≫ hom i j ◁ mul ≫ mul
  src : Bool → pts (hom arrow node)
  vertex (i : Index) : Fin i.1 → Fin (i.2+1) → pts (hom i node)
  edge (i : Index) : Fin i.1 → Fin i.2 → pts (hom i arrow)
  spine i m k l :
    mul.app _ (edge i m k, src l) = vertex i m (endpointIndex k l)

structure EnrichedDiagram (S : Shape) where
  x : Index → SSet
  act {i j} : x i ⊗ S.hom i j ⟶ x j
  unit i : x i ◁ S.unit i ≫ act = (ρ_ _).hom
  assoc (i j k) :
    (@act i j) ▷ S.hom j k ≫ act =
    (α_ _ _ _).hom ≫ x i ◁ S.mul ≫ act

variable {S : Shape}

structure EnrichedNatTrans (X Y : EnrichedDiagram S) where
  app : ∀ i, X.x i ⟶ Y.x i
  natural i j :
    app i ▷ S.hom i j ≫ Y.act = X.act ≫ app j

end

end OAI.Geometry.Skein.Coupon

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open _root_.CategoryTheory LittleDisks Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

instance : Separation (LittleDisk Plane) where
  away x y := Disjoint x.closedBall y.closedBall
  away_after z x y h := by
    apply disjoint_left.mpr
    intro p l r
    exact disjoint_left.mp h ((z.closedBall_mul x _).mp l) ((z.closedBall_mul y _).mp r)
  away_before _ _ h := h.mono (LittleDisk.nest_closedBall ..) (LittleDisk.nest_closedBall ..)

instance : Separation (LittleDisk ℝ) where
  away x y := x.hi ≤ y.lo
  away_after z x y h := by
    rw [LittleDisk.hi_mul, LittleDisk.lo_mul]
    exact z.mono.monotone h
  away_before {x y} _ _ h := (x.nest_hi _).trans (h.trans (y.nest_lo _))

structure PlacementFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Topology.Prism) where
  get : P → LittleDisk E
  pp : (LittleDisk.plot E).IsPlot get

abbrev Disk := PlacementFamily Plane

abbrev Height := PlacementFamily ℝ

variable {P Q R : Topology.Prism}

namespace PlacementFamily
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma ext {f g : PlacementFamily E P} (e : ∀ p, f.get p = g.get p) : f = g := by
  cases f; cases g; cases funext e; rfl

def stationary (P : Topology.Prism) (x : LittleDisk E) : PlacementFamily E P :=
  ⟨_, .const _ P.cell x⟩

instance : One (PlacementFamily E P) := ⟨stationary P 1⟩

instance : Mul (PlacementFamily E P) where
  mul f g := ⟨fun p => f.get p * g.get p, by
    refine (f.pp.prod g.pp).map (q := fun z => z.1*z.2) (Topology.AffinePlot.Map.piece ?_)
    rintro _ _ _ _ _ _ _ ⟨a, b⟩ x hx
    exact (a x hx).mul (b x hx)⟩

instance : Monoid (PlacementFamily E P) where
  mul_one _ := ext (fun _ => mul_one _)
  one_mul _ := ext (fun _ => one_mul _)
  mul_assoc _ _ _ := ext (fun _ => mul_assoc ..)

instance : IsCancelMul (PlacementFamily E P) where
  mul_left_cancel _ _ _ h := ext (fun p => mul_left_cancel (congrArg (fun f => f.get p) h))
  mul_right_cancel _ _ _ h := ext (fun p => mul_right_cancel (congrArg (fun f => f.get p) h))

def pull (f : PlacementFamily E P) (r : Q ⟶ P) : PlacementFamily E Q :=
  ⟨_, f.pp.reindex (Topology.Prism.piecewiseLinear r)⟩

variable [Separation (LittleDisk E)]

instance : Separation (PlacementFamily E P) where
  away f g := ∀ p, away (f.get p) (g.get p)
  away_after _ _ _ h p := Separation.away_after _ (h p)
  away_before _ _ h p := Separation.away_before _ _ (h p)

def eval (p : P) : PlacementHom (PlacementFamily E P) (LittleDisk E) where
  act f := f.get p
  one := rfl
  mult _ _ := rfl
  away' h := h p

def shift (r : Q ⟶ P) : PlacementHom (PlacementFamily E P) (PlacementFamily E Q) where
  act f := f.pull r
  one := rfl
  mult _ _ := rfl
  away' h _ := h _

def based (P : Topology.Prism) : PlacementHom (LittleDisk E) (PlacementFamily E P) where
  act := stationary P
  one := rfl
  mult _ _ := rfl
  away' h _ := h

end PlacementFamily

lemma disk_away_self (x : Disk P) : ¬ away x x :=
  fun h =>
    have k : (x.get P.point).c ∈ (x.get P.point).closedBall :=
      ((x.get P.point).mem_closedBall _).mpr (by rw [sub_self, norm_zero]; exact (x.get P.point).pos.le)
    disjoint_left.mp (h P.point) k k

lemma height_away_self (x : Height P) : ¬ away x x :=
  fun h => (x.get P.point).lo_lt_hi.not_ge (h P.point)

def strict (x : Height P) : Prop :=
  ∀ p, -1 < (x.get p).lo ∧ (x.get p).hi < 1

lemma strict_mul_left (x : Height P) {y : Height P} (h : strict y) : strict (x*y) := by
  intro p
  change -1 < (x.get p * y.get p).lo ∧ (x.get p * y.get p).hi < 1
  rw [LittleDisk.lo_mul, LittleDisk.hi_mul]
  exact ⟨(x.get p).neg_one_le_lo.trans_lt ((x.get p).mono (h p).1),
    ((x.get p).mono (h p).2).trans_le (x.get p).hi_le_one⟩

abbrev BarFamily (P : Topology.Prism) := Bar (Disk P) (Height P)

abbrev PointwiseBar := Bar (LittleDisk Plane) (LittleDisk ℝ)

variable {m n : ℕ} {a b : ArrayIdx}

abbrev HorizontalBar.eval (f : HorizontalBar (Disk P) m n) (p : P) :
    HorizontalBar (LittleDisk Plane) m n :=
  f.placementHom (PlacementFamily.eval p)

abbrev VerticalBar.eval (f : VerticalBar (Height P) m n) (p : P) : VerticalBar (LittleDisk ℝ) m n :=
  f.placementHom (PlacementFamily.eval p)

abbrev Bar.eval (f : BarFamily P a b) (p : P) : PointwiseBar a b :=
  f.placementHom (PlacementFamily.eval p) (PlacementFamily.eval p)

abbrev HorizontalBar.pull (f : HorizontalBar (Disk P) m n) (r : Q ⟶ P) :
    HorizontalBar (Disk Q) m n :=
  f.placementHom (PlacementFamily.shift r)

abbrev VerticalBar.pull (f : VerticalBar (Height P) m n) (r : Q ⟶ P) : VerticalBar (Height Q) m n :=
  f.placementHom (PlacementFamily.shift r)

abbrev Bar.pull (f : BarFamily P a b) (r : Q ⟶ P) : BarFamily Q a b :=
  f.placementHom (PlacementFamily.shift r) (PlacementFamily.shift r)

lemma Bar.eval_seq {c : ArrayIdx} (f : BarFamily P a b) (g : BarFamily P b c) (p : P) :
    (f.seq g).eval p = (f.eval p).seq (g.eval p) := rfl

end

end OAI.Geometry.Skein.CouponArray

/-! ## Prism decks of arrays -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Set
open scoped Classical

section
variable {P Q R : Topology.Prism} {a b c : ArrayIdx}

lemma Bar.pull_id (f : BarFamily P a b) : f.pull (𝟙 _) = f := rfl

end

structure ArraySystem where
  atP (P : Topology.Prism) (a : ArrayIdx) : Type
  pull {P Q a} (r : Q ⟶ P) : atP P a → atP Q a
  act {P a b} (f : BarFamily P a b) : atP P a → atP P b
  pull_id {P a} (x : atP P a) : pull (𝟙 _) x = x
  pull_pull {P Q R a} (s : R ⟶ Q) (r : Q ⟶ P) (x : atP P a) :
    pull s (pull r x) = pull (s ≫ r) x
  act_id {P a} (x : atP P a) : act (.id ..) x = x
  act_act {P a b c} (g : BarFamily P b c) (f : BarFamily P a b) (x : atP P a) :
    act g (act f x) = act (f.seq g) x
  pull_act {P Q a b} (r : Q ⟶ P) (f : BarFamily P a b) (x : atP P a) :
    pull r (act f x) = act (f.pull r) (pull r x)

namespace ArraySystem

variable {X Y : ArraySystem}

structure Hom (X Y : ArraySystem) where
  on {P a} : X.atP P a → Y.atP P a
  pull {P Q a} (r : Q ⟶ P) (x : X.atP P a) : on (X.pull r x) = Y.pull r (on x)
  act {P a b} (f : BarFamily P a b) (x : X.atP P a) : on (X.act f x) = Y.act f (on x)

instance : Category ArraySystem where
  Hom := Hom
  id _ := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  comp h k := ⟨fun x => k.on (h.on x),
    fun r _ => (congrArg k.on (h.pull r _)).trans (k.pull ..),
    fun f _ => (congrArg k.on (h.act f _)).trans (k.act ..)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

structure Stable (X : ArraySystem) where
  holds {P a} : X.atP P a → Prop
  pull {P Q a} (r : Q ⟶ P) (x : X.atP P a) : holds x → holds (X.pull r x)
  act {P a b} (f : BarFamily P a b) (x : X.atP P a) : holds x → holds (X.act f x)

def Stable.cut (s : Stable X) : ArraySystem where
  atP P a := {x : X.atP P a // s.holds x}
  pull r x := ⟨_, s.pull r _ x.property⟩
  act f x := ⟨_, s.act f _ x.property⟩
  pull_id _ := Subtype.ext (X.pull_id _)
  pull_pull _ _ _ := Subtype.ext (X.pull_pull ..)
  act_id _ := Subtype.ext (X.act_id _)
  act_act _ _ _ := Subtype.ext (X.act_act ..)
  pull_act _ _ _ := Subtype.ext (X.pull_act ..)

def Stable.inc (s : Stable X) : s.cut ⟶ X :=
  ⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩

def piece (X : ArraySystem) (a : ArrayIdx) : Topology.Prismᵒᵖ ⥤ Type where
  obj P := X.atP P.unop a
  map r := ↾(X.pull r.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ (X.pull_id ·)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun _ => (X.pull_pull ..).symm)

def select (a : ArrayIdx) : ArraySystem ⥤ Topology.Prismᵒᵖ ⥤ Type where
  obj X := X.piece a
  map h := { app := fun _ => ↾h.on, naturality := fun _ _ _ =>
    ConcreteCategory.hom_ext _ _ fun _ => h.pull .. }
  map_id _ := rfl
  map_comp _ _ := rfl

end ArraySystem

open MonoidalCategory CartesianMonoidalCategory SSet Simplicial Coupon

def barHom (a b : ArrayIdx) : Coupon.SSet where
  obj n := BarFamily (Topology.Prism.simplexFunctor.obj n.unop) a b
  map r := ↾(fun f => f.pull (Topology.Prism.simplexFunctor.map r.unop))
  map_id _ := ConcreteCategory.hom_ext _ _ fun f =>
    (congrArg f.pull (Topology.Prism.simplexFunctor.map_id _)).trans (f.pull_id)
  map_comp r s := ConcreteCategory.hom_ext _ _ fun f =>
    congrArg f.pull (Topology.Prism.simplexFunctor.map_comp s.unop r.unop)

def shape : Shape where
  hom := barHom
  mul := { app := fun _ => ↾(fun x => x.1.seq x.2)
           naturality := fun _ _ _ => rfl }
  unit _ := { app := fun _ => ↾(fun _ => Bar.id ..)
              naturality := fun _ _ _ => rfl }
  law₀ := by
    intros; apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun x => x.2.id_seq
  law₁ := by
    intros; apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun x => x.1.seq_id
  assoc := by
    intros; apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun x => x.1.1.assoc ..
  src := Bar.src _ _
  vertex := Bar.vertexMap _ _
  edge := Bar.edge _ _
  spine := fun _ _ _ _ => Bar.spine ..

namespace ArraySystem

def dia (X : ArraySystem) : EnrichedDiagram shape where
  x a := Topology.Prism.simplexFunctor.op ⋙ X.piece a
  act := {
    app := fun _ => ↾(fun x => X.act x.2 x.1)
    naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (X.pull_act ..).symm
  }
  unit _ := by
    apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun _ => X.act_id _
  assoc _ _ _ := by
    apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun _ => X.act_act ..

def nat {X Y : ArraySystem} (h : X ⟶ Y) : EnrichedNatTrans X.dia Y.dia where
  app i := Functor.whiskerLeft _ ((select i).map h)
  natural _ _ := by
    apply NatTrans.ext; funext n
    exact ConcreteCategory.hom_ext _ _ fun _ => (h.act ..).symm

end ArraySystem

structure ChargedArrays (K : Type) extends ArraySystem where
  charge {P a} (x : atP P a) : Cell a → Multiset K
  charge_pull {P Q a} (r : Q ⟶ P) (x : atP P a) :
    charge (pull r x) = charge x
  charge_act {P a b} (f : BarFamily P a b) (x : atP P a) (j : Cell b) :
    charge (act f x) j = ∑ i ∈ Finset.univ.filter (f.hit · j), charge x i

/-! A little charge bookkeeping, also for other cell systems. -/

def sweep {K I J : Type} [Fintype I] (h : I → J → Prop) (m : I → Multiset K) (j : J) :
    Multiset K :=
  ∑ i ∈ Finset.univ.filter (h · j), m i

section
variable {K I J : Type} [Fintype I]

lemma sweep_input (h : I → J → Prop) (m : I → Multiset K) (j) (i) (a : h i j) :
    m i ≤ sweep h m j :=
  Finset.single_le_sum (f := m) (fun _ _ => bot_le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a⟩)

variable [Fintype J]

lemma sweep_sum (h : I → J → Prop) (m : I → Multiset K)
    (uniq : ∀ i j j', h i j → h i j' → j = j') :
    ∑ j, sweep h m j = ∑ i ∈ Finset.univ.filter (fun i => ∃ j, h i j), m i := by
  simp_rw [sweep, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next a =>
    obtain ⟨j, hj⟩ := a
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun k _ ne => ite_eq_right fun b => ne (uniq _ _ _ b hj)),
      ite_eq_left hj]
  · next a => exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun r => a ⟨k, r⟩)

lemma sweep_le (h : I → J → Prop) (m : I → Multiset K)
    (uniq : ∀ i j j', h i j → h i j' → j = j') :
    ∑ j, sweep h m j ≤ ∑ i, m i := by
  rw [sweep_sum h m uniq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => bot_le)

lemma sweep_eq (h : I → J → Prop) (m : I → Multiset K)
    (uniq : ∀ i j j', h i j → h i j' → j = j') :
    ∑ j, sweep h m j = ∑ i, m i ↔ ∀ i, m i ≠ 0 → ∃ j, h i j := by
  rw [sweep_sum h m uniq]
  constructor
  · intro e i hi
    by_contra t
    let u := Finset.univ.filter (fun i => ∃ j, h i j)
    have le : ∑ k ∈ insert i u, m k ≤ ∑ k, m k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
    rw [Finset.sum_insert (by simpa [u] using t), show ∑ k ∈ u, m k = _ from e] at le
    exact hi <| le_antisymm (le_of_add_le_add_right (le.trans_eq (zero_add _).symm)) bot_le
  · intro l
    exact Finset.sum_subset (Finset.filter_subset ..)
      (fun i ai ni => by
        by_contra t
        exact ni (Finset.mem_filter.mpr ⟨ai, l i t⟩))

end

namespace ChargedArrays
variable {K : Type}

variable (X : ChargedArrays K) {a b : ArrayIdx} {P Q : Topology.Prism}

def total (x : X.atP P a) := ∑ i, X.charge x i

lemma total_pull (r : Q ⟶ P) (x : X.atP P a) :
    X.total (X.pull r x) = X.total x := by rw [total,X.charge_pull]; rfl

lemma charge_le_total (x : X.atP P a) (i) : X.charge x i ≤ X.total x :=
  Finset.single_le_sum (f := X.charge x) (fun _ _ => bot_le) (Finset.mem_univ _)

lemma charge_sweep (f : BarFamily P a b) (x : X.atP P a) :
    X.charge (X.act f x) = sweep f.hit (X.charge x) :=
  funext (X.charge_act f x)

lemma total_le (f : BarFamily P a b) (x : X.atP P a) :
    X.total (X.act f x) ≤ X.total x := by
  rw [total, X.charge_sweep]
  exact sweep_le _ _ (fun _ _ _ => f.right)

end ChargedArrays

/-- Height interval strictly inside. -/
abbrev Inner (P : Topology.Prism) := {t : Height P // strict t}

namespace Inner

def middle (P : Topology.Prism) : Inner P := by
  refine ⟨PlacementFamily.stationary P ⟨⟨0, 1/2, by norm_num⟩, ?_⟩, fun _ => ?_⟩
  · change ‖(0 : ℝ)‖ + 1/2 ≤ 1
    norm_num
  · rw [LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq]
    change -1 < (0 : ℝ) - 1/2 ∧ (0 : ℝ) + 1/2 < 1
    norm_num

variable {P Q : Topology.Prism}

def pull (t : Inner P) (r : Q ⟶ P) : Inner Q :=
  ⟨t.val.pull r, fun _ => t.property _⟩

def act (h : Height P) (t : Inner P) : Inner P :=
  ⟨_, strict_mul_left h t.property⟩

end Inner

structure ElementaryCoupons {K : Type} (X : ChargedArrays K) where
  elementaryCoupon {P n} : K → Fin n → Inner P → X.atP P (1, n)
  at_charge {P n} (k) (i : Fin n) (t : Inner P) :
    X.charge (elementaryCoupon k i t) (0, i) = {k}
  off_charge {P n} (k) (i : Fin n) (t : Inner P) (j : Fin n) :
    i ≠ j → X.charge (elementaryCoupon k i t) (0, j) = 0
  unique {P n} (k) (i : Fin n) (t u : Inner P) :
    elementaryCoupon k i t = elementaryCoupon k i u → t = u
  pull {P Q n} (r : Q ⟶ P) (k) (i : Fin n) (t : Inner P) :
    X.pull r (elementaryCoupon k i t) = elementaryCoupon k i (t.pull r)
  rows {P n m} (f : VerticalBar (Height P) n m) (k) (i) (t : Inner P) (j) (h : f.hit i j) :
    X.act (.rows _ 1 f) (elementaryCoupon k i t) = elementaryCoupon k j (Inner.act (f.put h) t)

namespace ElementaryCoupons
variable {K : Type} {X : ChargedArrays K} (b : ElementaryCoupons X)

def SingleCoupon {P : Topology.Prism} {n} (k : K) (x : X.atP P (1, n)) : Prop :=
  ∃ i t, b.elementaryCoupon k i t = x

end ElementaryCoupons

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open _root_.CategoryTheory LittleDisks

structure DisjointTuple (M : Type) [Monoid M] [Separation M] (ι : Type) where
  get : ι → M
  separated : Pairwise fun i j => away (get i) (get j)

variable {M N : Type} [Monoid M] [Separation M] [Monoid N] [Separation N] {ι κ : Type} {m n : ℕ}

namespace DisjointTuple

lemma ext {a b : DisjointTuple M ι} (e : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b; cases funext e; rfl

def alone (x : M) [Subsingleton ι] : DisjointTuple M ι :=
  ⟨fun _ => x, fun {_ _} h => (h (Subsingleton.elim ..)).elim⟩

def placementHom (a : DisjointTuple M ι) (s : PlacementHom M N) : DisjointTuple N ι :=
  ⟨s.act ∘ a.get, fun {_ _} e => s.away' (a.separated e)⟩

def horizontalBar (a : DisjointTuple M (Fin m)) : HorizontalBar M m 1 where
  hit _ _ := True
  right_unique _ _ := Subsingleton.elim ..
  put {i _} _ := a.get i
  separated _ _ l := a.separated l

end DisjointTuple

structure OrderedTuple (M : Type) [Monoid M] [Separation M] (n : ℕ) where
  get : Fin n → M
  ordered {i j} : i < j → away (get i) (get j)

namespace OrderedTuple

lemma ext {a b : OrderedTuple M n} (e : ∀ i, a.get i = b.get i) : a = b := by
  cases a; cases b; cases funext e; rfl

def alone (x : M) : OrderedTuple M 1 :=
  ⟨fun _ => x, fun h => (h.ne (Subsingleton.elim ..)).elim⟩

def placementHom (a : OrderedTuple M n) (s : PlacementHom M N) : OrderedTuple N n :=
  ⟨s.act ∘ a.get, fun l => s.away' (a.ordered l)⟩

def verticalBar (a : OrderedTuple M n) : VerticalBar M n 1 where
  hit _ _ := True
  right_unique _ _ := Subsingleton.elim ..
  put {i _} _ := a.get i
  vertex := Fin.cases 0 (fun _ => Fin.last _)
  mono := by
    intro i j h
    cases j using Fin.cases
    · exact (le_antisymm h (Fin.zero_le _)).symm ▸ le_refl _
    · exact Fin.le_last _
  span i j := by
    rw [Subsingleton.elim j 0]
    exact iff_of_true trivial ⟨Fin.zero_le _, Fin.castSucc_lt_last i⟩
  ordered_placements _ _ l := a.ordered l

end OrderedTuple

def DisjointTuple.hitBar (a : DisjointTuple M (Fin m)) (b : OrderedTuple N n) :
    Bar M N (m, n) (1, 1) :=
  ⟨a.horizontalBar, b.verticalBar⟩

lemma DisjointTuple.hit (a : DisjointTuple M (Fin m)) (b : OrderedTuple N n) (i j) :
    (a.hitBar b).hit i j := ⟨trivial, trivial⟩

variable {P Q : Topology.Prism}

abbrev DiskTuple (P : Topology.Prism) := DisjointTuple (Disk P)

abbrev HeightTuple (P : Topology.Prism) := OrderedTuple (Height P)

namespace DisjointTuple

def eval (a : DiskTuple P ι) (p : P) : DisjointTuple (LittleDisk Plane) ι :=
  a.placementHom (PlacementFamily.eval p)

def pull (a : DiskTuple P ι) (r : Q ⟶ P) : DiskTuple Q ι := a.placementHom (PlacementFamily.shift r)

def stationary (P : Topology.Prism) (a : DisjointTuple (LittleDisk Plane) ι) : DiskTuple P ι :=
  a.placementHom (PlacementFamily.based P)

lemma eval_ext {a b : DiskTuple P ι} (e : ∀ p, a.eval p = b.eval p) : a = b :=
  ext fun i => PlacementFamily.ext fun p => congrArg (fun x => x.get i) (e p)

end DisjointTuple

namespace OrderedTuple

def eval (a : HeightTuple P n) (p : P) : OrderedTuple (LittleDisk ℝ) n :=
  a.placementHom (PlacementFamily.eval p)

def pull (a : HeightTuple P n) (r : Q ⟶ P) : HeightTuple Q n :=
  a.placementHom (PlacementFamily.shift r)

def stationary (P : Topology.Prism) (a : OrderedTuple (LittleDisk ℝ) n) : HeightTuple P n :=
  a.placementHom (PlacementFamily.based P)

end OrderedTuple

end

end OAI.Geometry.Skein.CouponArray
