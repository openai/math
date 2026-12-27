module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartFaces

/-!
# Čech product incidence signs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat

open CategoryTheory Category Limits Preadditive HomologicalComplex

variable {I J K : Type*}

def Chart.pre (f : I → J) (x : Chart J) : Chart I := ⟨fun i => x (f i)⟩

/-- Disjoint union of axes. -/
structure Partition (I J K : Type*) [LinearOrder I] [LinearOrder J] [LinearOrder K] where
  l : I ↪o K
  r : J ↪o K
  ne (i j) : l i ≠ r j
  cover (k) : (∃ i, l i = k) ∨ (∃ j, r j = k)

namespace Partition
variable [LinearOrder I] [LinearOrder J] [LinearOrder K]
  (p : Partition I J K)

abbrev flip : Partition J I K where
  l := p.r
  r := p.l
  ne _ _ := (p.ne _ _).symm
  cover k := (p.cover k).symm

abbrev L := Chart.pre p.l
abbrev R := Chart.pre p.r

@[elab_as_elim]
lemma cases {P : K → Prop} (k : K) (l : ∀ i, P (p.l i)) (r : ∀ j, P (p.r j)) : P k := by
  rcases p.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact l i
  · exact r j

lemma le {x y} : x ≤ y ↔ p.L x ≤ p.L y ∧ p.R x ≤ p.R y :=
  ⟨fun h => ⟨fun i => h (p.l i), fun j => h (p.r j)⟩, fun h k => p.cases k h.1 h.2⟩

lemma glue {α : Type*} (f : I → α) (g : J → α) :
    ∃ h : K → α, (∀ i, h (p.l i) = f i) ∧ (∀ j, h (p.r j) = g j) := by
  have e (k) : ∃ a, (∀ i, p.l i = k → a = f i) ∧ (∀ j, p.r j = k → a = g j) := by
    refine p.cases k (fun i => ?_) (fun j => ?_)
    · exact ⟨f i, fun _ e => congrArg f (p.l.injective e).symm,
        fun _ e => (p.ne _ _ e.symm).elim⟩
    · exact ⟨g j, fun _ e => (p.ne _ _ e).elim,
        fun _ e => congrArg g (p.r.injective e).symm⟩
  choose h l r using e
  exact ⟨h, fun _ => l _ _ rfl, fun _ => r _ _ rfl⟩

abbrev split : SplitCell (Chart I) (Chart J) (Chart K) where
  i := p.L
  j := p.R
  le := p.le
  bij := by
    constructor
    · intro x y e
      obtain ⟨a,b⟩ := Prod.mk.inj e
      exact le_antisymm (p.le.mpr ⟨a.le,b.le⟩) (p.le.mpr ⟨a.ge,b.ge⟩)
    · rintro ⟨x,y⟩
      obtain ⟨f,a,b⟩ := p.glue x y
      exact ⟨⟨f⟩, Prod.ext (Chart.ext' a) (Chart.ext' b)⟩

def Asc : Prop := ∀ i j, p.l i < p.r j

variable {x y : Chart K}

lemma step {i} :
    Chart.Step (p.l i) x y ↔ Chart.Step i (p.L x) (p.L y) ∧ p.R x = p.R y := by
  constructor
  · intro h
    exact ⟨⟨h.ne,h.eq, fun _ e => h.other _ (fun z => e (p.l.injective z))⟩,
      Chart.ext' fun j => h.other _ (p.ne _ _).symm⟩
  · rintro ⟨h,e⟩
    refine ⟨h.ne,h.eq,fun k => p.cases k ?_ ?_⟩
    · intro m w
      exact h.other m (mt (congrArg p.l) w)
    · intro j _
      exact congrArg (fun z : Chart J => z j) e

lemma card (s : Finset K) (u : Finset I) (v : Finset J)
    (l : ∀ i, p.l i ∈ s ↔ i ∈ u) (r : ∀ j, p.r j ∈ s ↔ j ∈ v) :
    s.card = u.card + v.card := by
  have : s = u.map p.l.toEmbedding ∪ v.map p.r.toEmbedding := by
    ext k
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    constructor
    · refine p.cases k ?_ ?_
      · exact fun i h => Or.inl ⟨i,(l i).mp h,rfl⟩
      · exact fun j h => Or.inr ⟨j,(r j).mp h,rfl⟩
    · rintro (⟨i,h,rfl⟩|⟨j,h,rfl⟩)
      · exact (l i).mpr h
      · exact (r j).mpr h
  rw [this, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  simp only [Finset.disjoint_left, Finset.mem_map]
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,w⟩
  exact p.ne _ _ w.symm


variable [Finite I] [Finite J] [Finite K]

lemma deg (x) :
    (cech K).deg x = (cech I).deg (p.L x) + (cech J).deg (p.R x) := by
  simp only [cech_deg, ← Nat.cast_add, Nat.cast_inj]
  apply p.card <;> intro <;> simp only [Chart.mem_both] <;> rfl

variable {p} (a : p.Asc)
include a

omit [Finite J] in
lemma earlier_l (x i) :
    ((x : Chart K).both.filter (· < p.l i)).card =
      ((p.L x).both.filter (· < i)).card := by
  rw [p.card _ ((p.L x).both.filter (· < i)) ∅, Finset.card_empty, add_zero]
  · intro i
    simp only [Finset.mem_filter, Chart.mem_both, OrderEmbedding.lt_iff_lt]
    rfl
  · intro j
    simp [(a i j).not_gt]

lemma earlier_r (x j) :
    ((x : Chart K).both.filter (· < p.r j)).card =
      (p.L x).both.card + ((p.R x).both.filter (· < j)).card := by
  apply p.card
  · intro i
    simp only [Finset.mem_filter, Chart.mem_both, a i j, and_true]
    rfl
  · intro j
    simp only [Finset.mem_filter, Chart.mem_both, OrderEmbedding.lt_iff_lt]
    rfl


lemma joined : p.split.Joined (cech I) (cech J) (cech K) where
  deg := p.deg
  inc x y := by
    change _ = ((cech _).prod (cech _)).inc ⟨p.L x,p.R x⟩ ⟨p.L y,p.R y⟩
    by_cases h : (cech K).inc x y = 0
    · rw [h]
      by_cases r : p.R x = p.R y
      · rw [r, Cell.prod_inc_horiz]
        symm
        by_contra hn
        obtain ⟨i,hi⟩ := Chart.inc_ne_zero.mp hn
        exact (p.step.mpr ⟨hi,r⟩).inc_ne_zero h
      by_cases l : p.L x = p.L y
      · have : (cech J).inc (p.R x) (p.R y) = 0 := by
          by_contra hn
          obtain ⟨j,hj⟩ := Chart.inc_ne_zero.mp hn
          exact (p.flip.step.mpr ⟨hj,l⟩).inc_ne_zero h
        rw [l, Cell.prod_inc_vert, this, mul_zero]
      rw [Cell.prod_inc_ne _ _ l r]
    obtain ⟨k,hk⟩ := Chart.inc_ne_zero.mp h
    rcases p.cover k with ⟨i,rfl⟩|⟨j,rfl⟩
    · obtain ⟨hi,r⟩ := p.step.mp hk
      rw [r, Cell.prod_inc_horiz, hi.inc, hk.inc, earlier_l a]
      rfl
    · obtain ⟨hj : Chart.Step j (p.R x) (p.R y), l : p.L x = p.L y⟩ := p.flip.step.mp hk
      rw [l, Cell.prod_inc_vert, hj.inc, hk.inc, earlier_r a, cech_deg,
        Int.coe_negOnePow_natCast, pow_add, mul_left_comm]
      rfl

end Partition
end BSD.SharedCat


namespace BSD.SharedCat.Cech

open CategoryTheory Category Limits Preadditive HomologicalComplex

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
  [Finite I] [Finite J] [Finite K]
  {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (X : Chart I ⥤ A) (Y : Chart J ⥤ B) (Z : Chart K ⥤ C)

def entry : limit X ⟶ ((cech I).cochain X).X 0 :=
  (zeroIso X).inv ≫ ((cech I).cochain X).lowerι 0

@[reassoc]
lemma entry_π (x : Chart I) (h : (cech I).deg x = 0) :
    entry X ≫ (cech I).π X 0 x = limit.π X x := by
  rw [entry, assoc, ← sectionπ_vertex _ _ (Chart.deg_zero.mp h),
    ← zeroIso_hom_π, Iso.inv_hom_id_assoc]

variable {X Y Z} {F : BiAdd A B C}

instance lower : CochainLower ((cech I).cochain X) := ⟨0,inferInstance⟩

variable {p : Partition I J K} (a : p.flip.Asc) (g : p.split.Extern F X Y Z)

abbrev roll := g.roll (Partition.joined a)

lemma entry_product (f : F.obj (limit X) (limit Y) ⟶ limit Z)
    (h : ∀ x, f ≫ limit.π Z x =
      F.map (limit.π X (p.L x)) (limit.π Y (p.R x)) ≫ (g.app x).hom) :
    F.map (entry X) (entry Y) ≫ F.boxι _ _ 0 0 0 rfl ≫ (roll a g).hom.f 0 =
      f ≫ entry Z := by
  refine Cell.π_ext _ _ (fun x hx => ?_)
  have d := (p.deg x).symm.trans hx
  have l := Chart.deg_nonneg (p.L x)
  have r := Chart.deg_nonneg (p.R x)
  rw [assoc, assoc, assoc, roll, SplitCell.Extern.roll_hom,
    zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
    BiAdd.comp_map_assoc, entry_π X (p.L x) (by omega), entry_π Y (p.R x) (by omega),
    entry_π Z _ hx, h]

end BSD.SharedCat.Cech

end OAI.NumberTheory.BirchSwinnertonDyer
