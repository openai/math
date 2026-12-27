module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartFaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact

/-!
# Single-axis Čech augmentation

The patch cell is the Boolean square without the initial vertex,
shifted to degrees 0 and 1. The augmentation from the missing
vertex is a quasi-isomorphism precisely when the square is acyclic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell.Change

open _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

lemma exact_shift (K : CochainComplex C ℤ) (a i j : ℤ) (h : a+i=j) :
    (K⟦a⟧).ExactAt i ↔ K.ExactAt j := by
  rw [exactAt_iff_isZero_homology,exactAt_iff_isZero_homology]
  exact (((homologyFunctor C _ (0:ℤ)).shiftIso a i j h).app K).isZero_iff

lemma acyclic_shift (K : CochainComplex C ℤ) (a : ℤ) :
    (K⟦a⟧).Acyclic ↔ K.Acyclic :=
  ⟨fun h i => (exact_shift K a (i-a) i (by omega)).mp (h _),
    fun h i => (exact_shift K a i _ rfl).mpr (h _)⟩

lemma acyclic_total {I J : Type*} [Preorder I] [Preorder J]
    [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    {c : Cell I} {d : Cell J} {a} (u : c.Change d a) (X : ChDiagram J C) :
    (c.total (u.pull X)).Acyclic ↔ (d.total X).Acyclic :=
  (forall_congr' (fun n => exactAt_iff_of_quasiIsoAt (u.totalIso X).hom n)).trans
    (acyclic_shift _ _)

lemma acyclic_cochain {I J : Type*} [Preorder I] [Preorder J]
    {c : Cell I} {d : Cell J} [c.HasCochain C] [d.HasCochain C]
    {a} (u : c.Change d a) (X : J ⥤ C) :
    (c.cochain (u.pull X)).Acyclic ↔ (d.cochain X).Acyclic :=
  (forall_congr' (fun n => exactAt_iff_of_quasiIsoAt (u.cochainIso X).hom n)).trans
    (acyclic_shift _ _)

end Cell.Change

namespace Patch

def emb : Patch ↪o Finset Bool where
  toFun := toFinset
  inj' := by
    intro p q h
    ext b
    rw [← mem_toFinset,← mem_toFinset,h]
  map_rel_iff' := by
    intro p q
    change (∀ ⦃b⦄, b ∈ p.toFinset → b ∈ q.toFinset) ↔ _
    simp only [mem_toFinset]
    rfl

lemma range_emb (s) : s ∈ Set.range emb ↔ s ≠ ∅ := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨b,h⟩ := p.2
    exact Finset.Nonempty.ne_empty ⟨b,(p.mem_toFinset b).mpr h⟩
  · intro h
    refine ⟨⟨s,Finset.nonempty_iff_ne_empty.mpr h⟩, ?_⟩
    ext; exact mem_toFinset ..

lemma emb_upper : IsUpperSet (Set.range emb) := by
  intro s t h
  rw [range_emb,range_emb]
  exact fun hs ht => hs (Finset.subset_empty.mp (ht ▸ h))

def square := (cube Bool).offset (-1)
def cell : Cell Patch := square.pull emb emb_upper.ordConnected

lemma deg (p : Patch) : cell.deg p = p.toFinset.card + -1 := rfl
lemma inc (p q : Patch) : cell.inc p q = (cube Bool).inc p.toFinset q.toFinset := rfl

@[simp] lemma toFinset_left : left.toFinset = {false} := by ext; simp [left]
@[simp] lemma toFinset_right : right.toFinset = {true} := by ext; simp [right]
@[simp] lemma toFinset_both : both.toFinset = {false,true} := by
  ext b; cases b <;> simp [both]

@[simp] lemma deg_left : cell.deg left = 0 := by simp [deg]
@[simp] lemma deg_right : cell.deg right = 0 := by simp [deg]
@[simp] lemma deg_both : cell.deg both = 1 := by simp [deg]

lemma deg_zero (p) : cell.deg p = 0 ↔ p ≠ both := by
  rcases Patch.cases p with rfl|rfl|rfl <;> simp [left_ne_both,right_ne_both]

lemma deg_nonneg (p) : 0 ≤ cell.deg p := by
  rcases Patch.cases p with rfl|rfl|rfl <;> simp

@[simp] lemma inc_left : cell.inc left both = 1 := by
  rw [inc,toFinset_left,toFinset_both,Finset.pair_comm,cube_inc_insert (by simp)]
  decide

@[simp] lemma inc_right : cell.inc right both = -1 := by
  rw [inc,toFinset_right,toFinset_both,cube_inc_insert (by simp)]
  decide

lemma inc_weight (p) (h : p ≠ both) : cell.inc p both = weight p := by
  rcases Patch.cases p with rfl|rfl|rfl
  · simp
  · simp
  · contradiction

lemma inc_ne_zero (p q) : cell.inc p q ≠ 0 ↔ p ≠ both ∧ q = both := by
  constructor
  · intro h
    have he := cell.step h
    have := deg_nonneg p
    have : q = both := by
      by_contra g
      rw [(deg_zero q).mpr g] at he; omega
    subst q
    rw [deg_both] at he
    exact ⟨(deg_zero p).mp (by omega),rfl⟩
  · rintro ⟨h,rfl⟩
    rw [inc_weight p h]
    unfold weight
    split <;> decide

lemma initial (p) (h : p ≠ both) : square.inc ∅ p.toFinset = 1 := by
  change (cube Bool).inc ∅ p.toFinset = _
  suffices ∀ b, (cube Bool).inc ∅ {b} = 1 by
    rcases Patch.cases p with rfl|rfl|rfl
    · rw [toFinset_left]; exact this false
    · rw [toFinset_right]; exact this true
    · contradiction
  intro b
  change (cube Bool).inc ∅ (insert b ∅) = _
  rw [cube_inc_insert (by simp)]
  simp

def opening : square.Opening cell where
  v := ∅
  deg := rfl
  noInc s := by
    by_contra h
    obtain rfl := Finset.subset_empty.mp (square.le h)
    exact h (square.inc_self _)
  e := { e := emb, deg := fun _ => rfl, inc := fun _ _ => rfl }
  range := range_emb

def diagram : Patch ⥤ Finset Bool := toFinset_mono.functor

variable {C : Type*} [Category* C]

section
variable [Preadditive C] [HasFiniteBiproducts C]
  (X : ChDiagram (Finset Bool) C)

/-- Patch augmentation. -/
def aug : X.obj ∅ ⟶ cell.total (diagram ⋙ X) :=
  opening.aug X

@[reassoc]
lemma aug_π (n p) (h : p ≠ both) :
    (aug X).f n ≫ cell.totalπ _ n n p = (X.map (homOfLE (Finset.empty_subset p.toFinset))).f n := by
  refine (opening.aug_π X n p).trans ?_
  change (square.edge X ∅ p.toFinset).f n = _
  rw [square.edge_of_le _ (Finset.empty_subset _),initial p h,one_smul]


@[reassoc]
lemma aug_π_zero (n q p) (h : n ≠ q) :
    (aug X).f n ≫ cell.totalπ _ n q p = 0 :=
  opening.aug_π_zero X n q p h

variable {X} in
@[reassoc]
lemma aug_nat {Y : ChDiagram (Finset Bool) C} (a : X ⟶ Y) :
    a.app ∅ ≫ aug Y = aug X ≫ cell.totalMap (Functor.whiskerLeft diagram a) :=
  opening.aug_nat a

end

lemma quasiIso_iff [Abelian C] [HasFiniteBiproducts C]
    (X : ChDiagram (Finset Bool) C) :
    QuasiIso (aug X) ↔ ((cube Bool).total X).Acyclic :=
  (opening.quasiIso_iff X).trans ((Cell.Change.offset (cube Bool) (-1)).acyclic_total X).symm

end Patch

lemma Cube.acyclic_total_of_quasiIso {I : Type*} [LinearOrder I] [Fintype I]
    {C : Type*} [Category* C] [Abelian C]
    (X : ChDiagram (Finset I) C) (i : I)
    (h : ∀ s, i ∉ s → QuasiIso (X.map (homOfLE (Finset.subset_insert i s)))) :
    ((cube I).total X).Acyclic := by
  let e : Subsets (Finset.univ : Finset I) ≃o Finset I :=
    { toFun := Subtype.val
      invFun := fun s => ⟨s,Finset.subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let z : (cubeFr _).Change (cube I) 0 :=
    { e := e
      deg := fun _ => by rw [add_zero]; rfl
      sign := fun _ => 1
      inc := fun _ _ => by rw [Units.val_one,mul_one,one_mul]; rfl }
  rw [← z.acyclic_total X]
  have u := CubeFr.Slice.erase (Finset.mem_univ i)
  exact u.direction.total_acyclic_of_quasiIso _ (fun j => h j.val (u.absent j))

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
