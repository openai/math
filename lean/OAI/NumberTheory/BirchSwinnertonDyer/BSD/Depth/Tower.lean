module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat

/-!
# Tower realizations

A tower is a bounded-product-like realization of a depth sequence.
Here we axiomatize the formal properties and the notion of an operator
between towers *emitted* by a matrix. The row condition is important:
injections need not be jointly epic (think of bounded products).
Normal rows, i.e. those given by the sum over input columns, give a
simple compositional calculus. They let us use identity, diagonal and
decaying operators together.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth

universe v u

class HasTower (C : Type u) [Category.{v} C] [Preadditive C] where
  obj (X : DSeq C) : C
  π (X : DSeq C) (x : X.ι) : obj X ⟶ X.obj x
  inj (X : DSeq C) (x : X.ι) : X.obj x ⟶ obj X
  self (X : DSeq C) (x : X.ι) : inj X x ≫ π X x = 𝟙 _
  ne (X : DSeq C) {x y : X.ι} (h : x ≠ y) : inj X x ≫ π X y = 0
  ext (X : DSeq C) {A : C} {f g : A ⟶ obj X}
    (h : ∀ x, f ≫ π X x = g ≫ π X x) : f = g

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasTower C]

namespace DSeq

variable (X : DSeq C)

abbrev tower : C := HasTower.obj X

def tπ (x : X.ι) : X.tower ⟶ X.obj x := HasTower.π X x

def tι (x : X.ι) : X.obj x ⟶ X.tower := HasTower.inj X x

@[reassoc (attr := simp)] lemma tι_tπ (x : X.ι) :
    X.tι x ≫ X.tπ x = 𝟙 _ :=
  HasTower.self ..

@[reassoc] lemma tι_tπ_ne {x y : X.ι} (h : x ≠ y) :
    X.tι x ≫ X.tπ y = 0 :=
  HasTower.ne _ h

lemma tower_ext {A : C} {f g : A ⟶ X.tower}
    (h : ∀ x, f ≫ X.tπ x = g ≫ X.tπ x) : f = g :=
  HasTower.ext X h

variable [Linear ℝ C] (p : X.ι → ℝ)

def rProj (x : X.ι) : X.tower ⟶ X.obj x :=
  Real.exp (p x) • X.tπ x

def rIn (x : X.ι) : X.obj x ⟶ X.tower :=
  Real.exp (-p x) • X.tι x

@[reassoc (attr := simp)] lemma rIn_proj (x : X.ι) :
    X.rIn p x ≫ X.rProj p x = 𝟙 _ := by
  rw [rIn, rProj, Linear.smul_comp, Linear.comp_smul, tι_tπ, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

@[reassoc] lemma rIn_proj_ne {x y : X.ι} (h : x ≠ y) :
    X.rIn p x ≫ X.rProj p y = 0 := by
  rw [rIn, rProj, Linear.smul_comp, Linear.comp_smul, tι_tπ_ne _ h, smul_zero, smul_zero]

@[reassoc] lemma proj_rIn (x : X.ι) :
    X.rProj p x ≫ X.rIn p x = X.tπ x ≫ X.tι x := by
  rw [rProj, rIn, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

lemma tower_ext' {A : C} {f g : A ⟶ X.tower}
    (h : ∀ x, f ≫ X.rProj p x = g ≫ X.rProj p x) : f = g := by
  refine X.tower_ext fun x => smul_right_injective _ (Real.exp_pos (p x)).ne' ?_
  simpa only [rProj, Linear.comp_smul] using h x

end DSeq

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {X Y Z : DSeq C}

/-- Row continuous under finite tower truncation. -/
def NormalRow (X : DSeq C) {A : C} (f : X.tower ⟶ A) : Prop :=
  HasSum (fun x => X.tπ x ≫ X.tι x ≫ f) f

/-- Normality under passage to limits (e.g., for tower cost
categories). -/
class TowerClosed (C : Type u) [Category.{v} C] [Preadditive C] [HasTower C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] : Prop where
  isClosed (X : DSeq C) (A : C) : IsClosed {f : X.tower ⟶ A | NormalRow X f}

namespace NormalRow

variable {A B : C} {f g : X.tower ⟶ A}

lemma zero : NormalRow X (0 : X.tower ⟶ A) := by simp [NormalRow]

lemma hasSum (h : NormalRow X f) :
    HasSum (fun x => X.tπ x ≫ X.tι x ≫ f) f :=
  h

lemma hasSum' [Linear ℝ C] (h : NormalRow X f) (p : X.ι → ℝ) :
    HasSum (fun x => X.rProj p x ≫ X.rIn p x ≫ f) f := by
  simpa only [DSeq.proj_rIn_assoc] using h.hasSum

variable [IsTopCat C]

lemma add (h : NormalRow X f) (h' : NormalRow X g) :
    NormalRow X (f + g) := by
  simpa only [NormalRow, Preadditive.comp_add] using h.hasSum.add h'.hasSum

lemma post (h : NormalRow X f) (g : A ⟶ B) :
    NormalRow X (f ≫ g) := by
  simpa only [NormalRow, Category.assoc] using h.hasSum.post g

lemma sum {I : Type*} {f : I → (X.tower ⟶ A)} (h : ∀ i, NormalRow X (f i))
    (s : Finset I) : NormalRow X (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

lemma of_sum [TowerClosed C] {I : Type*} {f : I → (X.tower ⟶ A)}
    (h : ∀ i, NormalRow X (f i)) (hs : HasSum f g) : NormalRow X g :=
  (TowerClosed.isClosed X A).mem_of_tendsto hs (Filter.Eventually.of_forall (sum h))

end NormalRow

variable [Linear ℝ C]

/-- The operator `f` realizes `F` from log radii `p` to `q`,
with summed rows. -/
def Emits (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) (f : X.tower ⟶ Y.tower) : Prop :=
  ∀ y, HasSum (fun x => X.rProj p x ≫ F y x) (f ≫ Y.rProj q y)

/-- Realizing operator, if it exists (else defaults to zero). -/
def Mat.emit (F : Mat X Y) (p : X.ι → ℝ) (q : Y.ι → ℝ) : X.tower ⟶ Y.tower := by
  classical
  exact if h : ∃ f, Emits F p q f then h.choose else 0

namespace Emits

variable {F F' : Mat X Y} {G : Mat Y Z}
    {p : X.ι → ℝ} {q : Y.ι → ℝ} {r : Z.ι → ℝ}
    {f f' : X.tower ⟶ Y.tower} {g : Y.tower ⟶ Z.tower}

lemma hasSum (h : Emits F p q f) (y : Y.ι) :
    HasSum (fun x => X.rProj p x ≫ F y x) (f ≫ Y.rProj q y) :=
  h y

lemma of_exists (h : ∃ f, Emits F p q f) : Emits F p q (F.emit p q) := by
  rw [Mat.emit, _root_.dite_eq_left h]
  exact h.choose_spec

lemma of_normal (hn : ∀ y, NormalRow X (f ≫ Y.rProj q y))
    (hg : ∀ y x, X.rIn p x ≫ f ≫ Y.rProj q y = F y x) :
    Emits F p q f := by
  intro y
  simpa only [hg] using (hn y).hasSum' p

lemma zero : Emits (0 : Mat X Y) p q 0 := by
  simp [Emits]

lemma of_pick (a : Y.ι → X.ι)
    (hz : ∀ y x, x ≠ a y → F y x = 0)
    (he : ∀ y, f ≫ Y.rProj q y = X.rProj p (a y) ≫ F y (a y)) :
    Emits F p q f := by
  intro y
  rw [he]
  exact hasSum_single (a y) (fun x hx => by rw [hz _ _ hx, Limits.comp_zero])

lemma id_of (q : X.ι → ℝ) {f : X.tower ⟶ X.tower}
    (he : ∀ x, f ≫ X.rProj q x = X.rProj p x) : Emits (Mat.id X) p q f :=
  of_pick (fun x => x) (fun _ _ h => Mat.id_ne h.symm)
    (fun _ => by rw [he, Mat.id_self, Category.comp_id])

lemma id : Emits (Mat.id X) p p (𝟙 X.tower) :=
  id_of p (fun _ => Category.id_comp _)

variable [IsTopCat C]

lemma unique (h : Emits F p q f) (h' : Emits F p q f') : f = f' :=
  Y.tower_ext' q fun y => (h y).unique (h' y)

lemma unique_of_eq (h : Emits F p q f) (h' : Emits F' p q f')
    (he : F = F') : f = f' := by subst F'; exact h.unique h'

lemma emit_eq (h : Emits F p q f) : F.emit p q = f :=
  (of_exists ⟨_,h⟩).unique h

@[reassoc] lemma get (h : Emits F p q f) (y : Y.ι) (x : X.ι) :
    X.rIn p x ≫ f ≫ Y.rProj q y = F y x := by
  rw [← ((h y).pre (X.rIn p x)).tsum_eq, tsum_eq_single x]
  · rw [DSeq.rIn_proj_assoc]
  · intro x' h
    rw [DSeq.rIn_proj_ne_assoc _ _ h.symm, Limits.zero_comp]

lemma matrix_unique (h : Emits F p q f) (h' : Emits F' p q f) : F = F' := by
  ext
  rw [← h.get, ← h'.get]

lemma normal (h : Emits F p q f) (y : Y.ι) : NormalRow X (f ≫ Y.rProj q y) :=
  (h y).congr_fun fun x => by
    rw [← h.get y x, DSeq.proj_rIn_assoc]

@[reassoc] lemma id_proj {q : X.ι → ℝ} {f : X.tower ⟶ X.tower}
    (h : Emits (Mat.id X) p q f) (x : X.ι) : f ≫ X.rProj q x = X.rProj p x := by
  rw [← (h x).tsum_eq, tsum_eq_single x]
  · rw [Mat.id_self, Category.comp_id]
  · intro x' h; rw [Mat.id_ne h.symm, Limits.comp_zero]

lemma id_mono {q : X.ι → ℝ} {f : X.tower ⟶ X.tower}
    (h : Emits (Mat.id X) p q f) : Mono f :=
  ⟨fun _ _ he => X.tower_ext' p fun x => by
    rw [← h.id_proj x, ← Category.assoc, ← Category.assoc, he]⟩

lemma add (h : Emits F p q f) (h' : Emits F' p q f') :
    Emits (F + F') p q (f + f') := by
  intro y
  simpa using (h y).add (h' y)

lemma neg (h : Emits F p q f) :
    Emits (-F) p q (-f) := by
  intro y
  simpa using (h y).neg

lemma sub (h : Emits F p q f) (h' : Emits F' p q f') :
    Emits (F - F') p q (f - f') := by
  intro y
  simpa using (h y).sub (h' y)

lemma smul (h : Emits F p q f) {R : Type*} [Semiring R] [Linear R C] (a : R) :
    Emits (a • F) p q (a • f) := by
  intro y
  simpa using (h y).const_smul a

lemma thru (h : Emits F p q f) (k : Emits G q r g) (z : Z.ι) (x : X.ι) :
    HasSum (fun y => F y x ≫ G z y)
      (X.rIn p x ≫ f ≫ g ≫ Z.rProj r z) :=
  (((k z).pre f).pre (X.rIn p x)).congr_fun fun _ => by rw [h.get_assoc]

lemma pair (h : Emits F p q f) (k : Emits G q r g) : F.Pair G :=
  fun z x => (h.thru k z x).summable

variable [TowerClosed C]

lemma comp (h : Emits F p q f) (k : Emits G q r g) :
    Emits (F.comp G) p r (f ≫ g) := by
  apply of_normal
  · intro z
    rw [Category.assoc]
    refine NormalRow.of_sum (fun y => ?_) ((k z).pre f)
    rw [← Category.assoc]
    exact (h.normal y).post _
  · intro z x
    rw [Category.assoc]
    exact (h.thru k z x).tsum_eq.symm

end Emits

@[simp] lemma Mat.emit_zero [IsTopCat C] (p : X.ι → ℝ) (q : Y.ι → ℝ) :
    (0 : Mat X Y).emit p q = 0 :=
  Emits.zero.emit_eq

@[simp] lemma Mat.emit_id [IsTopCat C] (p : X.ι → ℝ) :
    (Mat.id X).emit p p = 𝟙 _ :=
  Emits.id.emit_eq

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
