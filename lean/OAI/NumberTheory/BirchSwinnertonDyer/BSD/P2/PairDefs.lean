module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory SharedCat

/-- Length of triples `u = v+w` for `u ∈ A`, `v ∈ B`, `w ∈ C`.
This expression follows directly from length rank-nullity and we use
it in place of constructing the object of triples. -/
def tripleSize {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
    [LengthLattice L] (A B C : L) : ℝ :=
  size A + size B + size C - size (A ⊔ B ⊔ C)

@[ext]
structure RectModel (L : Type*) where
  toFun : Pole × Pole → L

namespace RectModel

variable {L : Type*}

instance : CoeFun (RectModel L) (fun _ => Pole × Pole → L) := ⟨toFun⟩
variable (w : RectModel L)

def swap : RectModel L := ⟨fun D => w D.swap⟩

@[simp] lemma swap_apply (D) : w.swap D = w D.swap := rfl
@[simp] lemma swap_swap : w.swap.swap = w := rfl

/-- Rectangle test through two decrements. -/
def testOn [SemilatticeSup L] (D : Pole × Pole) (X Y : Pole) : L :=
  w (D - (X, 0)) ⊔ w (D - (0, Y))

/-- Rectangle test through ticks. -/
def test [SemilatticeSup L] (D : Pole × Pole) (x y : Tick) : L :=
  w.testOn D x.pole y.pole

/-- A subobject satisfying the tests. -/
def Passes [SemilatticeSup L] (D : Pole × Pole) (P : Rx) (A : L) : Prop :=
  A ≤ w D ∧
    (∀ x y, P.seam.Qual x y → A ≤ w.test D x y) ∧
    A ≤ w (D - P.pins)

def vanish [CompleteLattice L] (D : Pole × Pole) (p : Profile) : L :=
  w D ⊓ ⨅ x, ⨅ y, ⨅ _ : p.Qual x y, w.test D x y

def kernel [CompleteLattice L] (D : Pole × Pole) (P : Rx) : L :=
  w.vanish D P.seam ⊓ w (D - P.pins)

section Kernel

variable [CompleteLattice L] {w} {D : Pole × Pole} {p : Profile} {P : Rx} {A : L}
lemma le_vanish : A ≤ w.vanish D p ↔
    A ≤ w D ∧ ∀ x y, p.Qual x y → A ≤ w.test D x y := by
  simp [vanish]

lemma le_kernel : A ≤ w.kernel D P ↔ w.Passes D P A := by
  rw [kernel, le_inf_iff, le_vanish, Passes, and_assoc]


variable (w D p P)

lemma vanish_le : w.vanish D p ≤ w D := inf_le_left

lemma vanish_le_test {x y} (h : p.Qual x y) :
    w.vanish D p ≤ w.test D x y :=
  (le_vanish.mp le_rfl).2 _ _ h

lemma passes_kernel : w.Passes D P (w.kernel D P) := le_kernel.mp le_rfl

lemma kernel_le_vanish : w.kernel D P ≤ w.vanish D P.seam := inf_le_left
lemma kernel_le_pins : w.kernel D P ≤ w (D - P.pins) := inf_le_right
lemma kernel_le : w.kernel D P ≤ w D := (w.passes_kernel D P).1

@[simp] lemma vanish_zero : w.vanish D 0 = w D := by simp [vanish]

@[simp] lemma kernel_ofSeam : w.kernel D (Rx.ofSeam p) = w.vanish D p := by
  simpa [kernel] using inf_eq_left.mpr (w.vanish_le D p)

@[simp] lemma kernel_zero : w.kernel D 0 = w D := by simp [kernel]

end Kernel

section

variable [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

/-- The pair laws locally below a top rectangle. -/
structure HasLawBelow (r : ℝ) (D : Pole × Pole) : Prop where
  nonneg : 0 ≤ r
  lengths {E} : E ≤ D → size (w E) = r * (E.1.width⁺ * E.2.width⁺)
  meet {E E'} : E ≤ D → E' ≤ D → w E ⊓ w E' = w (E ⊓ E')

variable {w} {r : ℝ} {D D' : Pole × Pole}

namespace HasLawBelow

lemma smaller (h : w.HasLawBelow r D') (le : D ≤ D') : w.HasLawBelow r D :=
  ⟨h.nonneg, fun ha => h.lengths (ha.trans le), fun ha hb =>
    h.meet (ha.trans le) (hb.trans le)⟩

lemma mono (h : w.HasLawBelow r D) {E E'} (le : E ≤ E') (hE : E' ≤ D) :
    w E ≤ w E' := by
  rw [← inf_eq_left, h.meet (le.trans hE) hE, inf_eq_left.mpr le]

lemma swap (h : w.HasLawBelow r D) : w.swap.HasLawBelow r D.swap where
  nonneg := h.nonneg
  lengths {E} le := by
    rw [swap_apply, h.lengths ⟨le.2,le.1⟩, mul_comm E.1.width⁺]
    rfl
  meet hE hE' := h.meet ⟨hE.2,hE.1⟩ ⟨hE'.2,hE'.1⟩

end HasLawBelow
end
end RectModel

universe v u

namespace PairSheet

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (W : PairSheet C)

/-- Pair with axes swapped. -/
def swap : PairSheet C := W.reindex Prod.swap fun _ _ => rfl

lemma swap_obj (D) : W.swap.obj D = W.obj D.swap := rfl

lemma swap_cut {D E} (le : E ≤ D) :
    W.swap.cut le = (W.cut (show E.swap ≤ D.swap from ⟨le.2,le.1⟩)) := rfl

@[simp] lemma swap_swap : W.swap.swap = W := rfl

/-- Cut model at a rectangle. -/
def model (D : Pole × Pole) : RectModel (Subobject (W.obj D)) :=
  ⟨fun E => W.cut (inf_le_right : E ⊓ D ≤ D)⟩

lemma model_eq_cut {E D : Pole × Pole} (le : E ≤ D) :
    W.model D E = W.cut le :=
  W.cut_congr _ le (inf_eq_left.mpr le)

@[simp] lemma model_self (D) : W.model D D = ⊤ :=
  (W.model_eq_cut le_rfl).trans (W.cut_refl _)

lemma model_swap (D) : W.swap.model D = (W.model D.swap).swap := rfl

/-- Lowering by a specified decrement (clips negative components). -/
def lower (D A : Pole × Pole) : Subobject (W.obj D) :=
  W.model D (D - A)

lemma lower_eq_cut (D A : Pole × Pole) (h : 0 ≤ A) :
    W.lower D A = W.cut (show D - A ≤ D from sub_le_self _ h) :=
  W.model_eq_cut _

@[simp] lemma lower_zero (D : Pole × Pole) : W.lower D 0 = ⊤ := by simp [lower]

def testOn (D : Pole × Pole) (X Y : Pole) : Subobject (W.obj D) :=
  W.lower D (X,0) ⊔ W.lower D (0,Y)

def test (D : Pole × Pole) (x y : Tick) : Subobject (W.obj D) :=
  W.testOn D x.pole y.pole

lemma test_eq (D : Pole × Pole) (x y : Tick) :
    W.test D x y =
      W.cut (show D - (x.pole,0) ≤ D from sub_le_self _ ⟨x.nonneg,le_rfl⟩) ⊔
      W.cut (show D - (0,y.pole) ≤ D from sub_le_self _ ⟨le_rfl,y.nonneg⟩) := by
  rw [test, testOn, W.lower_eq_cut D (x.pole,0) ⟨x.nonneg,le_rfl⟩,
    W.lower_eq_cut D (0,y.pole) ⟨le_rfl,y.nonneg⟩]

section Kernel

variable [SubobjectComplete C]

def vanish (D : Pole × Pole) (p : Profile) : Subobject (W.obj D) :=
  (W.model D).vanish D p

def kernel (D : Pole × Pole) (P : Rx) : Subobject (W.obj D) :=
  (W.model D).kernel D P

lemma vanish_eq (D : Pole × Pole) (p : Profile) :
    W.vanish D p = ⨅ x, ⨅ y, ⨅ _ : p.Qual x y, W.test D x y := by
  rw [vanish, RectModel.vanish, model_self, top_inf_eq]
  rfl

lemma kernel_eq (D : Pole × Pole) (P : Rx) :
    W.kernel D P = W.vanish D P.seam ⊓ W.lower D P.pins := rfl

lemma le_vanish {W : PairSheet C} {D : Pole × Pole} {p : Profile}
    {A : Subobject (W.obj D)} :
    A ≤ W.vanish D p ↔ ∀ x y, p.Qual x y → A ≤ W.test D x y := by
  simp [vanish_eq]

lemma vanish_le_test (D : Pole × Pole) {p} {x y} (h : Profile.Qual p x y) :
    W.vanish D p ≤ W.test D x y :=
  le_vanish.mp le_rfl _ _ h

@[simp] lemma vanish_zero (D) : W.vanish D 0 = ⊤ := by simp [vanish]

@[simp] lemma kernel_ofSeam (D p) : W.kernel D (Rx.ofSeam p) = W.vanish D p :=
  (W.model D).kernel_ofSeam D p

@[simp] lemma kernel_zero (D) : W.kernel D 0 = ⊤ := by simp [kernel]

end Kernel

variable [Length C]

def HasLengths (r : ℝ) : Prop :=
  ∀ D, len (W.obj D) = r * (D.1.width⁺ * D.2.width⁺)

def HasLengthsBelow (r : ℝ) (D : Pole × Pole) : Prop :=
  ∀ E ≤ D, len (W.obj E) = r * (E.1.width⁺ * E.2.width⁺)

lemma HasLengths.below {W : PairSheet C} {r} (h : W.HasLengths r) (D) :
    W.HasLengthsBelow r D := fun E _ => h E

lemma HasLengths.swap {W : PairSheet C} {r} (h : W.HasLengths r) :
    W.swap.HasLengths r := by
  intro D
  rw [swap_obj, h, mul_comm D.1.width⁺]
  rfl

end PairSheet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
