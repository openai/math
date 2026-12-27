module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat

/-- One-axis initial rectangles. When using sheet `obj`, as for `PairSheet`,
be sure to prioritize `Preorder.smallCategory` over category product. -/
abbrev Rectangle (ι : Type*) := Pole × (ι → ℚ)

universe v u

variable {ι : Type}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]

attribute [local instance 2000] Preorder.smallCategory

/-- Jets over a wire. -/
abbrev Wire.Jets (W : Wire C) (P : ι → Pencil) :=
  ∀ (p : Pole) (i : ι), (P i).Point → Score (Subobject (W.obj p))

/-- Compatibility with pole inclusions. -/
def Wire.JetsCompat {W : Wire C} {P : ι → Pencil} (J : W.Jets P) : Prop :=
  ∀ {p q} (h : p ≤ q) (i) (x : (P i).Point) (t),
    ((J q i x).level t).pull (W.incl h) = (J p i x).level t

namespace Rectangle

def Positive (X : Rectangle ι) : Prop :=
  0 < X.1.width ∧ ∀ i, 0 < X.2 i

variable [Fintype ι]

def factor (a : ι → ℚ) : ℝ := ∏ i, ((a i : ℚ) : ℝ)⁺
def vol (X : Rectangle ι) : ℝ := factor X.2 * X.1.width⁺

lemma factor_nonneg (a : ι → ℚ) : 0 ≤ factor a :=
  Finset.prod_nonneg fun _ _ => posPart_nonneg _

lemma vol_nonneg (X : Rectangle ι) : 0 ≤ vol X :=
  mul_nonneg (factor_nonneg _) (posPart_nonneg _)

lemma factor_pos {a : ι → ℚ} : 0 < factor a ↔ ∀ i, 0 < a i := by
  rw [lt_iff_le_and_ne, and_iff_right (factor_nonneg _), ne_comm, factor,
    Finset.prod_ne_zero_iff]
  simp [Ne, posPart_eq_zero]

lemma vol_pos {X : Rectangle ι} : 0 < vol X ↔ X.Positive := by
  rw [vol, mul_pos_iff, or_iff_left (fun h => (factor_nonneg _).not_gt h.1)]
  simp [Positive, factor_pos, and_comm]

lemma factor_of_nonneg {a : ι → ℚ} (ha : ∀ i, 0 ≤ a i) :
    factor a = ∏ i, (a i : ℝ) :=
  Finset.prod_congr rfl fun i _ => posPart_eq_self.mpr (by exact_mod_cast ha i)

@[simp] lemma factor_one : factor (1 : ι → ℚ) = 1 := by simp [factor]

end Rectangle

namespace Pencil

/-- Depth contributed by `a` times the normalized infinity divisor. -/
def baseline (P : Pencil) (a : ℚ) (x : P.Point) : ℝ :=
  (a : ℝ) / P.deg * (P.tY x).order.toNat

variable (P : Pencil) (x : P.Point)

lemma baseline_mono {a b} (h : a ≤ b) : P.baseline a x ≤ P.baseline b x := by
  unfold baseline
  gcongr

@[simp] lemma baseline_zero : P.baseline 0 x = 0 := by simp [baseline]
lemma baseline_add (a b) : P.baseline (a+b) x = P.baseline a x + P.baseline b x := by
  simp [baseline, add_div, add_mul]
lemma baseline_sub (a b) : P.baseline (a-b) x = P.baseline a x - P.baseline b x := by
  simp [baseline, sub_div, sub_mul]

lemma baseline_nonneg {a} (ha : 0 ≤ a) : 0 ≤ P.baseline a x := by
  simpa using baseline_mono P x ha

end Pencil

/-- Rectangle sheet with pencil jets. -/
structure Panel (P : ι → Pencil) (C : Type u) [Category.{v} C] [Abelian C] [Length C]
    [Length.Complete C] where
  W : Sheet (Rectangle ι) C
  jet : ∀ X i, (P i).Point → Score (Subobject (W.obj X))

namespace Panel

variable {P : ι → Pencil} (T : Panel P C)

/-- Wire at fixed widths. -/
abbrev wire (a : ι → ℚ) : Wire C :=
  { T.W.reindex (·, a) (fun _ _ => Prod.ext rfl (inf_idem ..).symm) with
    obj p := T.W.obj (p,a)
    map f := T.W.map (homOfLE ⟨leOfHom f,le_rfl⟩) }

abbrev jets (a) : (T.wire a).Jets P :=
  fun p => T.jet (p,a)

lemma wire_incl {p q : Pole} (a) (h : p ≤ q) :
    (T.wire a).incl h = T.W.incl (show (p,a) ≤ (q,a) from ⟨h,le_rfl⟩) := rfl

lemma wire_cut {p q : Pole} (a) (h : p ≤ q) :
    (T.wire a).cut h = T.W.cut (show (p,a) ≤ (q,a) from ⟨h,le_rfl⟩) := rfl

variable [Fintype ι]

/-- Rules for changing widths. `narrow` is stated for all widths,
so includes vanishing at the full baseline total width.
`pull_jet` as the depth is shifted under the inclusion. -/
structure Laws : Prop where
  len (X) : SharedCat.len (T.W.obj X) = X.vol
  narrow (p : Pole) {a A} (h : a ≤ A) :
    T.W.cut (show (p,a) ≤ (p,A) from ⟨le_rfl,h⟩) =
      ⨅ i, ⨅ x, (T.jet (p,A) i x).level ((P i).baseline (A i - a i) x)
  pull_jet {X Y : Rectangle ι} (h : X ≤ Y) (i x t) :
    ((T.jet Y i x).level (t + (P i).baseline (Y.2 i - X.2 i) x)).pull (T.W.incl h) =
      (T.jet X i x).level t

namespace Laws

variable {T}

lemma wire_lengths (h : T.Laws) (a) :
    (T.wire a).HasLengths (Rectangle.factor a) := fun p => h.len (p,a)

lemma restricts (h : T.Laws) (a) : Wire.JetsCompat (T.jets a) := by
  intro p q hp i x t
  rw [wire_incl]
  simpa using h.pull_jet (show (p,a) ≤ (q,a) from ⟨hp,le_rfl⟩) i x t

variable {X Y : Rectangle ι}

lemma jet_zero (h : T.Laws) (X i x) : (T.jet X i x).level 0 = ⊤ := by
  rw [eq_top_iff, ← T.W.cut_refl X]
  have := h.narrow X.1 (a := X.2) le_rfl
  rw [this]
  simpa using (iInf₂_le i x :
    (⨅ i, ⨅ x, (T.jet X i x).level ((P i).baseline (X.2 i - X.2 i) x)) ≤ _)

lemma cut (h : T.Laws) (e : X ≤ Y) :
    T.W.cut e = (T.wire Y.2).cut e.1 ⊓
      (⨅ i, ⨅ x, (T.jet Y i x).level ((P i).baseline (Y.2 i - X.2 i) x)) := by
  rw [wire_cut, ← h.narrow _ e.2, T.W.meet]
  apply T.W.cut_congr
  exact Prod.ext (inf_eq_left.mpr e.1).symm (inf_eq_right.mpr e.2).symm

lemma push_jet (h : T.Laws) (e : X ≤ Y) (i x t) :
    ((T.jet X i x).level t).push (T.W.incl e) =
      T.W.cut e ⊓ (T.jet Y i x).level (t + (P i).baseline (Y.2 i - X.2 i) x) := by
  rw [← h.pull_jet e]
  exact Subobject.push_pull ..

end Laws
end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
