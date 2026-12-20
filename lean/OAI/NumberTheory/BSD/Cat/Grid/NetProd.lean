module

public import OAI.NumberTheory.BSD.Cat.Grid.NetDefs
public import Mathlib.Order.UpperLower.Prod

/-!
# Product nets in modular lattices

An operation on two lattices with values in a third (making boxes) which
respects bottom and joins in each variable extends to product nets if it
additionally satisfies a separation inequality, a distributivity law for
intersecting boxes with crosses. We will use this both for tensor products
and for abstract rectangles in rank lattices. No strictness or valuation
assumptions are needed here.

Also a general constructor `Net.ofHi` using the largest downset avoiding
each cell.
-/

@[expose] public section
noncomputable section

namespace LowerSet

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

/-- The largest downset not containing a given cell. -/
def avoid (i : ι) : LowerSet ι :=
  ⟨{j | ¬ i ≤ j}, fun _ _ hjk hk h => hk (h.trans hjk)⟩

@[simp] theorem mem_avoid {i j : ι} : j ∈ avoid i ↔ ¬ i ≤ j := Iff.rfl

theorem le_avoid {i : ι} {s : LowerSet ι} : s ≤ avoid i ↔ i ∉ s :=
  ⟨fun h hi => mem_avoid.mp (h hi) le_rfl,
   fun h _ hj hij => h (s.lower hij hj)⟩

theorem Iic_inf_avoid (i : ι) : Iic i ⊓ avoid i = Iio i := by
  ext; simp [lt_iff_le_not_ge]

theorem avoid_prod (p : ι × κ) :
    avoid p = avoid p.1 ×ˢ (⊤ : LowerSet κ) ⊔ (⊤ : LowerSet ι) ×ˢ avoid p.2 := by
  apply SetLike.ext; intro q
  simp only [mem_avoid, Prod.le_def, mem_sup_iff, mem_prod, mem_top, and_true, true_and]
  exact not_and_or

theorem Iio_prod (p : ι × κ) :
    Iio p = Iio p.1 ×ˢ Iic p.2 ⊔ Iic p.1 ×ˢ Iio p.2 := by
  apply SetLike.ext; intro q
  simp only [mem_Iio_iff, mem_sup_iff, mem_prod, mem_Iic_iff, lt_iff_le_not_ge, Prod.le_def]
  tauto

end LowerSet

namespace OAI.NumberTheory.BSD.Net

open LowerSet

variable {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]
  {L M P : Type*} [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] [Lattice P] [BoundedOrder P]

section
variable [Finite ι] (f : ι → P)

/-- Extension to downsets by joining. -/
def span (s : LowerSet ι) : P := s.cells.sup f

@[simp] theorem span_bot : span f ⊥ = ⊥ := by simp [span]

theorem span_le (s) (z) : span f s ≤ z ↔ ∀ i ∈ s, f i ≤ z := by
  simp [span, Finset.sup_le_iff]

theorem le_span {s} {i} (hi : i ∈ s) : f i ≤ span f s :=
  (span_le ..).mp le_rfl i hi

theorem span_mono : Monotone (span f) :=
  fun _ _ h => Finset.sup_mono (cells_mono h)

theorem span_sup (s t) : span f (s ⊔ t) = span f s ⊔ span f t :=
  eq_of_forall_ge_iff fun z => by simp [span_le, or_imp, forall_and]

theorem span_Iic (hf : Monotone f) (i : ι) : span f (Iic i) = f i :=
  le_antisymm ((span_le ..).mpr fun _ hj => hf (mem_Iic_iff.mp hj)) (le_span _ le_rfl)

theorem span_single {i s t} (h : Single i s t) : span f t = span f s ⊔ f i := by
  classical
  rw [span, h.cells_insert, Finset.sup_insert, sup_comm, span]

@[simp] theorem span_hi (N : Net ι P) (s) : span N.hi s = N s :=
  (N.eq_sup s).symm

variable [IsModularLattice P]

theorem span_inf (sep : ∀ i, f i ⊓ span f (avoid i) ≤ span f (Iio i)) (s t) :
    span f (s ⊓ t) = span f s ⊓ span f t := by
  refine single_le_induction inf_le_left
    (fun d => span f (s ⊓ t) = span f d ⊓ span f t)
    (inf_eq_left.mpr (span_mono _ inf_le_right)).symm ?_
  intro i a b h ha hb ih
  have ta : t ≤ avoid i := le_avoid.mpr fun hi => h.out (ha ⟨hb h.mem, hi⟩)
  have aa : span f a ≤ span f (avoid i) := span_mono _ (le_avoid.mpr h.out)
  have k : span f b ⊓ span f (avoid i) = span f a := by
    rw [span_single _ h, sup_inf_assoc_of_le _ aa,
      sup_eq_left.mpr ((sep i).trans (span_mono _ h.Iio_le))]
  rw [ih, ← k, inf_assoc, inf_eq_right.mpr (span_mono _ ta)]

/-- Build a net by taking spans of a family satisfying separation from the
span of the opposing downset. -/
def ofHi
    (sep : ∀ i, f i ⊓ span f (avoid i) ≤ span f (Iio i)) (top : span f ⊤ = ⊤) :
    Net ι P where
  toFun := span f
  map_top' := top
  map_bot' := span_bot _
  map_sup' := span_sup _
  map_inf' := span_inf _ sep

theorem ofHi_apply (sep top s) : ofHi f sep top s = span f s := rfl

theorem ofHi_hi (hf : Monotone f) (sep top i) : (ofHi f sep top).hi i = f i :=
  span_Iic _ hf _

end

/-- Conditions for taking product nets. -/
structure BoxLaw (box : L → M → P) : Prop where
  bot_left (y) : box ⊥ y = ⊥
  bot_right (x) : box x ⊥ = ⊥
  sup_left (x x' y) : box (x ⊔ x') y = box x y ⊔ box x' y
  sup_right (x y y') : box x (y ⊔ y') = box x y ⊔ box x y'
  top : box ⊤ ⊤ = ⊤
  sep (x y a b) : box x y ⊓ (box a ⊤ ⊔ box ⊤ b) ≤ box (x ⊓ a) y ⊔ box x (y ⊓ b)

variable [Finite ι] [Finite κ]

namespace BoxLaw
variable {box : L → M → P} (B : BoxLaw box)
  (N : Net ι L) (T : Net κ M)
include B

theorem mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') : box x y ≤ box x' y' := by
  rw [← sup_eq_right.mpr hx, ← sup_eq_right.mpr hy, B.sup_left, B.sup_right]
  exact le_sup_of_le_left le_sup_left

omit B in
private theorem g_le (g : L → P) (hb : g ⊥ = ⊥) (hs : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (s) (z) :
    g (N s) ≤ z ↔ ∀ i ∈ s, g (N.hi i) ≤ z := by
  induction s using single_induction with
  | empty => simp [hb]
  | step i a b h ih =>
    rw [← N.sup_hi h, hs, sup_le_iff, ih]
    simp only [h.mem_iff, or_imp, forall_and, forall_eq]
    exact and_comm

theorem span_prod (s t) :
    span (fun p : ι × κ => box (N.hi p.1) (T.hi p.2)) (s ×ˢ t) = box (N s) (T t) := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [span_le, g_le N (fun x => box x (T t)) (B.bot_left _) (fun _ _ => B.sup_left ..)]
  have h i := g_le T (box (N.hi i)) (B.bot_right _) (B.sup_right _) t z
  simp only [h]
  exact ⟨fun k i hi j hj => k (i,j) ⟨hi,hj⟩, fun k p hp => k _ hp.1 _ hp.2⟩

theorem span_sep (p : ι × κ) :
    box (N.hi p.1) (T.hi p.2) ⊓
      span (fun q : ι × κ => box (N.hi q.1) (T.hi q.2)) (avoid p) ≤
      span (fun q : ι × κ => box (N.hi q.1) (T.hi q.2)) (Iio p) := by
  rw [avoid_prod, Iio_prod, span_sup, span_sup]
  simp only [B.span_prod, map_top]
  refine (B.sep ..).trans ?_
  simp only [hi, ← map_inf, Iic_inf_avoid, le_refl]

theorem span_top :
    span (fun p : ι × κ => box (N.hi p.1) (T.hi p.2)) ⊤ = ⊤ := by
  rw [← top_prod_top, B.span_prod, map_top, map_top, B.top]

end BoxLaw

variable [IsModularLattice P]
  (N : Net ι L) (T : Net κ M) {box : L → M → P} (B : BoxLaw box)

/-- Product net for a box operation. -/
def prod : Net (ι × κ) P :=
  ofHi (fun p => box (N.hi p.1) (T.hi p.2)) (B.span_sep N T) (B.span_top N T)

theorem prod_apply (s) :
    N.prod T B s = span (fun p : ι × κ => box (N.hi p.1) (T.hi p.2)) s := rfl

@[simp] theorem prod_prod (s t) : N.prod T B (s ×ˢ t) = box (N s) (T t) :=
  B.span_prod ..

@[simp] theorem prod_hi (p : ι × κ) :
    (N.prod T B).hi p = box (N.hi p.1) (T.hi p.2) := by
  rw [hi, Iic_prod, prod_prod]; rfl

@[simp] theorem prod_lo (p : ι × κ) :
    (N.prod T B).lo p =
      box (N.lo p.1) (T.hi p.2) ⊔ box (N.hi p.1) (T.lo p.2) := by
  rw [lo, Iio_prod, map_sup, prod_prod, prod_prod]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem push_prod {ι' κ' : Type*} [PartialOrder ι'] [PartialOrder κ']
    [Finite ι'] [Finite κ']
    (f : ι → ι') (hf : Monotone f) (g : κ → κ') (hg : Monotone g) :
    (N.prod T B).push (Prod.map f g) (fun _ _ h => show Prod.map f g _ ≤ Prod.map f g _ from ⟨hf h.1, hg h.2⟩) =
      (N.push f hf).prod (T.push g hg) B := by
  refine hi_ext fun p => ?_
  rw [prod_hi, hi, push_apply]
  exact prod_prod N T B (pullAlong f hf (Iic p.1)) (pullAlong g hg (Iic p.2))

end OAI.NumberTheory.BSD.Net
