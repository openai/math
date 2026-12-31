module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

/-!
# Lattice in a window

The (clipped) inverse of growing from a window. Scalar bounds API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

variable {R : Arith} {v : R.Place} {A : R.Bundle}

structure Between (x : v.Lat A) (a b : ℝ) : Prop where
  le : a ≤ b
  lo : v.scalarLat A a ≤ x
  hi : x ≤ v.scalarLat A b

variable {x y : v.Lat A} {a b c d : ℝ}

theorem Between.widen (h : x.Between a b) (ha : c ≤ a) (hb : b ≤ d) :
    x.Between c d := ⟨(ha.trans h.le).trans hb,
  (scalar_mono ha).trans h.lo, h.hi.trans (scalar_mono hb)⟩

theorem exists_between_pair (x y : v.Lat A) :
    ∃ a b, x.Between a b ∧ y.Between a b := by
  obtain ⟨a,b,⟨h,k⟩,l,m⟩ := exists_bounds x y
  have e : v.scalarLat A (min a b) ≤ v.scalarLat A a := scalar_mono (min_le_left ..)
  exact ⟨_,_,⟨min_le_right .., e.trans h, l⟩,min_le_right .., e.trans k, m⟩

theorem exists_between (x : v.Lat A) : ∃ a b, x.Between a b := by
  obtain ⟨a,b,h,_⟩ := exists_between_pair x x
  exact ⟨a,b,h⟩

def peekBounds (x : v.Lat A) : ℝ × ℝ :=
  (x.exists_between.choose, x.exists_between.choose_spec.choose)

theorem between_peekBounds (x : v.Lat A) :
    x.Between x.peekBounds.1 x.peekBounds.2 :=
  x.exists_between.choose_spec.choose_spec

theorem Between.sup (h : x.Between a b) (k : y.Between a b) :
    (x ⊔ y).Between a b :=
  ⟨h.le, le_sup_of_le_left h.lo, sup_le h.hi k.hi⟩

theorem Between.inf (h : x.Between a b) (k : y.Between a b) :
    (x ⊓ y).Between a b :=
  ⟨h.le, le_inf h.lo k.lo, inf_le_of_left_le h.hi⟩

theorem between_grow (h : a ≤ b) (p : Sb (v.reduce a b A.obj)) :
    (v.grow a b A p).Between a b := by
  refine ⟨h, ?_, v.grow_upper a b A p⟩
  simpa [min_eq_left h] using v.grow_lower a b A p

theorem between_scalar (h : a ≤ b) (k : b ≤ c) :
    (v.scalarLat A b).Between a c :=
  ⟨h.trans k, scalar_mono h, scalar_mono k⟩

def peek (x : v.Lat A) (a b : ℝ) : Sb (v.reduce a b A.obj) :=
  (v.growEquiv a b A).symm
    ⟨x ⊓ v.scalarLat _ b ⊔ v.scalarLat _ (min a b),
     le_sup_right, sup_le inf_le_right (scalar_mono (min_le_right ..))⟩

theorem grow_peek (x : v.Lat A) (a b : ℝ) :
    v.grow a b A (x.peek a b) =
      x ⊓ v.scalarLat _ b ⊔ v.scalarLat _ (min a b) := by
  exact congrArg Subtype.val ((v.growEquiv a b A).apply_symm_apply _)

private theorem grow_injective : Function.Injective (v.grow a b A) :=
  fun _ _ e => (v.growEquiv a b A).injective (Subtype.ext e)

theorem Between.grow_peek (h : x.Between a b) :
    v.grow a b A (x.peek a b) = x := by
  rw [Lat.grow_peek, min_eq_left h.le, inf_eq_left.mpr h.hi, sup_eq_left.mpr h.lo]

@[simp] theorem peek_grow (p : Sb (v.reduce a b A.obj)) :
    (v.grow a b A p).peek a b = p := by
  apply grow_injective
  rw [grow_peek, inf_eq_left.mpr (v.grow_upper a b A p), sup_eq_left.mpr (v.grow_lower a b A p)]

theorem peek_mono (a b : ℝ) (h : x ≤ y) : x.peek a b ≤ y.peek a b := by
  rw [← grow_le_grow, grow_peek, grow_peek]
  exact sup_le_sup (inf_le_inf h le_rfl) le_rfl

@[simp] theorem peek_scalar_hi :
    (v.scalarLat A b).peek a b = ⊤ := by
  rw [← grow_top (a := a), peek_grow]

@[simp] theorem peek_scalar_lo :
    (v.scalarLat A (min a b)).peek a b = ⊥ := by
  rw [← grow_bot, peek_grow]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
