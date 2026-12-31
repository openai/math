module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lattice windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

namespace Lat

variable {v : R.Place} {A : R.Bundle}

/-- A lattice as subobject of an upper scalar bound. -/
def part (x : v.Lat A) (b : ℝ) : Sb (v.shift b A.obj) :=
  (A.shift v b).shadow x.form

variable {x y : v.Lat A} {a b : ℝ}

theorem le_scalarLat_iff : x ≤ v.scalarLat A b ↔ x.form ≤ (A.shift v b).form := by
  rw [← Bundle.shift_form]
  rfl

theorem part_le_part (h : x ≤ v.scalarLat A b) (k : y ≤ v.scalarLat A b) :
    x.part b ≤ y.part b ↔ x ≤ y :=
  (A.shift v b).shadow_le_shadow (le_scalarLat_iff.mp h) (le_scalarLat_iff.mp k)

theorem part_inj (h : x ≤ v.scalarLat A b) (k : y ≤ v.scalarLat A b) :
    x.part b = y.part b ↔ x = y := by
  rw [le_antisymm_iff, part_le_part h k, part_le_part k h, ← le_antisymm_iff]

theorem deg_part (h : x ≤ v.scalarLat A b) : R.deg (x.part b).obj = x.form.deg :=
  (A.shift v b).deg_shadow (le_scalarLat_iff.mp h)

theorem part_scalarLat (h : a ≤ b) :
    (v.scalarLat A a).part b = (v.trans a b A.obj).range := by
  unfold part
  rw [form_scalarLat, Bundle.shift_form]
  simpa only [Form.reframe_refl] using
    ((A.shift v b).shadow_reframe (A.shift v a) (.refl _) _ (v.map_trans h A)).2

@[simp] theorem part_scalarLat_self : (v.scalarLat A b).part b = ⊤ := by
  unfold part
  rw [form_scalarLat, Bundle.shift_form, Bundle.shadow_self]

theorem part_sup (h : x ≤ v.scalarLat A b) (k : y ≤ v.scalarLat A b) :
    (x ⊔ y).part b = x.part b ⊔ y.part b :=
  (A.shift v b).shadow_lub (le_scalarLat_iff.mp h) (le_scalarLat_iff.mp k) (x.isLUB_form y)

theorem part_inf (h : x ≤ v.scalarLat A b) (k : y ≤ v.scalarLat A b) :
    (x ⊓ y).part b = x.part b ⊓ y.part b :=
  (A.shift v b).shadow_glb (le_scalarLat_iff.mp h) (le_scalarLat_iff.mp k) (x.isGLB_form y)

theorem trans_push_part (h : a ≤ b) (k : x ≤ v.scalarLat A a) :
    (v.trans a b A.obj).push (x.part a) = x.part b := by
  simpa only [Form.reframe_refl] using! (A.shift v a).push_shadow
    (le_scalarLat_iff.mp k) (A.shift v b) (.refl _) _ (v.map_trans h A)

end Lat

variable (v : R.Place) (a b : ℝ) (A : R.Bundle)

theorem ker_proj_part : (v.proj a b A.obj).ker = (v.scalarLat A (min a b)).part b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, Lat.part_scalarLat h]
    exact (ExactA.iff_range.mp (v.proj_exact h A.obj)).symm
  · rw [min_eq_right h, Lat.part_scalarLat_self, (v.reduce_isZero h A.obj).eq_to (v.proj ..),
      Mor.ker_zero]

theorem exists_grow (X : Sb (v.reduce a b A.obj)) :
    ∃ x : v.Lat A, v.scalarLat A (min a b) ≤ x ∧ x ≤ v.scalarLat A b ∧
      x.part b = (v.proj a b A.obj).pull X := by
  let y := v.scalarLat A (min a b)
  let T := (v.proj a b A.obj).pull X
  have hy : y.form ≤ (A.shift v b).form :=
    Lat.le_scalarLat_iff.mp (Lat.scalar_mono (min_le_right ..))
  have ht : (A.shift v b).shadow y.form ≤ T := by
    change y.part b ≤ _
    rw [← ker_proj_part]
    exact Mor.ker_le_pull ..
  have hf : (A.shift v b).fiber T = ⊤ := by
    apply top_unique
    rw [← (A.shift v b).fiber_shadow hy]
    exact (A.shift v b).monotone_fiber ht
  obtain ⟨L, hl, hk⟩ := (A.shift v b).exists_shadow _ hf
  have yl := ((A.shift v b).shadow_le_shadow hy hl).mp (hk.symm ▸ ht)
  refine ⟨⟨L, _, b, yl, ?_⟩, yl, Lat.le_scalarLat_iff.mpr hl, hk⟩
  rwa [Bundle.shift_form]

/-- Modify according to a subobject on the window. If reversed, the result
is the upper (b) scalar. -/
def grow (X : Sb (v.reduce a b A.obj)) : v.Lat A := (v.exists_grow a b A X).choose

theorem grow_lower (X : Sb (v.reduce a b A.obj)) :
    v.scalarLat A (min a b) ≤ v.grow a b A X :=
  (v.exists_grow ..).choose_spec.1

theorem grow_upper (X : Sb (v.reduce a b A.obj)) :
    v.grow a b A X ≤ v.scalarLat A b :=
  (v.exists_grow ..).choose_spec.2.1

@[simp] theorem part_grow (X : Sb (v.reduce a b A.obj)) :
    (v.grow a b A X).part b = (v.proj a b A.obj).pull X :=
  (v.exists_grow ..).choose_spec.2.2

@[simp] theorem grow_le_grow (X Y : Sb (v.reduce a b A.obj)) :
    v.grow a b A X ≤ v.grow a b A Y ↔ X ≤ Y := by
  rw [← Lat.part_le_part (v.grow_upper a b A X) (v.grow_upper a b A Y),
    part_grow, part_grow, (v.proj_epic a b _).pull_le_pull]

theorem grow_push_part (x : v.Lat A) (h : x ≤ v.scalarLat A b) :
    v.grow a b A ((v.proj a b A.obj).push (x.part b)) =
      x ⊔ v.scalarLat A (min a b) := by
  have k : v.scalarLat A (min a b) ≤ v.scalarLat A b :=
    Lat.scalar_mono (min_le_right ..)
  rw [← Lat.part_inj (v.grow_upper a b A _) (sup_le h k), part_grow, Mor.pull_push,
    ker_proj_part, Lat.part_sup h k]

def growEquiv : Sb (v.reduce a b A.obj) ≃o
    Set.Icc (v.scalarLat A (min a b)) (v.scalarLat A b) where
  toFun X := ⟨v.grow a b A X, v.grow_lower a b A X, v.grow_upper a b A X⟩
  invFun x := (v.proj a b A.obj).push (x.val.part b)
  left_inv X := by simp only [part_grow, (v.proj_epic a b _).push_pull]
  right_inv x := Subtype.ext ((v.grow_push_part a b A x x.property.2).trans
    (sup_eq_left.mpr x.property.1))
  map_rel_iff' := v.grow_le_grow a b A _ _

@[simp] theorem grow_sup (X Y : Sb (v.reduce a b A.obj)) :
    v.grow a b A (X ⊔ Y) = v.grow a b A X ⊔ v.grow a b A Y :=
  congrArg Subtype.val ((v.growEquiv a b A).map_sup X Y)

@[simp] theorem grow_inf (X Y : Sb (v.reduce a b A.obj)) :
    v.grow a b A (X ⊓ Y) = v.grow a b A X ⊓ v.grow a b A Y :=
  congrArg Subtype.val ((v.growEquiv a b A).map_inf X Y)

theorem rank_grow (X : Sb (v.reduce a b A.obj)) :
    Ranked.rk (v.grow a b A X) = A.rank * min a b + v.len X.obj := by
  have k : v.scalarLat A (min a b) ≤ v.scalarLat A b :=
    Lat.scalar_mono (min_le_right ..)
  rw [Lat.rank_eq, ← Lat.deg_part (v.grow_upper a b A X), part_grow,
    R.deg_pull_of_epic (v.proj_epic a b _), ker_proj_part, Lat.deg_part k,
    form_scalarLat, Form.deg_shift, Bundle.deg_form, Bundle.rank, len]
  have := v.weight_pos
  field_simp
  ring

@[simp] theorem grow_bot : v.grow a b A ⊥ = v.scalarLat A (min a b) := by
  rw [← Lat.part_inj (v.grow_upper a b A _) (Lat.scalar_mono (min_le_right ..)),
    part_grow, Mor.pull_bot, ker_proj_part]

@[simp] theorem grow_top : v.grow a b A ⊤ = v.scalarLat A b := by
  rw [← Lat.part_inj (v.grow_upper a b A _) le_rfl, part_grow, Mor.pull_top,
    Lat.part_scalarLat_self]

theorem integral_grow_iff (B : R.Bundle) (f : Mor A.obj B.obj)
    (X : Sb (v.reduce a b A.obj)) (Y : Sb (v.reduce a b B.obj)) :
    (v.grow a b A X).form.Integral (v.grow a b B Y).form (A.map B f) ↔
      ((v.reduce a b).map f).push X ≤ Y := by
  have hx := Lat.le_scalarLat_iff.mp (v.grow_upper a b A X)
  have hy := Lat.le_scalarLat_iff.mp (v.grow_upper a b B Y)
  rw [← v.map_shift_map b]
  refine ((A.shift v b).push_shadow_le_iff hx (B.shift v b) hy ((v.shift b).map f)).symm.trans ?_
  change ((v.shift b).map f).push ((v.grow a b A X).part b) ≤
    ((v.grow a b B Y).part b) ↔ _
  rw [part_grow, part_grow, ← Mor.push_le_iff, ← Mor.seq_push, v.proj_nat,
    Mor.seq_push, (v.proj_epic a b _).push_pull]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
