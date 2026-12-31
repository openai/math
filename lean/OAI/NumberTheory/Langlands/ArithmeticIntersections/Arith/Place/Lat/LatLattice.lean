module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Ring

/-!
# Ranked lattice of lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac

variable {R : Arith} {v : R.Place} {A : R.Bundle} (x y : v.Lat A)

theorem near_pair : v.Near x.form y.form := x.near.symm.trans y.near

theorem exists_scalar_le : ∃ a, v.scalarLat A a ≤ x :=
  let ⟨a, _, h, _⟩ := x.near
  ⟨a, h⟩

theorem exists_le_scalar : ∃ a, x ≤ v.scalarLat A a :=
  let ⟨_, a, _, h⟩ := x.near
  ⟨a, h⟩

theorem scalar_mono : Monotone (v.scalarLat A) :=
  fun _ _ h => Form.shift_mono _ le_rfl h

theorem exists_bounds :
    ∃ a b, (v.scalarLat A a ≤ x ∧ v.scalarLat A a ≤ y) ∧
      (x ≤ v.scalarLat A b ∧ y ≤ v.scalarLat A b) := by
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := y.exists_scalar_le
  obtain ⟨c, hc⟩ := x.exists_le_scalar
  obtain ⟨d, hd⟩ := y.exists_le_scalar
  exact ⟨min a b, max c d,
    ⟨(scalar_mono (min_le_left ..)).trans ha, (scalar_mono (min_le_right ..)).trans hb⟩,
    hc.trans (scalar_mono (le_max_left ..)), hd.trans (scalar_mono (le_max_right ..))⟩

theorem exists_lub : ∃ z : v.Lat A, IsLUB {x.form, y.form} z.form := by
  obtain ⟨a, b, ⟨ha, _⟩, hx, hy⟩ := x.exists_bounds y
  obtain ⟨z, h⟩ := Form.exists_lub (form_le_form.mpr hx) (form_le_form.mpr hy)
  exact ⟨⟨z, a, b,
    (form_le_form.mpr ha).trans (h.1 (by simp)),
    h.2 (by simpa [upperBounds, form_scalarLat] using
      And.intro (form_le_form.mpr hx) (form_le_form.mpr hy))⟩, h⟩

theorem exists_glb : ∃ z : v.Lat A, IsGLB {x.form, y.form} z.form := by
  obtain ⟨a, b, ⟨ha, hk⟩, hx, hy⟩ := x.exists_bounds y
  obtain ⟨z, h⟩ := Form.exists_glb (form_le_form.mpr hx) (form_le_form.mpr hy)
  exact ⟨⟨z, a, b,
    h.2 (by simpa [lowerBounds, form_scalarLat] using
      And.intro (form_le_form.mpr ha) (form_le_form.mpr hk)),
    le_trans (h.1 (by simp)) (form_le_form.mpr hx)⟩, h⟩

instance : Lattice (v.Lat A) :=
  Lattice.ofIsLUBofIsGLB (fun x y => (x.exists_lub y).choose)
    (fun x y => (x.exists_glb y).choose)
    (fun x y => by
      obtain ⟨h,k⟩ := (x.exists_lub y).choose_spec
      refine ⟨by simpa [upperBounds] using h, fun z hz => k ?_⟩
      simpa [upperBounds] using hz)
    (fun x y => by
      obtain ⟨h,k⟩ := (x.exists_glb y).choose_spec
      refine ⟨by simpa [lowerBounds] using h, fun z hz => k ?_⟩
      simpa [lowerBounds] using hz)

theorem isLUB_form : IsLUB {x.form, y.form} (x ⊔ y).form :=
  (x.exists_lub y).choose_spec

theorem isGLB_form : IsGLB {x.form, y.form} (x ⊓ y).form :=
  (x.exists_glb y).choose_spec

instance : Ranked (v.Lat A) where
  rk x := (x.form.deg - A.deg) / v.weight
  rk_strictMono := fun _ _ h =>
    (div_lt_div_iff_of_pos_right v.weight_pos).mpr
      ((sub_lt_sub_iff_right _).mpr (Form.deg_lt_of_lt h))
  rk_sup_add_rk_inf x y := by
    rw [← add_div, ← add_div]
    congr 1
    rw [sub_add_sub_comm, Form.deg_lub_add_deg_glb (x.isLUB_form y) (x.isGLB_form y)]
    ring

theorem rank_eq : Ranked.rk x = (x.form.deg - A.deg) / v.weight := rfl

@[simp] theorem rank_zero : Ranked.rk (0 : v.Lat A) = 0 := by simp [rank_eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
