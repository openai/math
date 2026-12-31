module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgePerspective
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalRaw
public import OAI.NumberTheory.Langlands.LMS.Hom

/-!
# Recovering a state from a homomorphism of the raw system

The new valuation on edges depends only on the quotient object,
by perspectivity in the sum row. Conversely every local object is
such a quotient. This recovers an additive length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {t : Bool} {S : LMS R.B t} (g : v.raw.Hom S)
variable {A B : Row R.B} {X : R.C}

private def valueHom (x : v.Lat A.bdl) := A.dim * Ranked.rk (g x.inRaw)

private theorem valueHom_mono : Monotone (valueHom g (A := A)) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (rk_mono (g.monotone A ((Lat.inRaw_le ..).mpr h))) A.dim_pos.le

private theorem valueHom_zero : valueHom g (0 : v.Lat A.bdl) = 0 := by
  rw [valueHom, Lat.inRaw_zero, g.map_zero, S.rk_zero, mul_zero]

private theorem valueHom_mod (x y : v.Lat A.bdl) :
    valueHom g (x ⊔ y) + valueHom g (x ⊓ y) = valueHom g x + valueHom g y := by
  unfold valueHom
  rw [Lat.inRaw_sup, Lat.inRaw_inf, g.map_sup, g.map_inf,
    ← mul_add, rk_sup_add_rk_inf, mul_add]

private theorem valueHom_bip (h : A.Same B) (x : v.Lat A.bdl) (y : v.Lat B.bdl) :
    valueHom g (A := h.sum) (x.bip y) = valueHom g x + valueHom g y := by
  unfold valueHom
  rw [← x.sum_inRaw y h, g.map_sum, S.rk_sum]

private theorem valueHom_tensor (x : v.Lat A.bdl) (y : v.Lat B.bdl) :
    valueHom g (A := A * B) (x.tensor y) = A.dim * valueHom g y + valueHom g x * B.dim := by
  unfold valueHom
  rw [← x.mul_inRaw y, g.map_mul, S.rk_mul, Row.dim_mul]
  ring

theorem IsLocal.exists_row_edge (h : v.IsLocal X) :
    ∃ (A : Row R.B) (x : v.Lat A.bdl), x.Edge 0 X := by
  obtain ⟨A, x, ha, hx⟩ := h.exists_edge
  exact ⟨A.row ha, x, hx⟩

private theorem edge_invariant {x y : v.Lat A.bdl} {a b : v.Lat B.bdl}
    (e : x.Edge y X) (f : a.Edge b X) :
    valueHom g y - valueHom g x = valueHom g b - valueHom g a := by
  obtain ⟨d, hi, hs⟩ := e.corner f
  have h := A.bdl_same B
  have k := valueHom_mod g (A := h.sum) (x.bip b) d
  rw [hi, hs, valueHom_mod, valueHom_bip g h, valueHom_bip g h] at k
  linear_combination k

private theorem exists_lenHom (X : R.C) :
    ∃ l : ℝ, (¬ v.IsLocal X → l = 0) ∧
      ∀ {A : Row R.B} {x y : v.Lat A.bdl}, x.Edge y X → valueHom g y - valueHom g x = l := by
  by_cases h : v.IsLocal X
  · obtain ⟨A, x, e⟩ := h.exists_row_edge
    exact ⟨_, by simp [h], fun f => edge_invariant g f e⟩
  · exact ⟨0, fun _ => rfl, fun e => (h e.isLocal).elim⟩

private def lenHom (X : R.C) := (exists_lenHom g X).choose

private theorem lenHom_off (h : ¬ v.IsLocal X) : lenHom g X = 0 :=
  (exists_lenHom g X).choose_spec.1 h

private theorem lenHom_eq {x y : v.Lat A.bdl} (e : x.Edge y X) :
    lenHom g X = valueHom g y - valueHom g x :=
  ((exists_lenHom g X).choose_spec.2 e).symm

private theorem lenHom_zero (h : IsZeroA X) : lenHom g X = 0 := by
  have e : (0 : v.Lat (1 : Row R.B).bdl).Edge 0 X :=
    Form.Edge.of_shadow (1 : Row R.B).bdl le_rfl 0
      (fun x => ⟨0, (h.all_eq_zero _).trans (h.all_eq_zero x).symm⟩) (by simp)
  rw [lenHom_eq g e, sub_self]

private theorem lenHom_tensor (C : R.Bundle) (h : v.IsLocal X) :
    lenHom g (C.obj ⊗ₒ X) = C.rank * lenHom g X := by
  rcases (R.rank_nonneg C.gen).eq_or_lt with h0 | hc
  · have hC : IsZeroA C.obj := R.rk_eq_zero_bundle.mp ((R.rank_iso C.iso).trans h0.symm)
    rw [Bundle.rank, ← h0, zero_mul]
    exact lenHom_zero g ((tRight X).map_isZero hC)
  suffices ∀ B : Row R.B, lenHom g (B.bdl.obj ⊗ₒ X) = B.dim * lenHom g X from this (C.row hc)
  intro B
  obtain ⟨A, x, e⟩ := h.exists_row_edge
  rw [lenHom_eq g e, lenHom_eq g (A := B * A) (e.zero_tensor_left B.bdl),
    valueHom_tensor, valueHom_tensor]
  ring

private theorem valueHom_scalar (A : Row R.B) (r : ℝ) :
    valueHom g (v.scalarLat A.bdl r) = A.dim * r := by
  rw [valueHom, Lat.scalarLat_eq, Lat.inRaw_shift, Lat.inRaw_zero, g.map_shift, g.map_zero,
    BT.rk_shift, S.mass, S.rk_zero, one_mul, zero_add]

private theorem lenHom_window (a b : ℝ) : lenHom g (v.window a b) = width a b := by
  rw [lenHom_eq g ((Lat.Edge.scalar v a b (1 : Row R.B).bdl).iso (tLUnit _)),
    valueHom_scalar, valueHom_scalar, Row.dim_one, one_mul, one_mul, width]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

private theorem lenHom_isState : v.IsState (lenHom g) where
  nonneg X := by
    by_cases h : v.IsLocal X
    · obtain ⟨_, _, e⟩ := h.exists_row_edge
      rw [lenHom_eq g e]
      exact sub_nonneg.mpr (valueHom_mono g e.le)
    · exact (lenHom_off g h).ge
  off := lenHom_off g
  tensor C := lenHom_tensor g C
  window := lenHom_window g
  exact := by
    intro X Y Z i p h hs
    obtain ⟨A, x, e⟩ := h.exists_row_edge
    obtain ⟨y, e₁, e₂⟩ := e.refine hs
    rw [lenHom_eq g e, lenHom_eq g e₁, lenHom_eq g e₂]
    ring

theorem exists_state_of_hom :
    ∃ f, v.IsState f ∧ ∀ {A : Row R.B} (x : v.Lat A.bdl),
      stateValue f x = A.dim * Ranked.rk (g x.inRaw) := by
  refine ⟨_, lenHom_isState g, ?_⟩
  intro A x
  rw [stateValue, lenHom_eq g (Lat.edge_difference le_sup_left),
    lenHom_eq g (Lat.edge_difference le_sup_right), valueHom_zero, sub_zero, sub_sub_cancel]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
