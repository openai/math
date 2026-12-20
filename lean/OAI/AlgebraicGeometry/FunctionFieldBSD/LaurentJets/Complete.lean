module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Bounds
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Vertical completeness and units
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf


namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w}

lemma eq_zero_of_vert (h : ∀ m : ℕ, z.Vert m) : z = 0 := by
  refine ext fun i j ↦ ?_
  rw [map_zero]
  exact (h (j.toNat + 1)).cf_zero (by simp; omega)

/-- Completeness for vertical order. -/
lemma complete (a : ℕ → Jet k S d w) (h : ∀ m, (a (m+1) - a m).Vert m) :
    ∃ z : Jet k S d w, ∀ m, (z - a m).Vert m := by
  let c (i j : ℤ) := cf i j (a (j+1).toNat)
  have hc : Bounded d w c := by
    obtain ⟨m,hm⟩ := (a 0).exists_vert
    refine ⟨min m 0, fun i j _ hn ↦ ?_⟩
    by_cases hj : 0 ≤ j
    · exact (min_le_right ..).trans hj
    · dsimp [c] at hn
      rw [show (j+1).toNat = 0 by omega] at hn
      exact (min_le_left ..).trans (hm hn)
  refine ⟨ofCf c, fun m i j hn ↦ ?_⟩
  by_contra! hl
  apply hn
  rw [map_sub, cf_ofCf hc (cf_box hn), sub_eq_zero]
  change j < m at hl
  clear hn
  induction m, show (j+1).toNat ≤ m by omega using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih (by omega), eq_comm, ← sub_eq_zero, ← map_sub]
    exact (h m).cf_zero (by simp; omega)

lemma exists_geom_inv (h : z.Vert 1) : ∃ u, (1-z)*u = 1 ∧ u.Vert 0 := by
  obtain ⟨u,hu⟩ := complete (fun m ↦ ∑ i ∈ Finset.range m, z^i) (fun m ↦ by
    simpa [Finset.sum_range_succ] using h.pow m)
  refine ⟨u, sub_eq_zero.mp (eq_zero_of_vert fun m ↦ ?_), by simpa using hu 0⟩
  have h0 : (1-z).Vert 0 := Bound.one.sub (h.mono zero_le_one)
  have : Vert (m:ℤ) (z^m) := by simpa using h.pow m
  have h' := ((hu m).mul_left h0).sub this
  rw [mul_sub, mul_neg_geom_sum, ← sub_add_eq_sub_sub, sub_add_cancel] at h'
  exact h'

lemma unit_geom (h : z.Vert 1) : IsUnit (1-z) :=
  let ⟨_, he, _⟩ := exists_geom_inv h
  .of_mul_eq_one _ he

lemma Bound.of_vert_zero (h : z.Vert 0) (D : Dir) : z.Bound D 0 := by
  cases D
  · exact z.X0
  · exact h
  · exact h.toHor

lemma Bound.pow_zero {D} (h : z.Bound D 0) (m : ℕ) : (z^m).Bound D 0 := by
  simpa using h.pow m

lemma bound_geom_mul (h : z.Vert 1) (n : ℕ) {D m} :
    ((1-z)^n * z').Bound D m ↔ z'.Bound D m := by
  obtain ⟨u,e,hu⟩ := exists_geom_inv h
  constructor
  · intro h'
    have h'' := h'.mul_left ((hu.of_vert_zero D).pow_zero n)
    rwa [← mul_assoc, mul_comm (u^_), ← mul_pow, e, one_pow, one_mul] at h''
  · exact fun h' ↦ h'.mul_left ((Bound.one.sub
      ((h.mono zero_le_one).of_vert_zero D)).pow_zero n)

lemma unit_one_sub_t : IsUnit (1 - t 1 : Jet k S d w) := unit_geom vert_t

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
