module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import OAI.NumberTheory.Padics.SimultaneousApproximation

/-!
# Rational changes of variables with prescribed local cosets

At each prime choose a p-adic change of variables, taking the identity at
almost all primes. A single rational change realizes all the choices up to
left multiplication by integral changes. The product law lets us choose
the scale and the three translation parameters one after another.
-/

namespace OAI.NumberTheory.EllipticCurve.Rational

public section

open WeierstrassCurve Filter OAI.NumberTheory.Padics

/-- Solving `C = d * c` over `ℤp` by triangular elimination. -/
theorem exists_integral_variableChange_mul_eq {p : ℕ} [Fact p.Prime] (C c : VariableChange ℚ_[p])
    (hu : ‖(C.u : ℚ_[p])‖ = ‖(c.u : ℚ_[p])‖)
    (hr : ‖(C.r - c.r) / (c.u : ℚ_[p]) ^ 2‖ ≤ 1)
    (hs : ‖(C.s - c.s) / (c.u : ℚ_[p])‖ ≤ 1)
    (ht : ‖(C.t - (c.t + (C.r - c.r) * c.s)) / (c.u : ℚ_[p]) ^ 3‖ ≤ 1) :
    ∃ d : VariableChange ℤ_[p], C = d.map (algebraMap _ _) * c := by
  have hn : ‖(C.u : ℚ_[p]) / (c.u : ℚ_[p])‖ = 1 := by
    rw [norm_div, hu, div_self (norm_ne_zero_iff.mpr c.u.ne_zero)]
  let u : ℤ_[p] := ⟨_, hn.le⟩
  have h : IsUnit u := PadicInt.isUnit_iff.mpr hn
  refine ⟨⟨h.unit, ⟨_, hr⟩, ⟨_, hs⟩, ⟨_, ht⟩⟩, ?_⟩
  rw [VariableChange.mul_def]
  have embed (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
      algebraMap ℤ_[p] ℚ_[p] ⟨x, hx⟩ = x := rfl
  have coe_u : (u : ℚ_[p]) = (C.u : ℚ_[p]) / c.u := rfl
  ext <;> simp [embed, coe_u] <;> field_simp <;> ring

/-- Global left-coset representative for local changes of variables. -/
theorem exists_variableChange_with_local_cosets (c : (p : Nat.Primes) → VariableChange ℚ_[p.val])
    (hc : ∀ᶠ p in cofinite, c p = 1) :
    ∃ C : VariableChange ℚ, ∀ p : Nat.Primes, ∃ d : VariableChange ℤ_[p.val],
      C.map (algebraMap ℚ _) = d.map (algebraMap _ _) * c p := by
  obtain ⟨U, hU⟩ := exists_ratUnit_prescribed_norms (fun p => (c p).u) (by
    filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
  obtain ⟨r, hr⟩ := exists_rat_forall_norm_sub_div_le_one (fun p => (c p).r)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
    (fun p => (c p).u ^ 2)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
  obtain ⟨s, hs⟩ := exists_rat_forall_norm_sub_div_le_one (fun p => (c p).s)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
    (fun p => (c p).u)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
  obtain ⟨t, ht⟩ := exists_rat_forall_norm_sub_div_le_one
    (fun p => (c p).t + (r - (c p).r) * (c p).s)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
    (fun p => (c p).u ^ 3)
    (by filter_upwards [hc] with p hp using by simp [hp, VariableChange.one_def])
  refine ⟨⟨U, r, s, t⟩, fun p => exists_integral_variableChange_mul_eq _ _ ?_ ?_ ?_ ?_⟩
  · simpa using hU p
  · simpa using hr p
  · simpa using hs p
  · simpa using ht p

end

end OAI.NumberTheory.EllipticCurve.Rational
